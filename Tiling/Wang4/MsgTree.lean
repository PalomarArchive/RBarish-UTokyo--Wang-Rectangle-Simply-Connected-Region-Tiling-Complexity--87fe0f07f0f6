module

public import Tiling.Topo.Tree
public import Tiling.Wang4.Basic
import Lean.Elab.Tactic.Omega

/-!
# Tilings assembled along the tree of rows

The rows of a region form a tree, in which two rows are joined if they overlap. This file
shows that the tiling problem of a region is decided by messages sent along the edges of this
tree, for every notion of message that satisfies four conditions.

A *row of tiles* on a row `r` of the set (`RowOK`) is a sequence of tiles of `T`, indexed by
the columns of `r`, in which each tile has on its east side the color of the west side of the
next tile, and which shows the colors of the frame at the two ends of the row and on every
north or south side that is a boundary edge. The side of `r` that faces an overlapping row
`c` is `facing r c`; two rows of tiles on overlapping rows agree if they show the same colors
on the common edges (`Agree`).

A notion of message is a relation `MsgOK c r ρ` (the row of tiles `ρ` on the row `r` shows,
on the common edges of `r` and `c`, a word that is accepted from the side of `c`), which only
depends on the tiles on the columns of `r`, together with a predicate `Accept r` on rows. The
four conditions are:

* *inversion*: if `MsgOK c p ρ`, there is a row of tiles on `c` that agrees with `ρ` and
  satisfies `MsgOK c' c` for every other row `c'` that overlaps `c`;
* *inversion at a root*: if `Accept r`, there is a row of tiles on `r` that satisfies
  `MsgOK c' r` for every row `c'` that overlaps `r`;
* *construction*: if, in a tiling, the row of tiles on `c` satisfies `MsgOK c' c` for all
  rows `c'` that overlap `c` except `p`, then the row of tiles on `p` satisfies `MsgOK c p`;
* *construction at a root*: if, in a tiling, the row of tiles on `r` satisfies `MsgOK c' r` for
  all rows `c'` that overlap `r`, then `Accept r`.

Then a region has a tiling exactly if every row is accepted
(`exists_tiling_iff_forall_accept`). A tiling is assembled from one accepted row along a tree
order of the rows that starts with it (`exists_rowOrder`): every other row overlaps exactly one
earlier row, its parent, and its row of tiles is obtained by inversion from the message to its
parent (`exists_tiling_of_accept`). Conversely, in a tiling every row sends its message to its
parent, by induction from the end of the tree order (`accept_of_tiling`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo

/-- The vertical sides: north and south. -/
def IsVert (v : Side) : Prop := v = .north ∨ v = .south

/-- The side of the row `r` that faces the row `c`: north if `c` lies above `r`, and south
otherwise. -/
def facing (r c : Row) : Side := if c.y < r.y then .north else .south

theorem facing_of_lt {r c : Row} (h : c.y < r.y) : facing r c = .north := by
  unfold facing
  split
  · rfl
  · omega

theorem facing_of_gt {r c : Row} (h : r.y < c.y) : facing r c = .south := by
  unfold facing
  split
  · omega
  · rfl

section Rows

variable (T : List WangTile) (S : Cell → Prop) (frame : Cell → Side → Nat)

/-- **A row of tiles** on the row `r`: the tile `ρ x` on the column `x` of `r` belongs to `T`,
has on its east side the color of the west side of the next tile, and shows the colors of the
frame at the two ends of the row and on every north or south side that is a boundary edge. -/
def RowOK (r : Row) (ρ : Int → WangTile) : Prop :=
  ∀ x, r.x0 ≤ x → x ≤ r.x1 →
    ρ x ∈ T ∧ (x < r.x1 → (ρ x).east = (ρ (x + 1)).west) ∧
    (x = r.x0 → (ρ x).west = frame (x, r.y) .west) ∧
    (x = r.x1 → (ρ x).east = frame (x, r.y) .east) ∧
    ∀ v, IsVert v → ¬ S (neighbor (x, r.y) v) → (ρ x).color v = frame (x, r.y) v

/-- Two rows of tiles, `ρ` on the row `r` and `σ` on the overlapping row `c`, agree: they show
the same colors on the common edges of the two rows. -/
def Agree (r c : Row) (ρ σ : Int → WangTile) : Prop :=
  ∀ x, r.x0 ≤ x → x ≤ r.x1 → c.x0 ≤ x → x ≤ c.x1 →
    (ρ x).color (facing r c) = (σ x).color (facing c r)

variable {T S frame}

theorem RowOK.congr {r : Row} {ρ ρ' : Int → WangTile}
    (h : ∀ x, r.x0 ≤ x → x ≤ r.x1 → ρ x = ρ' x) (hok : RowOK T S frame r ρ) :
    RowOK T S frame r ρ' := by
  intro x h1 h2
  obtain ⟨a, b, c, d, e⟩ := hok x h1 h2
  rw [h x h1 h2] at a c d e
  refine ⟨a, fun hx => ?_, c, d, e⟩
  rw [← h x h1 h2, ← h (x + 1) (by omega) (by omega)]
  exact b hx

theorem Agree.congr {r c : Row} {ρ σ ρ' σ' : Int → WangTile}
    (h1 : ∀ x, r.x0 ≤ x → x ≤ r.x1 → ρ x = ρ' x) (h2 : ∀ x, c.x0 ≤ x → x ≤ c.x1 → σ x = σ' x)
    (h : Agree r c ρ σ) : Agree r c ρ' σ' := by
  intro x a1 a2 a3 a4
  rw [← h1 x a1 a2, ← h2 x a3 a4]
  exact h x a1 a2 a3 a4

theorem Agree.symm {r c : Row} {ρ σ : Int → WangTile} (h : Agree r c ρ σ) : Agree c r σ ρ :=
  fun x a1 a2 a3 a4 => (h x a3 a4 a1 a2).symm

/-- The rows of tiles of a tiling. -/
theorem rowOK_of_tiling {τ : Cell → WangTile} (ht : IsWangTiling T S frame τ) {r : Row}
    (hr : IsRowOf S r) : RowOK T S frame r (fun x => τ (x, r.y)) := by
  intro x h1 h2
  have hc : S (x, r.y) := hr.mem' rfl h1 h2
  obtain ⟨hmem, hsides⟩ := ht _ hc
  refine ⟨hmem, fun hx => ?_, fun hx => ?_, fun hx => ?_, fun v _ hn => (hsides v).2 hn⟩
  · have hn : S (neighbor (x, r.y) .east) :=
      hr.mem' rfl (by show r.x0 ≤ x + 1; omega) (by show x + 1 ≤ r.x1; omega)
    exact (hsides .east).1 hn
  · exact (hsides .west).2 (hr.not_mem_left rfl (by show x - 1 = r.x0 - 1; omega))
  · exact (hsides .east).2 (hr.not_mem_right rfl (by show x + 1 = r.x1 + 1; omega))

/-- Two rows of tiles of a tiling on overlapping rows agree. -/
theorem agree_of_tiling {τ : Cell → WangTile} (ht : IsWangTiling T S frame τ) {r c : Row}
    (hr : IsRowOf S r) (hc : IsRowOf S c) (hov : Overlap r c) :
    Agree r c (fun x => τ (x, r.y)) (fun x => τ (x, c.y)) := by
  intro x a1 a2 a3 a4
  have hxr : S (x, r.y) := hr.mem' rfl a1 a2
  have hxc : S (x, c.y) := hc.mem' rfl a3 a4
  obtain ⟨-, hsides⟩ := ht _ hxr
  rcases hov.1 with hy | hy
  · rw [facing_of_gt (r := r) (c := c) (by omega), facing_of_lt (r := c) (c := r) (by omega)]
    have e : neighbor (x, r.y) .south = (x, c.y) := by
      show (x, r.y + 1) = (x, c.y)
      rw [hy]
    have := (hsides .south).1 (by rw [e]; exact hxc)
    rw [e] at this
    exact this
  · rw [facing_of_lt (r := r) (c := c) (by omega), facing_of_gt (r := c) (c := r) (by omega)]
    have e : neighbor (x, r.y) .north = (x, c.y) := by
      show (x, r.y - 1) = (x, c.y)
      rw [← hy]
      simp
    have := (hsides .north).1 (by rw [e]; exact hxc)
    rw [e] at this
    exact this

/-- **Rows of tiles that agree form a tiling.** A placement that is a row of tiles on every
row of a finite set, and whose rows of tiles agree on every pair of overlapping rows, is a
tiling of the set. -/
theorem isWangTiling_of_rows {τ : Cell → WangTile}
    (hfin : ∃ cells : List Cell, ∀ c, S c → c ∈ cells)
    (hrow : ∀ r, IsRowOf S r → RowOK T S frame r (fun x => τ (x, r.y)))
    (hagree : ∀ r c, IsRowOf S r → IsRowOf S c → Overlap r c →
      Agree r c (fun x => τ (x, r.y)) (fun x => τ (x, c.y))) :
    IsWangTiling T S frame τ := by
  intro cell hcell
  obtain ⟨r, hr, hcr⟩ := exists_row hfin hcell
  obtain ⟨cx, cy⟩ := cell
  obtain ⟨hy, h1, h2⟩ := hcr
  simp only at hy h1 h2
  subst hy
  obtain ⟨hmem, heast, hwest, hend, hvert⟩ := hrow r hr cx h1 h2
  refine ⟨hmem, fun d => ?_⟩
  -- the vertical sides, through the row of the neighbor
  have vert : ∀ v, IsVert v → (S (neighbor (cx, r.y) v) →
      (τ (cx, r.y)).color v = (τ (neighbor (cx, r.y) v)).color v.opposite) := by
    intro v hv hn
    obtain ⟨c, hc, hcc⟩ := exists_row hfin hn
    obtain ⟨hcy, hc1, hc2⟩ := hcc
    rcases hv with rfl | rfl
    · simp only [neighbor] at hcy hc1 hc2 ⊢
      have hov : Overlap r c := ⟨Or.inr (by omega), by omega, by omega⟩
      have := hagree r c hr hc hov cx h1 h2 (by omega) (by omega)
      rw [facing_of_lt (r := r) (c := c) (by omega), facing_of_gt (r := c) (c := r) (by omega)]
        at this
      rw [this, ← hcy]
      rfl
    · simp only [neighbor] at hcy hc1 hc2 ⊢
      have hov : Overlap r c := ⟨Or.inl (by omega), by omega, by omega⟩
      have := hagree r c hr hc hov cx h1 h2 (by omega) (by omega)
      rw [facing_of_gt (r := r) (c := c) (by omega), facing_of_lt (r := c) (c := r) (by omega)]
        at this
      rw [this, ← hcy]
      rfl
  cases d with
  | north => exact ⟨vert .north (Or.inl rfl), hvert .north (Or.inl rfl)⟩
  | south => exact ⟨vert .south (Or.inr rfl), hvert .south (Or.inr rfl)⟩
  | east =>
    constructor
    · intro hn
      have hlt : cx < r.x1 := by
        apply Classical.byContradiction
        intro hge
        exact hr.not_mem_right (c := neighbor (cx, r.y) .east) rfl
          (by show cx + 1 = r.x1 + 1; omega) hn
      exact heast hlt
    · intro hn
      have hx : cx = r.x1 := by
        apply Classical.byContradiction
        intro hne
        exact hn (hr.mem' rfl (by show r.x0 ≤ cx + 1; omega) (by show cx + 1 ≤ r.x1; omega))
      exact hend hx
  | west =>
    constructor
    · intro hn
      have hlt : r.x0 < cx := by
        apply Classical.byContradiction
        intro hge
        exact hr.not_mem_left (c := neighbor (cx, r.y) .west) rfl
          (by show cx - 1 = r.x0 - 1; omega) hn
      have := (hrow r hr (cx - 1) (by omega) (by omega)).2.1 (by omega)
      have e : cx - 1 + 1 = cx := by omega
      rw [e] at this
      exact this.symm
    · intro hn
      have hx : cx = r.x0 := by
        apply Classical.byContradiction
        intro hne
        exact hn (hr.mem' rfl (by show r.x0 ≤ cx - 1; omega) (by show cx - 1 ≤ r.x1; omega))
      exact hwest hx

end Rows

/-! ## Positions in a list of rows -/

theorem exists_index_of_mem_take {rows : List Row} {m : Nat} {r : Row} (h : r ∈ rows.take m) :
    ∃ j, ∃ hj : j < rows.length, j < m ∧ rows[j] = r := by
  obtain ⟨j, hj, e⟩ := List.mem_take_iff_getElem.mp h
  exact ⟨j, by omega, by omega, e⟩

theorem mem_take_of_index {rows : List Row} {m j : Nat} (hj : j < rows.length) (hjm : j < m) :
    rows[j] ∈ rows.take m :=
  List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩

theorem take_succ_eq {rows : List Row} {m : Nat} (hm : m < rows.length) :
    rows.take (m + 1) = rows.take m ++ [rows[m]] := by
  rw [List.take_add_one]
  simp [List.getElem?_eq_getElem hm]

theorem getElem_zero_of_head {rows : List Row} {r : Row} (h : rows.head? = some r)
    (h0 : 0 < rows.length) : rows[0] = r := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] at h
  exact Option.some.inj h

/-! ## Assembling a tiling from messages -/

section Assemble

variable {T : List WangTile} {S : Cell → Prop} {frame : Cell → Side → Nat}
variable (T S frame)
variable (MsgOK : Row → Row → (Int → WangTile) → Prop) (Accept : Row → Prop)

/-- The invariant of the assembly of a tiling: the placement `τ` is a row of tiles on every row
of the list `done`, its rows of tiles on overlapping rows of `done` agree, and every row
outside `done` that overlaps a row of `done` accepts the row of tiles there. -/
def AssembleInv (done : List Row) (τ : Cell → WangTile) : Prop :=
  (∀ r ∈ done, RowOK T S frame r (fun x => τ (x, r.y))) ∧
  (∀ r ∈ done, ∀ c ∈ done, Overlap r c → Agree r c (fun x => τ (x, r.y)) (fun x => τ (x, c.y))) ∧
  (∀ r ∈ done, ∀ c, IsRowOf S c → Overlap r c → c ∉ done → MsgOK c r (fun x => τ (x, r.y)))

variable {T S frame MsgOK Accept}

/-- **A tiling from one accepted row.** If the messages satisfy the two conditions of
inversion, a region with an accepted row has a tiling. -/
theorem exists_tiling_of_accept (hR : IsRegion S)
    (hloc : ∀ c r ρ ρ', (∀ x, r.x0 ≤ x → x ≤ r.x1 → ρ x = ρ' x) → MsgOK c r ρ → MsgOK c r ρ')
    (hs_msg : ∀ c p ρ, IsRowOf S c → IsRowOf S p → Overlap c p → MsgOK c p ρ →
      ∃ σ, RowOK T S frame c σ ∧ Agree c p σ ρ ∧
        ∀ c', IsRowOf S c' → Overlap c c' → c' ≠ p → MsgOK c' c σ)
    (hs_root : ∀ r, IsRowOf S r → Accept r →
      ∃ σ, RowOK T S frame r σ ∧ ∀ c', IsRowOf S c' → Overlap r c' → MsgOK c' r σ)
    {r0 : Row} (hr0 : IsRowOf S r0) (hacc : Accept r0) :
    ∃ τ, IsWangTiling T S frame τ := by
  obtain ⟨rows, hhead, hord⟩ := exists_rowOrder hR hr0
  have hlen : 0 < rows.length := List.length_pos_iff.mpr hord.2.2.ne_nil
  have h0 : rows[0] = r0 := getElem_zero_of_head hhead hlen
  have hrowsS : ∀ r, r ∈ rows → IsRowOf S r := fun r hr => (hord.2.1 r).mp hr
  have key : ∀ m, 1 ≤ m → m ≤ rows.length →
      ∃ τ, AssembleInv T S frame MsgOK (rows.take m) τ := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro _ hm2
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · -- the first row
        subst hm0
        obtain ⟨σ, hσ, hmsg⟩ := hs_root r0 hr0 hacc
        have e1 : rows.take 1 = [r0] := by
          rw [take_succ_eq hlen, h0]
          simp
        refine ⟨fun c => σ c.1, ?_, ?_, ?_⟩
        · intro r hr
          rw [e1, List.mem_singleton] at hr
          subst hr
          exact hσ
        · intro r hr c hc hov
          rw [e1, List.mem_singleton] at hr hc
          subst hr; subst hc
          exact absurd rfl hov.ne
        · intro r hr c hc hov _
          rw [e1, List.mem_singleton] at hr
          subst hr
          exact hmsg c hc hov
      · obtain ⟨τ, hi, hii, hiii⟩ := ih hmpos (by omega)
        have hm : m < rows.length := by omega
        -- the new row and its parent
        obtain ⟨j, hj, hov, huniq⟩ := hord.exists_parent m hm hmpos
        have hjl : j < rows.length := by omega
        have hpm : rows[j] ∈ rows.take m := mem_take_of_index hjl hj
        have hnew : rows[m] ∉ rows.take m := by
          intro h
          obtain ⟨k, hk, hkm, e⟩ := exists_index_of_mem_take h
          have := hord.1.eq_of_getElem_eq hk hm e
          omega
        have hrm : IsRowOf S rows[m] := hrowsS _ (List.getElem_mem hm)
        have hrp : IsRowOf S rows[j] := hrowsS _ (List.getElem_mem hjl)
        have hparent : ∀ r ∈ rows.take m, Overlap rows[m] r → r = rows[j] := by
          intro r hr hov'
          obtain ⟨k, hk, hkm, rfl⟩ := exists_index_of_mem_take hr
          have := huniq k hkm hov'
          subst this
          rfl
        obtain ⟨σ, hσ, hag, hmsg⟩ := hs_msg rows[m] rows[j] (fun x => τ (x, rows[j].y)) hrm hrp
          hov (hiii _ hpm _ hrm hov.symm hnew)
        -- the new placement
        let τ' : Cell → WangTile := fun c =>
          if c.2 = rows[m].y ∧ rows[m].x0 ≤ c.1 ∧ c.1 ≤ rows[m].x1 then σ c.1 else τ c
        have hnewrow : ∀ x, rows[m].x0 ≤ x → x ≤ rows[m].x1 → σ x = τ' (x, rows[m].y) := by
          intro x h1 h2
          show σ x = if _ then _ else _
          rw [ite_eq_left ⟨rfl, h1, h2⟩]
        have hold : ∀ r ∈ rows.take m, ∀ x, r.x0 ≤ x → x ≤ r.x1 → τ (x, r.y) = τ' (x, r.y) := by
          intro r hr x h1 h2
          have hrS := hrowsS r (List.mem_of_mem_take hr)
          have hne : r ≠ rows[m] := fun e => hnew (e ▸ hr)
          show τ (x, r.y) = if _ then _ else _
          rw [ite_eq_right]
          intro hin
          exact hne (hrS.eq_of_mem hrm ⟨rfl, h1, h2⟩ ⟨hin.1, hin.2.1, hin.2.2⟩)
        rw [take_succ_eq hm]
        refine ⟨τ', ?_, ?_, ?_⟩
        · intro r hr
          rcases List.mem_append.mp hr with hr | hr
          · exact (hi r hr).congr (hold r hr)
          · rw [List.mem_singleton] at hr
            subst hr
            exact hσ.congr hnewrow
        · intro r hr c hc hrc
          rcases List.mem_append.mp hr with hr | hr <;>
            rcases List.mem_append.mp hc with hc | hc
          · exact (hii r hr c hc hrc).congr (hold r hr) (hold c hc)
          · rw [List.mem_singleton] at hc
            subst hc
            have e := hparent r hr hrc.symm
            subst e
            exact (hag.symm).congr (hold _ hpm) hnewrow
          · rw [List.mem_singleton] at hr
            subst hr
            have e := hparent c hc hrc
            subst e
            exact hag.congr hnewrow (hold _ hpm)
          · rw [List.mem_singleton] at hr hc
            subst hr; subst hc
            exact absurd rfl hrc.ne
        · intro r hr c hc hrc hcn
          have hcn' : c ∉ rows.take m := fun h => hcn (List.mem_append_left _ h)
          rcases List.mem_append.mp hr with hr | hr
          · exact hloc c r _ _ (hold r hr) (hiii r hr c hc hrc hcn')
          · rw [List.mem_singleton] at hr
            subst hr
            have hcp : c ≠ rows[j] := fun e => hcn' (e ▸ hpm)
            exact hloc c _ _ _ hnewrow (hmsg c hc hrc hcp)
  obtain ⟨τ, hi, hii, -⟩ := key rows.length hlen (Nat.le_refl _)
  rw [List.take_length] at hi hii
  exact ⟨τ, isWangTiling_of_rows hR.2.1 (fun r hr => hi r ((hord.2.1 r).mpr hr))
    (fun r c hr hc hov => hii r ((hord.2.1 r).mpr hr) c ((hord.2.1 c).mpr hc) hov)⟩

/-- **Every row of a tiled region is accepted.** If the messages satisfy the two conditions of
construction, every row of a region with a tiling is accepted. -/
theorem accept_of_tiling (hR : IsRegion S)
    (hc_msg : ∀ τ, IsWangTiling T S frame τ → ∀ c p, IsRowOf S c → IsRowOf S p → Overlap c p →
      (∀ c', IsRowOf S c' → Overlap c c' → c' ≠ p → MsgOK c' c (fun x => τ (x, c.y))) →
      MsgOK c p (fun x => τ (x, p.y)))
    (hc_root : ∀ τ, IsWangTiling T S frame τ → ∀ r, IsRowOf S r →
      (∀ c', IsRowOf S c' → Overlap r c' → MsgOK c' r (fun x => τ (x, r.y))) → Accept r)
    {τ : Cell → WangTile} (ht : IsWangTiling T S frame τ) {r0 : Row} (hr0 : IsRowOf S r0) :
    Accept r0 := by
  obtain ⟨rows, hhead, hord⟩ := exists_rowOrder hR hr0
  have hlen : 0 < rows.length := List.length_pos_iff.mpr hord.2.2.ne_nil
  have h0 : rows[0] = r0 := getElem_zero_of_head hhead hlen
  have hrowsS : ∀ r, r ∈ rows → IsRowOf S r := fun r hr => (hord.2.1 r).mp hr
  -- every row sends its message to every earlier row that it overlaps, its parent
  have key : ∀ d i (hi : i < rows.length), rows.length - i ≤ d → 0 < i → ∀ j (hj : j < i),
      Overlap rows[i] rows[j] → MsgOK rows[i] rows[j] (fun x => τ (x, rows[j].y)) := by
    intro d
    induction d with
    | zero => intro i hi hd; omega
    | succ d ih =>
      intro i hi hd hi0 j hj hov
      obtain ⟨j₀, hj₀, -, huniq⟩ := hord.exists_parent i hi hi0
      have hjj : j = j₀ := huniq j hj hov
      apply hc_msg τ ht _ _ (hrowsS _ (List.getElem_mem hi)) (hrowsS _ (List.getElem_mem (by omega)))
        hov
      intro c' hc' hov' hne
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((hord.2.1 c').mpr hc')
      rcases Nat.lt_trichotomy k i with hki | hki | hki
      · exfalso
        apply hne
        have := huniq k hki hov'
        subst this
        subst hjj
        rfl
      · subst hki
        exact absurd rfl hov'.ne
      · exact ih k hk (by omega) (by omega) i hki hov'.symm
  apply hc_root τ ht r0 hr0
  intro c' hc' hov
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((hord.2.1 c').mpr hc')
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      rw [h0] at hov
      exact absurd rfl hov.ne
    · exact h
  have := key rows.length k hk (by omega) hk0 0 hk0 (by rw [h0]; exact hov.symm)
  rw [h0] at this
  exact this

/-- **Tilings and messages on the tree of rows.** If the messages satisfy the four conditions
of inversion and construction, a region has a tiling exactly if every row is accepted. -/
theorem exists_tiling_iff_forall_accept (hR : IsRegion S)
    (hloc : ∀ c r ρ ρ', (∀ x, r.x0 ≤ x → x ≤ r.x1 → ρ x = ρ' x) → MsgOK c r ρ → MsgOK c r ρ')
    (hs_msg : ∀ c p ρ, IsRowOf S c → IsRowOf S p → Overlap c p → MsgOK c p ρ →
      ∃ σ, RowOK T S frame c σ ∧ Agree c p σ ρ ∧
        ∀ c', IsRowOf S c' → Overlap c c' → c' ≠ p → MsgOK c' c σ)
    (hs_root : ∀ r, IsRowOf S r → Accept r →
      ∃ σ, RowOK T S frame r σ ∧ ∀ c', IsRowOf S c' → Overlap r c' → MsgOK c' r σ)
    (hc_msg : ∀ τ, IsWangTiling T S frame τ → ∀ c p, IsRowOf S c → IsRowOf S p → Overlap c p →
      (∀ c', IsRowOf S c' → Overlap c c' → c' ≠ p → MsgOK c' c (fun x => τ (x, c.y))) →
      MsgOK c p (fun x => τ (x, p.y)))
    (hc_root : ∀ τ, IsWangTiling T S frame τ → ∀ r, IsRowOf S r →
      (∀ c', IsRowOf S c' → Overlap r c' → MsgOK c' r (fun x => τ (x, r.y))) → Accept r) :
    (∃ τ, IsWangTiling T S frame τ) ↔ ∀ r, IsRowOf S r → Accept r := by
  constructor
  · rintro ⟨τ, ht⟩ r hr
    exact accept_of_tiling hR hc_msg hc_root ht hr
  · intro h
    obtain ⟨c, hc⟩ := hR.1
    obtain ⟨r, hr, -⟩ := exists_row hR.2.1 hc
    exact exists_tiling_of_accept hR hloc hs_msg hs_root hr (h r hr)

end Assemble

end Tiling.Wang4
