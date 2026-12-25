module

public import Tiling.Wang4.MsgShape
import Lean.Elab.Tactic.Omega

/-!
# Messages of special-column words: correctness of the algorithm

Let `T` be a list of tiles whose rows show special-column words `gw γ k` on their north sides,
on every segment of columns (`RowShape T γ`). Then a region has a tiling exactly if every row
is accepted, that is, the fact `suf` holds at the west end of every row with the color of the
frame (`exists_tiling_iff_accept`).

The proof applies the theorem on messages along the tree of rows
(`exists_tiling_iff_forall_accept`) to the relation `MsgAcc c r ρ`: the word of the row of
tiles `ρ` on the common edges of `r` with the overlapping row `c` is accepted, that is, it is a
special-column word whose message `key` the row `c` sends, or the word of zeros, whose message
`zero` the row `c` sends. The four conditions of the theorem follow from the correspondence of
facts and scans (`rowScan_of_key`, `key_of_rowScan`, …) and of scans and accepted words
(`acc_of_rowScan`, `rowScan_of_rowOK`). The geometric facts used are that the common edges of
two overlapping rows form an interval of common edges of each of them (`iface_of_overlap`),
that intervals of common edges with a common column are equal (`iface_unique`), and that every
interval of common edges of a row is the set of common edges with a neighboring row
(`neighbor_row`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo

/-- **Rows of special-column words.** The rows of tiles of `T` show special-column words
`gw γ k` on their north sides, on every segment of columns. -/
def RowShape (T : List WangTile) (γ : Nat) : Prop :=
  ∀ (ρ : Int → WangTile) (s e : Int), s ≤ e → (∀ x, s ≤ x → x ≤ e → ρ x ∈ T) →
    (∀ x, s ≤ x → x < e → (ρ x).east = (ρ (x + 1)).west) →
    ∃ k, s ≤ k ∧ k ≤ e + 1 ∧ ∀ x, s ≤ x → x ≤ e → (ρ x).north = gw γ k x

/-- The word of the row of tiles `ρ` on the row `r`, on the common edges with the row `c`, is
accepted: on every interval of common edges of `r` on the side of `c` that meets the columns
of `c`. -/
def MsgAcc (T : List WangTile) (γ : Nat) (S : Cell → Prop) (frame : Cell → Side → Nat)
    (c r : Row) (ρ : Int → WangTile) : Prop :=
  ∀ s e, IsIface S (facing r c) r.y s e → r.x0 ≤ s → e ≤ r.x1 → c.x0 ≤ e → s ≤ c.x1 →
    Acc T γ S frame (facing r c) r.y s e ρ

/-! ## Geometry of the common edges -/

section Geometry

variable {S : Cell → Prop}

theorem facing_props {r c : Row} (hov : Overlap r c) :
    IsVert (facing r c) ∧ facing c r = (facing r c).opposite ∧
      ∀ x, neighbor (x, r.y) (facing r c) = (x, c.y) := by
  rcases hov.1 with h | h
  · rw [facing_of_gt (r := r) (c := c) (by omega), facing_of_lt (r := c) (c := r) (by omega)]
    refine ⟨Or.inr rfl, rfl, fun x => ?_⟩
    show (x, r.y + 1) = (x, c.y)
    rw [h]
  · rw [facing_of_lt (r := r) (c := c) (by omega), facing_of_gt (r := c) (c := r) (by omega)]
    refine ⟨Or.inl rfl, rfl, fun x => ?_⟩
    show (x, r.y - 1) = (x, c.y)
    congr 1
    omega

/-- **The common edges of two overlapping rows** form an interval of common edges. -/
theorem iface_of_overlap {r c : Row} (hr : IsRowOf S r) (hc : IsRowOf S c) (hov : Overlap r c) :
    IsIface S (facing r c) r.y (max r.x0 c.x0) (min r.x1 c.x1) := by
  obtain ⟨-, -, hnb⟩ := facing_props hov
  have hr0 := hr.1
  have hc0 := hc.1
  have h1 := hov.2.1
  have h2 := hov.2.2
  refine ⟨by omega, fun x a1 a2 => ⟨hr.mem' rfl (by omega) (by omega), ?_⟩, ?_, ?_⟩
  · rw [hnb]; exact hc.mem' rfl (by omega) (by omega)
  · by_cases h : r.x0 ≤ c.x0
    · right
      show ¬ S (neighbor (max r.x0 c.x0 - 1, r.y) (facing r c))
      rw [hnb]
      exact hc.not_mem_left rfl (by show max r.x0 c.x0 - 1 = c.x0 - 1; omega)
    · left
      exact hr.not_mem_left rfl (by show max r.x0 c.x0 - 1 = r.x0 - 1; omega)
  · by_cases h : r.x1 ≤ c.x1
    · left
      exact hr.not_mem_right rfl (by show min r.x1 c.x1 + 1 = r.x1 + 1; omega)
    · right
      show ¬ S (neighbor (min r.x1 c.x1 + 1, r.y) (facing r c))
      rw [hnb]
      exact hc.not_mem_right rfl (by show min r.x1 c.x1 + 1 = c.x1 + 1; omega)

/-- **Intervals of common edges with a common column are equal.** -/
theorem iface_unique {w : Side} {y s e s' e' : Int} (hI : IsIface S w y s e)
    (hI' : IsIface S w y s' e') {x : Int} (h1 : s ≤ x) (h2 : x ≤ e) (h1' : s' ≤ x)
    (h2' : x ≤ e') : s = s' ∧ e = e' := by
  have start : ∀ {a b c d : Int}, IsIface S w y a b → IsIface S w y c d → a ≤ x →
      x ≤ b → c ≤ x → c ≤ a := by
    intro a b c d hA hC ha hb hc
    apply Classical.byContradiction
    intro hlt
    have := hA.2.1 (c - 1) (by omega) (by omega)
    rcases hC.2.2.1 with h | h
    · exact h this.1
    · exact h this.2
  have stop : ∀ {a b c d : Int}, IsIface S w y a b → IsIface S w y c d → x ≤ b →
      c ≤ x → x ≤ d → d ≤ b := by
    intro a b c d hA hC hb hc hd
    apply Classical.byContradiction
    intro hlt
    have := hC.2.1 (b + 1) (by omega) (by omega)
    rcases hA.2.2.2 with h | h
    · exact h this.1
    · exact h this.2
  have a1 := start hI hI' h1 h2 h1'
  have a2 := start hI' hI h1' h2' h1
  have b1 := stop hI hI' h2 h1' h2'
  have b2 := stop hI' hI h2' h1 h2
  exact ⟨by omega, by omega⟩

/-- An interval of common edges that meets the columns of the row on its side lies within
them. -/
theorem iface_within {w : Side} {y s e : Int} (hI : IsIface S w y s e) {c : Row}
    (hc : IsRowOf S c) (hline : ∀ x, neighbor (x, y) w = (x, c.y)) (h1 : c.x0 ≤ e)
    (h2 : s ≤ c.x1) : c.x0 ≤ s ∧ e ≤ c.x1 := by
  constructor
  · apply Classical.byContradiction
    intro hlt
    have := (hI.2.1 (c.x0 - 1) (by omega) (by omega)).2
    rw [hline] at this
    exact hc.not_mem_left rfl rfl this
  · apply Classical.byContradiction
    intro hlt
    have := (hI.2.1 (c.x1 + 1) (by omega) (by omega)).2
    rw [hline] at this
    exact hc.not_mem_right rfl rfl this

/-- An interval of common edges seen from the row on the other side. -/
theorem iface_swap {v w : Side} {y y' s e : Int} (hI : IsIface S v y s e)
    (h1 : ∀ x, neighbor (x, y) v = (x, y')) (h2 : ∀ x, neighbor (x, y') w = (x, y)) :
    IsIface S w y' s e := by
  obtain ⟨hse, hin, hst, hen⟩ := hI
  refine ⟨hse, fun x a1 a2 => ?_, ?_, ?_⟩
  · have := hin x a1 a2
    rw [h1] at this
    rw [h2]
    exact ⟨this.2, this.1⟩
  · show ¬ S (s - 1, y') ∨ ¬ S (neighbor (s - 1, y') w)
    have hst' : ¬ S (s - 1, y) ∨ ¬ S (neighbor (s - 1, y) v) := hst
    rw [h1] at hst'
    rw [h2]
    exact hst'.symm
  · show ¬ S (e + 1, y') ∨ ¬ S (neighbor (e + 1, y') w)
    have hen' : ¬ S (e + 1, y) ∨ ¬ S (neighbor (e + 1, y) v) := hen
    rw [h1] at hen'
    rw [h2]
    exact hen'.symm

/-- **The neighboring row** of a column with a neighbor on a vertical side. -/
theorem neighbor_row (hfin : ∃ cells : List Cell, ∀ c, S c → c ∈ cells) {r : Row} {w : Side}
    (hw : IsVert w) {x : Int} (h1 : r.x0 ≤ x) (h2 : x ≤ r.x1) (hn : S (neighbor (x, r.y) w)) :
    ∃ c, IsRowOf S c ∧ Overlap r c ∧ facing r c = w ∧ c.x0 ≤ x ∧ x ≤ c.x1 := by
  obtain ⟨c, hc, hcm⟩ := exists_row hfin hn
  obtain ⟨hy, hc1, hc2⟩ := hcm
  rcases hw with rfl | rfl
  · simp only [neighbor] at hy hc1 hc2
    exact ⟨c, hc, ⟨Or.inr (by omega), by omega, by omega⟩, facing_of_lt (by omega), hc1, hc2⟩
  · simp only [neighbor] at hy hc1 hc2
    exact ⟨c, hc, ⟨Or.inl (by omega), by omega, by omega⟩, facing_of_gt (by omega), hc1, hc2⟩

end Geometry

/-! ## The four conditions of the messages -/

section Hyp

variable {T : List WangTile} {γ : Nat} {S : Cell → Prop} {frame : Cell → Side → Nat}

theorem Acc.congr {v : Side} {y s e : Int} {ρ ρ' : Int → WangTile}
    (h : ∀ x, s ≤ x → x ≤ e → ρ x = ρ' x) (ha : Acc T γ S frame v y s e ρ) :
    Acc T γ S frame v y s e ρ' := by
  rcases ha with ⟨k, h1, h2, hw, hk⟩ | ⟨hw, hz⟩
  · exact Or.inl ⟨k, h1, h2, fun x a b => by rw [← h x a b]; exact hw x a b, hk⟩
  · exact Or.inr ⟨fun x a b => by rw [← h x a b]; exact hw x a b, hz⟩

/-- An accepted word depends only on the tiles of the row. -/
theorem msgAcc_congr {c r : Row} {ρ ρ' : Int → WangTile}
    (h : ∀ x, r.x0 ≤ x → x ≤ r.x1 → ρ x = ρ' x) (hm : MsgAcc T γ S frame c r ρ) :
    MsgAcc T γ S frame c r ρ' :=
  fun s e hI hs he h1 h2 => (hm s e hI hs he h1 h2).congr fun x a b => h x (by omega) (by omega)

/-- An accepted word gives an entry of the hypothesis of the canonical scan. -/
theorem entry_of_acc {w : Side} {y s e : Int} {σ : Int → WangTile} {ex : Option (Side × Int)}
    (h : Acc T γ S frame w y s e σ) (hse : s ≤ e) :
    ∃ k, s ≤ k ∧ k ≤ e + 1 ∧ (∀ x, s ≤ x → x ≤ e → (σ x).color w = gw γ k x) ∧
      (k ≤ e → (ex = some (w, k) ∨ Holds T γ S frame (.key w.opposite (neighbor (k, y) w)))) ∧
      (k = e + 1 → (ex = some (w, e) ∨
        Holds T γ S frame (.zero w.opposite (neighbor (e, y) w)))) := by
  rcases h with ⟨k, h1, h2, hw, hk⟩ | ⟨hw, hz⟩
  · exact ⟨k, h1, by omega, hw, fun _ => Or.inr hk, fun h => absurd h (by omega)⟩
  · exact ⟨e + 1, by omega, Int.le_refl _, fun x a b => by rw [hw x a b, gw_lt (by omega)],
      fun h => absurd h (by omega), fun _ => Or.inr hz⟩

/-- **Inversion at a root**: an accepted row has a row of tiles whose words are accepted. -/
theorem msg_inv_root {r : Row} (hr : IsRowOf S r) (hacc : AcceptRow T γ S frame r) :
    ∃ σ, RowOK T S frame r σ ∧
      ∀ c', IsRowOf S c' → Overlap r c' → MsgAcc T γ S frame c' r σ := by
  obtain ⟨σ, hcol, fl, h⟩ := rowScan_of_accept hr hacc
  refine ⟨σ, rowOK_of_rowScan h, fun c' _ hov s e hI hs he _ _ => ?_⟩
  exact acc_of_rowScan h (facing_props hov).1 hI hs he (fun x _ _ h => by cases h)

/-- **Construction at a root**: in a tiling, a row whose words are accepted is accepted. -/
theorem msg_con_root (hfin : ∃ cells : List Cell, ∀ c, S c → c ∈ cells) {τ : Cell → WangTile}
    (ht : IsWangTiling T S frame τ) {r : Row} (hr : IsRowOf S r)
    (hms : ∀ c', IsRowOf S c' → Overlap r c' → MsgAcc T γ S frame c' r (fun x => τ (x, r.y))) :
    AcceptRow T γ S frame r := by
  refine accept_of_rowScan (rowScan_of_rowOK hr (rowOK_of_tiling ht hr) ?_) hr
  intro w s e hw hI hs he
  obtain ⟨c', hc', hov, hfc, h1, h2⟩ := neighbor_row hfin hw hs (by have := hI.1; omega)
    (hI.2.1 s (Int.le_refl _) hI.1).2
  have := hms c' hc' hov s e (by rw [hfc]; exact hI) hs he (by have := hI.1; omega) h2
  rw [hfc] at this
  exact entry_of_acc this hI.1

/-- **Inversion**: a row that sends an accepted word to an overlapping row has a row of tiles
with this word whose other words are accepted. -/
theorem msg_inv {c p : Row} {ρ : Int → WangTile} (hc : IsRowOf S c) (hp : IsRowOf S p)
    (hov : Overlap c p) (hm : MsgAcc T γ S frame c p ρ) :
    ∃ σ, RowOK T S frame c σ ∧ Agree c p σ ρ ∧
      ∀ c', IsRowOf S c' → Overlap c c' → c' ≠ p → MsgAcc T γ S frame c' c σ := by
  obtain ⟨hwv, -, hnbc⟩ := facing_props hov
  obtain ⟨-, hfc, hnbp⟩ := facing_props hov.symm
  have I0 := iface_of_overlap hp hc hov.symm
  have I1 := iface_of_overlap hc hp hov
  have em : max c.x0 p.x0 = max p.x0 c.x0 := by omega
  have en : min c.x1 p.x1 = min p.x1 c.x1 := by omega
  rw [em, en] at I1
  have hop : (facing p c).opposite = facing c p := hfc.symm
  have hc0 := hc.1
  have hp0 := hp.1
  have ho1 := hov.2.1
  have ho2 := hov.2.2
  -- the exemption lies in the interval of `p`
  have other : ∀ {k : Int}, max p.x0 c.x0 ≤ k → k ≤ min p.x1 c.x1 → ∀ c', IsRowOf S c' →
      Overlap c c' → c' ≠ p → ∀ s' e', IsIface S (facing c c') c.y s' e' → c'.x0 ≤ e' →
        s' ≤ c'.x1 → ∀ x, s' ≤ x → x ≤ e' → some (facing c p, k) ≠ some (facing c c', x) := by
    intro k hk1 hk2 c' hc' hov' hne s' e' hI' h1' h2' x hx1 hx2 hex
    have hpair := Option.some.inj hex
    have hside : facing c p = facing c c' := (Prod.mk.inj hpair).1
    have hkx : k = x := (Prod.mk.inj hpair).2
    subst hkx
    apply hne
    have hline' := (facing_props hov').2.2
    have hwithin := iface_within hI' hc' hline' h1' h2'
    have hy : c'.y = p.y := by
      have e1 := hline' k
      rw [← hside, hnbc] at e1
      exact (Prod.mk.inj e1).2.symm
    exact hc'.eq_of_mem hp (c := (k, p.y)) ⟨hy.symm, by show c'.x0 ≤ k; omega,
      by show k ≤ c'.x1; omega⟩ ⟨rfl, by show p.x0 ≤ k; omega, by show k ≤ p.x1; omega⟩
  rcases hm (max p.x0 c.x0) (min p.x1 c.x1) I0 (by omega) (by omega) (by omega) (by omega) with
    ⟨k, hk1, hk2, hword, hkey⟩ | ⟨hword, hzero⟩
  · rw [hop, hnbp] at hkey
    obtain ⟨-, -, σ, hcol, fl, hRS, hf, h1⟩ :=
      rowScan_of_key hkey hc (⟨rfl, by show c.x0 ≤ k; omega, by show k ≤ c.x1; omega⟩)
    refine ⟨σ, rowOK_of_rowScan hRS, fun x a1 a2 a3 a4 => ?_, fun c' hc' hov' hne s' e' hI' hs'
      he' h1' h2' => acc_of_rowScan hRS (facing_props hov').1 hI' hs' he'
        (other hk1 hk2 c' hc' hov' hne s' e' hI' h1' h2')⟩
    rw [keyWord_of_rowScan hRS hwv I1 (by omega) (by omega) hk1 hk2 hf h1 x (by omega) (by omega),
      hword x (by omega) (by omega)]
  · rw [hop, hnbp] at hzero
    obtain ⟨-, -, -, σ, hcol, fl, hRS, hf, h0⟩ :=
      rowScan_of_zero hzero hc (⟨rfl, by show c.x0 ≤ min p.x1 c.x1; omega,
        by show min p.x1 c.x1 ≤ c.x1; omega⟩)
    refine ⟨σ, rowOK_of_rowScan hRS, fun x a1 a2 a3 a4 => ?_, fun c' hc' hov' hne s' e' hI' hs'
      he' h1' h2' => acc_of_rowScan hRS (facing_props hov').1 hI' hs' he'
        (other (by omega) (Int.le_refl _) c' hc' hov' hne s' e' hI' h1' h2')⟩
    rw [zeroWord_of_rowScan hRS hwv I1 (by omega) (by omega) hf h0 x (by omega) (by omega),
      hword x (by omega) (by omega)]

/-- In a tiling, the word on the common edges of two overlapping rows is a special-column
word. -/
theorem tiling_word (hshape : RowShape T γ) {τ : Cell → WangTile}
    (ht : IsWangTiling T S frame τ) {p c : Row} (hp : IsRowOf S p) (hc : IsRowOf S c)
    (hov : Overlap p c) {s e : Int} (hse : s ≤ e) (h1 : p.x0 ≤ s) (h2 : c.x0 ≤ s)
    (h3 : e ≤ p.x1) (h4 : e ≤ c.x1) :
    ∃ k, s ≤ k ∧ k ≤ e + 1 ∧ ∀ x, s ≤ x → x ≤ e → (τ (x, p.y)).color (facing p c) = gw γ k x := by
  have hagree := agree_of_tiling ht hp hc hov
  rcases hov.1 with hy | hy
  · -- `c` lies below `p`: the north sides of `c`
    have hok := rowOK_of_tiling ht hc
    obtain ⟨k, hk1, hk2, hk⟩ := hshape (fun x => τ (x, c.y)) s e hse
      (fun x a b => (hok x (by omega) (by omega)).1)
      (fun x a b => (hok x (by omega) (by omega)).2.1 (by omega))
    refine ⟨k, hk1, hk2, fun x a b => ?_⟩
    rw [hagree x (by omega) (by omega) (by omega) (by omega),
      facing_of_lt (r := c) (c := p) (by omega)]
    exact hk x a b
  · -- `c` lies above `p`: the north sides of `p`
    have hok := rowOK_of_tiling ht hp
    obtain ⟨k, hk1, hk2, hk⟩ := hshape (fun x => τ (x, p.y)) s e hse
      (fun x a b => (hok x (by omega) (by omega)).1)
      (fun x a b => (hok x (by omega) (by omega)).2.1 (by omega))
    refine ⟨k, hk1, hk2, fun x a b => ?_⟩
    rw [facing_of_lt (r := p) (c := c) (by omega)]
    exact hk x a b

/-- **Construction**: in a tiling, a row whose words with all other overlapping rows are
accepted sends its word to the remaining overlapping row. -/
theorem msg_con (hfin : ∃ cells : List Cell, ∀ c, S c → c ∈ cells) (hshape : RowShape T γ)
    {τ : Cell → WangTile} (ht : IsWangTiling T S frame τ) {c p : Row} (hc : IsRowOf S c)
    (hp : IsRowOf S p) (hov : Overlap c p)
    (hms : ∀ c', IsRowOf S c' → Overlap c c' → c' ≠ p →
      MsgAcc T γ S frame c' c (fun x => τ (x, c.y))) :
    MsgAcc T γ S frame c p (fun x => τ (x, p.y)) := by
  intro s e hI hs he h1 h2
  obtain ⟨hwv, -, hnbc⟩ := facing_props hov
  obtain ⟨-, hfc, hnbp⟩ := facing_props hov.symm
  have hop : (facing p c).opposite = facing c p := hfc.symm
  have hwithin := iface_within hI hc hnbp h1 h2
  have I1 : IsIface S (facing c p) c.y s e := iface_swap hI hnbp hnbc
  have hse := hI.1
  obtain ⟨k, hk1, hk2, hword⟩ := tiling_word hshape ht hp hc hov.symm hse hs hwithin.1 he
    hwithin.2
  have hwordc : ∀ x, s ≤ x → x ≤ e → (τ (x, c.y)).color (facing c p) = gw γ k x := by
    intro x a1 a2
    rw [← hword x a1 a2]
    exact agree_of_tiling ht hc hp hov x (by omega) (by omega) (by omega) (by omega)
  -- the other intervals of common edges of `c` are accepted
  have hother : ∀ w' s' e', IsVert w' → IsIface S w' c.y s' e' → c.x0 ≤ s' → e' ≤ c.x1 →
      ¬ (w' = facing c p ∧ s' = s) → Acc T γ S frame w' c.y s' e' (fun x => τ (x, c.y)) := by
    intro w' s' e' hw' hI' hs' he' hne
    have hse' := hI'.1
    obtain ⟨c', hc', hov', hfc', a1, a2⟩ := neighbor_row hfin hw' hs' (by omega)
      (hI'.2.1 s' (Int.le_refl _) hse').2
    have hcp : c' ≠ p := by
      intro heq
      subst heq
      apply hne
      refine ⟨hfc'.symm, ?_⟩
      have I1' := iface_of_overlap hc hc' hov'
      rw [hfc'] at I1'
      have u1 := iface_unique hI' I1' (x := s') (Int.le_refl _) hse' (by omega) (by omega)
      rw [hfc'] at I1
      have u2 := iface_unique I1 I1' (x := s) (Int.le_refl _) hse (by omega) (by omega)
      omega
    have := hms c' hc' hov' hcp s' e' (by rw [hfc']; exact hI') hs' he' (by omega) a2
    rw [hfc'] at this
    exact this
  have hcell : ∀ x, s ≤ x → x ≤ e → S (neighbor (x, c.y) (facing c p)) :=
    fun x a b => (I1.2.1 x a b).2
  rcases Int.lt_or_eq_of_le hk2 with hlt | heq
  · -- the word with a special column
    have hRS := rowScan_of_rowOK (ex := some (facing c p, k)) hc (rowOK_of_tiling ht hc)
      (fun w' s' e' hw' hI' hs' he' => by
        by_cases hout : w' = facing c p ∧ s' = s
        · obtain ⟨hw'', hs''⟩ := hout
          subst hw''
          subst hs''
          have he'' : e' = e := (iface_unique hI' I1 (x := s') (Int.le_refl _) hI'.1
            (Int.le_refl _) hse).2
          subst he''
          exact ⟨k, hk1, by omega, hwordc, fun _ => Or.inl rfl, fun h => absurd h (by omega)⟩
        · exact entry_of_acc (hother w' s' e' hw' hI' hs' he' hout) hI'.1)
    have hf : canonFlag S (fun x => τ (x, c.y)) c.y (facing c p) k = false := by
      cases h : canonFlag S (fun x => τ (x, c.y)) c.y (facing c p) k
      · rfl
      · have := (canonFlag_iface I1 hk1 hk2 hwordc hk1 (by omega)).mp h
        omega
    have hkey := key_of_rowScan hRS hc hwv (by omega) (by omega) (hcell k hk1 (by omega)) hf
      (by rw [hwordc k hk1 (by omega), gw_self])
    left
    refine ⟨k, hk1, by omega, hword, ?_⟩
    rw [hop, hnbp]
    exact hkey
  · -- the word of zeros
    subst heq
    have hRS := rowScan_of_rowOK (ex := some (facing c p, e)) hc (rowOK_of_tiling ht hc)
      (fun w' s' e' hw' hI' hs' he' => by
        by_cases hout : w' = facing c p ∧ s' = s
        · obtain ⟨hw'', hs''⟩ := hout
          subst hw''
          subst hs''
          have he'' : e' = e := (iface_unique hI' I1 (x := s') (Int.le_refl _) hI'.1
            (Int.le_refl _) hse).2
          subst he''
          exact ⟨e' + 1, hk1, Int.le_refl _, hwordc, fun h => absurd h (by omega),
            fun _ => Or.inl rfl⟩
        · exact entry_of_acc (hother w' s' e' hw' hI' hs' he' hout) hI'.1)
    have hf : canonFlag S (fun x => τ (x, c.y)) c.y (facing c p) e = false := by
      cases h : canonFlag S (fun x => τ (x, c.y)) c.y (facing c p) e
      · rfl
      · have := (canonFlag_iface I1 hk1 hk2 hwordc hse (Int.le_refl _)).mp h
        omega
    have hzero := zero_of_rowScan hRS hc hwv (by omega) (by omega) (hcell e hse (Int.le_refl _))
      I1.2.2.2 hf (by rw [hwordc e hse (Int.le_refl _), gw_lt (by omega)])
    right
    refine ⟨fun x a b => by rw [hword x a b, gw_lt (by omega)], ?_⟩
    rw [hop, hnbp]
    exact hzero

/-- **Correctness of the algorithm of special-column words.** If the rows of tiles of `T` show
special-column words on their north sides, a region has a tiling exactly if every row is
accepted. -/
theorem exists_tiling_iff_accept (hR : IsRegion S) (hshape : RowShape T γ) :
    (∃ τ, IsWangTiling T S frame τ) ↔ ∀ r, IsRowOf S r → AcceptRow T γ S frame r :=
  exists_tiling_iff_forall_accept hR (MsgOK := MsgAcc T γ S frame)
    (fun _ _ _ _ h hm => msgAcc_congr h hm)
    (fun _ _ _ hc hp hov hm => msg_inv hc hp hov hm)
    (fun _ hr h => msg_inv_root hr h)
    (fun _ ht _ _ hc hp hov hms => msg_con hR.2.1 hshape ht hc hp hov hms)
    (fun _ ht _ hr hms => msg_con_root hR.2.1 ht hr hms)

end Hyp

end Tiling.Wang4
