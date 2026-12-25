module

public import Tiling.Wang4.MsgAutPath
import Lean.Elab.Tactic.Omega

/-!
# Messages as layered automata: correctness of the algorithm

Let `T` be a list of binary tiles in which every tile with the west color `0` has the color
`0` on its north, east and south sides. Then a region has a tiling exactly if every row is
accepted (`exists_tiling_iff_acceptA`).

The proof applies the theorem on messages along the tree of rows
(`exists_tiling_iff_forall_accept`) to the relation `MsgOKA c r ρ`: the word of the row of tiles
`ρ` on the common edges of `r` with `c` labels a path of the message automaton of `c`, from the
initial to the final state. A scan of a row gives paths on its checked intervals of common edges
(`path_of_scan`); conversely, paths on the intervals of common edges of a row of tiles give a
scan (`rowScanA_of_paths`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo

/-- The word of the row of tiles `ρ` on the row `r`, on the common edges with the row `c`,
labels a path of the message automaton of `c` from its initial to its final state. -/
def MsgOKA (T : List WangTile) (S : Cell → Prop) (frame : Cell → Side → Nat) (c r : Row)
    (ρ : Int → WangTile) : Prop :=
  ∀ s e, IsIface S (facing r c) r.y s e → r.x0 ≤ s → e ≤ r.x1 → c.x0 ≤ e → s ≤ c.x1 →
    ∃ js : Int → Nat, js s = 0 ∧ js (e + 1) = 0 ∧ ∀ x, s ≤ x → x ≤ e →
      AHolds T S frame (.tr (facing c r) (x, c.y) (js x) (js (x + 1))
        ((ρ x).color (facing r c)))

section Correct

variable {T : List WangTile} {S : Cell → Prop} {frame : Cell → Side → Nat}

theorem vert_line {u : Side} (hu : IsVert u) (y : Int) :
    ∃ y', (∀ x, neighbor (x, y) u = (x, y')) ∧ (∀ x, neighbor (x, y') u.opposite = (x, y)) := by
  rcases hu with rfl | rfl
  · refine ⟨y - 1, fun x => rfl, fun x => ?_⟩
    show (x, y - 1 + 1) = (x, y)
    congr 1
    omega
  · refine ⟨y + 1, fun x => rfl, fun x => ?_⟩
    show (x, y + 1 - 1) = (x, y)
    congr 1
    omega

/-- **A scan is a row of tiles.** -/
theorem rowOK_of_rowScanA {r : Row} {fr : Side → Int → Bool} {ρ : Int → WangTile}
    {hc : Int → Nat} {q : Side → Int → Nat} (h : RowScanA T S frame r fr ρ hc q) :
    RowOK T S frame r ρ := by
  obtain ⟨hw, he, -, -, hcol⟩ := h
  intro x h1 h2
  obtain ⟨-, ht, hwest, heast, hsides⟩ := hcol x h1 h2
  refine ⟨ht, fun hx => ?_, fun hx => ?_, fun hx => ?_, fun v hv hn => ?_⟩
  · rw [heast, (hcol (x + 1) (by omega) (by omega)).2.2.1]
  · subst hx; rw [hwest, hw]
  · subst hx; rw [heast, he]
  · obtain ⟨req, hstep, -⟩ := hsides v hv
    rcases hstep with ⟨-, -, -, hb, -⟩ | ⟨h3, -⟩ | ⟨h3, -⟩
    · exact hb
    · exact absurd h3 hn
    · exact absurd h3 hn

/-- **A scan gives paths** on its checked intervals of common edges. -/
theorem path_of_scan {r : Row} {fr : Side → Int → Bool} {ρ : Int → WangTile} {hc : Int → Nat}
    {q : Side → Int → Nat} (h : RowScanA T S frame r fr ρ hc q) (hr : IsRowOf S r) {u : Side}
    (hu : IsVert u) {s e : Int} (hI : IsIface S u r.y s e) (hs : r.x0 ≤ s) (he : e ≤ r.x1)
    (hfr : ∀ x, s ≤ x → x ≤ e → fr u x = false) :
    q u s = 0 ∧ q u (e + 1) = 0 ∧ ∀ x, s ≤ x → x ≤ e →
      AHolds T S frame (.tr u.opposite (neighbor (x, r.y) u) (q u x) (q u (x + 1))
        ((ρ x).color u)) := by
  have hse := hI.1
  have htr : ∀ x, s ≤ x → x ≤ e →
      AHolds T S frame (.tr u.opposite (neighbor (x, r.y) u) (q u x) (q u (x + 1))
        ((ρ x).color u)) := by
    intro x h1 h2
    obtain ⟨-, -, -, -, hsides⟩ := h.2.2.2.2 x (by omega) (by omega)
    obtain ⟨req, hst, ho⟩ := hsides u hu
    rw [hfr x h1 h2] at hst
    rcases hst with ⟨hn, -⟩ | ⟨-, -, rfl⟩ | ⟨-, hf, -⟩
    · exact absurd (hI.2.1 x h1 h2).2 hn
    · exact ho _ rfl
    · cases hf
  refine ⟨?_, ?_, htr⟩
  · by_cases hs0 : s = r.x0
    · rw [hs0]; exact h.2.2.1 u hu
    · obtain ⟨-, -, -, -, hsides⟩ := h.2.2.2.2 (s - 1) (by omega) (by omega)
      obtain ⟨req, hst, -⟩ := hsides u hu
      rw [Int.sub_add_cancel] at hst
      rcases hst with ⟨-, -, h0, -⟩ | ⟨hn, -⟩ | ⟨-, -, -, h0, -⟩
      · exact h0
      · exfalso
        rcases hI.2.2.1 with h' | h'
        · exact h' (hr.mem' rfl (by show r.x0 ≤ s - 1; omega) (by show s - 1 ≤ r.x1; omega))
        · exact h' hn
      · exact h0
  · obtain ⟨y', hl1, hl2⟩ := vert_line hu r.y
    have hI' := iface_swap hI hl1 hl2
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, ⟨hend, -⟩, -, -, -⟩ :=
      tr_inv (htr e hse (Int.le_refl _))
    rw [hl1] at hend
    exact hend hI'.2.2.2

/-- **Paths on the intervals of common edges give a scan.** If the mask `fr` is constant on
every interval of common edges and every checked interval
has a path of the message automaton of the neighboring row labeled by the row of tiles, the row
of tiles has a scan. -/
theorem rowScanA_of_paths {r : Row} (hr : IsRowOf S r) {ρ : Int → WangTile}
    (hok : RowOK T S frame r ρ) (fr : Side → Int → Bool)
    (hconst : ∀ u s e, IsVert u → IsIface S u r.y s e → r.x0 ≤ s → e ≤ r.x1 →
      (∀ x, s ≤ x → x ≤ e → fr u x = false) ∨ (∀ x, s ≤ x → x ≤ e → fr u x = true))
    (hpath : ∀ u s e, IsVert u → IsIface S u r.y s e → r.x0 ≤ s → e ≤ r.x1 →
      (∀ x, s ≤ x → x ≤ e → fr u x = false) →
      ∃ js : Int → Nat, js s = 0 ∧ js (e + 1) = 0 ∧ ∀ x, s ≤ x → x ≤ e →
        AHolds T S frame (.tr u.opposite (neighbor (x, r.y) u) (js x) (js (x + 1))
          ((ρ x).color u))) :
    ∃ q, RowScanA T S frame r fr ρ (canonHc frame r ρ) q := by
  classical
  have hx01 := hr.1
  -- the checked intervals
  let Good : Side → Int → Int → Prop := fun u s e => IsVert u ∧ IsIface S u r.y s e ∧
    r.x0 ≤ s ∧ e ≤ r.x1 ∧ ∀ x, s ≤ x → x ≤ e → fr u x = false
  have hP : ∀ k : Side × Int × Int, ∃ js : Int → Nat, Good k.1 k.2.1 k.2.2 →
      js k.2.1 = 0 ∧ js (k.2.2 + 1) = 0 ∧ ∀ x, k.2.1 ≤ x → x ≤ k.2.2 →
        AHolds T S frame (.tr k.1.opposite (neighbor (x, r.y) k.1) (js x) (js (x + 1))
          ((ρ x).color k.1)) := by
    intro k
    by_cases hg : Good k.1 k.2.1 k.2.2
    · obtain ⟨js, h1, h2, h3⟩ := hpath k.1 k.2.1 k.2.2 hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1
        hg.2.2.2.2
      exact ⟨js, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hg⟩
  obtain ⟨P, hPs⟩ := Classical.axiomOfChoice hP
  have hG : ∀ k : Side × Int, ∃ se : Int × Int, (∃ s e, Good k.1 s e ∧ s ≤ k.2 ∧ k.2 ≤ e) →
      Good k.1 se.1 se.2 ∧ se.1 ≤ k.2 ∧ k.2 ≤ se.2 := by
    intro k
    by_cases hk : ∃ s e, Good k.1 s e ∧ s ≤ k.2 ∧ k.2 ≤ e
    · obtain ⟨s, e, h⟩ := hk
      exact ⟨(s, e), fun _ => h⟩
    · exact ⟨(0, 0), fun h => absurd h hk⟩
  obtain ⟨G, hGs⟩ := Classical.axiomOfChoice hG
  -- the states
  let q : Side → Int → Nat := fun u x =>
    if ∃ s e, Good u s e ∧ s ≤ x ∧ x ≤ e then P (u, (G (u, x)).1, (G (u, x)).2) x else 0
  -- the states on a checked interval are those of its path
  have qgood : ∀ u s e, Good u s e → ∀ x, s ≤ x → x ≤ e → q u x = P (u, s, e) x := by
    intro u s e hg x h1 h2
    have hex : ∃ s e, Good u s e ∧ s ≤ x ∧ x ≤ e := ⟨s, e, hg, h1, h2⟩
    obtain ⟨hg', h1', h2'⟩ := hGs (u, x) hex
    obtain ⟨es, ee⟩ := iface_unique hg.2.1 hg'.2.1 h1 h2 h1' h2'
    show (if ∃ s e, Good u s e ∧ s ≤ x ∧ x ≤ e then P (u, (G (u, x)).1, (G (u, x)).2) x
      else 0) = _
    rw [ite_eq_left hex]
    have hGe : G (u, x) = (s, e) := by
      apply Prod.ext
      · exact es.symm
      · exact ee.symm
    rw [hGe]
  -- outside the checked intervals the state is `0`
  have qout : ∀ u x, ¬ (∃ s e, Good u s e ∧ s ≤ x ∧ x ≤ e) → q u x = 0 := by
    intro u x hx
    show (if ∃ s e, Good u s e ∧ s ≤ x ∧ x ≤ e then _ else 0) = 0
    rw [ite_eq_right hx]
  -- a column without a neighbor, or of a free interval, lies in no checked interval
  have notgood : ∀ u x, (¬ S (neighbor (x, r.y) u) ∨ fr u x = true) →
      ¬ (∃ s e, Good u s e ∧ s ≤ x ∧ x ≤ e) := by
    rintro u x hx ⟨s, e, hg, h1, h2⟩
    rcases hx with hx | hx
    · exact hx (hg.2.1.2.1 x h1 h2).2
    · rw [hg.2.2.2.2 x h1 h2] at hx
      cases hx
  -- the column after an interval lies in no interval
  have after : ∀ u s e, IsIface S u r.y s e → ¬ (∃ s' e', Good u s' e' ∧ s' ≤ e + 1 ∧
      e + 1 ≤ e') := by
    rintro u s e hI ⟨s', e', hg, h1, h2⟩
    have := hg.2.1.2.1 (e + 1) h1 h2
    rcases hI.2.2.2 with h | h
    · exact h this.1
    · exact h this.2
  refine ⟨q, ?_, ?_, fun u hu => ?_, fun u hu => ?_, fun x h1 h2 => ?_⟩
  · unfold canonHc
    rw [ite_eq_left rfl]
  · unfold canonHc
    rw [ite_eq_right (by omega), Int.add_sub_cancel]
    exact (hok r.x1 hx01 (Int.le_refl _)).2.2.2.1 rfl
  · by_cases hex : ∃ s e, Good u s e ∧ s ≤ r.x0 ∧ r.x0 ≤ e
    · obtain ⟨s, e, hg, hs1, hs2⟩ := hex
      have hs : s = r.x0 := by have := hg.2.2.1; omega
      rw [qgood u s e hg r.x0 hs1 hs2, ← hs]
      exact (hPs (u, s, e) hg).1
    · exact qout u _ hex
  · apply qout
    rintro ⟨s, e, hg, h1, h2⟩
    have := hg.2.2.2.1
    omega
  · obtain ⟨ht, heast, hwest, -, hvert⟩ := hok x h1 h2
    refine ⟨hr.mem' rfl h1 h2, ht, ?_, ?_, fun u hu => ?_⟩
    · unfold canonHc
      by_cases hx : x = r.x0
      · rw [ite_eq_left hx, ← hx]
        exact hwest hx
      · rw [ite_eq_right hx]
        have := (hok (x - 1) (by omega) (by omega)).2.1 (by omega)
        rw [Int.sub_add_cancel] at this
        exact this.symm
    · unfold canonHc
      rw [ite_eq_right (by omega), Int.add_sub_cancel]
    · by_cases hn : S (neighbor (x, r.y) u)
      · obtain ⟨s, e, hI, hs0, hsx, hxe, he1⟩ := exists_iface hr h1 h2 hn
        rcases hconst u s e hu hI hs0 he1 with hck | hfr
        · -- a checked interval
          have hg : Good u s e := ⟨hu, hI, hs0, he1, hck⟩
          have hpx : ∀ x, s ≤ x → x ≤ e → AHolds T S frame (.tr u.opposite (neighbor (x, r.y) u)
              (P (u, s, e) x) (P (u, s, e) (x + 1)) ((ρ x).color u)) := (hPs (u, s, e) hg).2.2
          refine ⟨_, Or.inr (Or.inl ⟨hn, hck x hsx hxe, rfl⟩), fun d hd => ?_⟩
          cases hd
          rw [qgood u s e hg x hsx hxe]
          by_cases hxe' : x < e
          · rw [qgood u s e hg (x + 1) (by omega) (by omega)]
            exact hpx x hsx hxe
          · have hx' : x = e := by omega
            rw [qout u (x + 1) (by rw [hx']; exact after u s e hI), hx']
            have hz : P (u, s, e) (e + 1) = 0 := (hPs (u, s, e) hg).2.1
            rw [← hz]
            exact hpx e hI.1 (Int.le_refl _)
        · -- a free interval
          refine ⟨none, Or.inr (Or.inr ⟨hn, hfr x hsx hxe, qout u x (notgood u x
            (Or.inr (hfr x hsx hxe))), ?_, rfl⟩), fun d hd => by cases hd⟩
          apply qout
          by_cases hxe' : x < e
          · exact notgood u (x + 1) (Or.inr (hfr (x + 1) (by omega) (by omega)))
          · have hx' : x = e := by omega
            rw [hx']
            exact after u s e hI
      · refine ⟨none, Or.inl ⟨hn, qout u x (notgood u x (Or.inl hn)), ?_, hvert u hu hn, rfl⟩,
          fun d hd => by cases hd⟩
        by_cases hex : ∃ s e, Good u s e ∧ s ≤ x + 1 ∧ x + 1 ≤ e
        · -- the column `x + 1` starts a checked interval, since `x` has no neighbor
          obtain ⟨s, e, hg, hs1, hs2⟩ := hex
          have hsx : s = x + 1 := by
            apply Classical.byContradiction
            intro hne
            exact hn (hg.2.1.2.1 x (by omega) (by omega)).2
          rw [qgood u s e hg (x + 1) hs1 hs2, ← hsx]
          exact (hPs (u, s, e) hg).1
        · exact qout u _ hex

/-! ## The four conditions of the messages -/

/-- An accepted path depends only on the tiles of the row. -/
theorem msgA_congr {c r : Row} {ρ ρ' : Int → WangTile}
    (h : ∀ x, r.x0 ≤ x → x ≤ r.x1 → ρ x = ρ' x) (hm : MsgOKA T S frame c r ρ) :
    MsgOKA T S frame c r ρ' := by
  intro s e hI hs he h1 h2
  obtain ⟨js, j0, j1, jtr⟩ := hm s e hI hs he h1 h2
  refine ⟨js, j0, j1, fun x a b => ?_⟩
  rw [← h x (by omega) (by omega)]
  exact jtr x a b

/-- The paths of a row toward an overlapping row, in the form of the steps of a scan. -/
theorem path_of_msgA {r c : Row} {ρ : Int → WangTile} (hov : Overlap r c)
    (hm : MsgOKA T S frame c r ρ) {s e : Int} (hI : IsIface S (facing r c) r.y s e)
    (hs : r.x0 ≤ s) (he : e ≤ r.x1) (h1 : c.x0 ≤ e) (h2 : s ≤ c.x1) :
    ∃ js : Int → Nat, js s = 0 ∧ js (e + 1) = 0 ∧ ∀ x, s ≤ x → x ≤ e →
      AHolds T S frame (.tr (facing r c).opposite (neighbor (x, r.y) (facing r c)) (js x)
        (js (x + 1)) ((ρ x).color (facing r c))) := by
  obtain ⟨-, hfc, hnb⟩ := facing_props hov
  obtain ⟨js, j0, j1, jtr⟩ := hm s e hI hs he h1 h2
  refine ⟨js, j0, j1, fun x a b => ?_⟩
  rw [hnb, ← hfc]
  exact jtr x a b

/-- **Inversion at a root**: an accepted row has a row of tiles whose words are accepted. -/
theorem msgA_inv_root {r : Row} (hr : IsRowOf S r) (hacc : AcceptA T S frame r) :
    ∃ σ, RowOK T S frame r σ ∧ ∀ c', IsRowOf S c' → Overlap r c' → MsgOKA T S frame c' r σ := by
  obtain ⟨σ, hcol, q, h⟩ := rowScanA_of_accept hr hacc
  refine ⟨σ, rowOK_of_rowScanA h, fun c' _ hov s e hI hs he _ _ => ?_⟩
  obtain ⟨hu, hfc, hnb⟩ := facing_props hov
  obtain ⟨h0, h1, htr⟩ := path_of_scan h hr hu hI hs he (fun _ _ _ => rfl)
  refine ⟨q (facing r c'), h0, h1, fun x a b => ?_⟩
  have := htr x a b
  rw [hnb, ← hfc] at this
  exact this

/-- **Construction at a root**: in a tiling, a row whose words are accepted is accepted. -/
theorem msgA_con_root (hfin : ∃ cells : List Cell, ∀ c, S c → c ∈ cells) {τ : Cell → WangTile}
    (ht : IsWangTiling T S frame τ) {r : Row} (hr : IsRowOf S r)
    (hms : ∀ c', IsRowOf S c' → Overlap r c' → MsgOKA T S frame c' r (fun x => τ (x, r.y))) :
    AcceptA T S frame r := by
  obtain ⟨q, h⟩ := rowScanA_of_paths hr (rowOK_of_tiling ht hr) (fun _ _ => false)
    (fun _ _ _ _ _ _ _ => Or.inl fun _ _ _ => rfl) (fun u s e hu hI hs he _ => by
      obtain ⟨c', hc', hov, hfc', a1, a2⟩ := neighbor_row hfin hu hs (by have := hI.1; omega)
        (hI.2.1 s (Int.le_refl _) hI.1).2
      have := path_of_msgA hov (hms c' hc' hov) (by rw [hfc']; exact hI) hs he
        (by have := hI.1; omega) a2
      rw [hfc'] at this
      exact this)
  exact acceptA_of_scan h hr

/-- **Inversion**: a path of the message automaton of a row comes from a row of tiles on it
whose words toward the other overlapping rows are accepted. -/
theorem msgA_inv (hbin : ∀ t ∈ T, IsBinary t)
    (hP0 : ∀ t ∈ T, t.west = 0 → t.north = 0 ∧ t.east = 0 ∧ t.south = 0)
    {c p : Row} {ρ : Int → WangTile} (hc : IsRowOf S c) (hp : IsRowOf S p) (hov : Overlap c p)
    (hm : MsgOKA T S frame c p ρ) :
    ∃ σ, RowOK T S frame c σ ∧ Agree c p σ ρ ∧
      ∀ c', IsRowOf S c' → Overlap c c' → c' ≠ p → MsgOKA T S frame c' c σ := by
  obtain ⟨hwv, -, hnbc⟩ := facing_props hov
  have I0 := iface_of_overlap hp hc hov.symm
  have I1 := iface_of_overlap hc hp hov
  have em : max c.x0 p.x0 = max p.x0 c.x0 := by omega
  have en : min c.x1 p.x1 = min p.x1 c.x1 := by omega
  rw [em, en] at I1
  have hc0 := hc.1
  have hp0 := hp.1
  have ho1 := hov.2.1
  have ho2 := hov.2.2
  obtain ⟨js, -, j1, jtr⟩ := hm (max p.x0 c.x0) (min p.x1 c.x1) I0 (by omega) (by omega)
    (by omega) (by omega)
  obtain ⟨σ, hcol, q, hRS, hlab⟩ := rowScanA_of_path hbin hP0 hc hwv I1 (by omega) (by omega)
    j1 jtr
  refine ⟨σ, rowOK_of_rowScanA hRS, fun x a1 a2 a3 a4 => hlab x (by omega) (by omega),
    fun c' hc' hov' hne s' e' hI' hs' he' h1' h2' => ?_⟩
  have hfr : ∀ x, s' ≤ x → x ≤ e' →
      freeOn (facing c p) (max p.x0 c.x0) (min p.x1 c.x1) (facing c c') x = false := by
    intro x hx1 hx2
    unfold freeOn
    apply decide_eq_false
    rintro ⟨hside, hxs, hxe⟩
    apply hne
    have hline' := (facing_props hov').2.2
    have hwithin := iface_within hI' hc' hline' h1' h2'
    have hy : c'.y = p.y := by
      have e1 := hline' x
      rw [hside, hnbc] at e1
      exact (Prod.mk.inj e1).2.symm
    exact hc'.eq_of_mem hp (c := (x, p.y)) ⟨hy.symm, by show c'.x0 ≤ x; omega,
      by show x ≤ c'.x1; omega⟩ ⟨rfl, by show p.x0 ≤ x; omega, by show x ≤ p.x1; omega⟩
  obtain ⟨h0', h1'', htr'⟩ := path_of_scan hRS hc (facing_props hov').1 hI' hs' he' hfr
  obtain ⟨-, hfc', hnb'⟩ := facing_props hov'
  refine ⟨q (facing c c'), h0', h1'', fun x a b => ?_⟩
  have := htr' x a b
  rw [hnb', ← hfc'] at this
  exact this

/-- **Construction**: in a tiling, a row whose words toward all other overlapping rows are
accepted sends a path labeled by its word to the remaining overlapping row. -/
theorem msgA_con (hfin : ∃ cells : List Cell, ∀ c, S c → c ∈ cells) {τ : Cell → WangTile}
    (ht : IsWangTiling T S frame τ) {c p : Row} (hc : IsRowOf S c) (hp : IsRowOf S p)
    (hov : Overlap c p)
    (hms : ∀ c', IsRowOf S c' → Overlap c c' → c' ≠ p →
      MsgOKA T S frame c' c (fun x => τ (x, c.y))) :
    MsgOKA T S frame c p (fun x => τ (x, p.y)) := by
  intro s e hI hs he h1 h2
  obtain ⟨hwv, -, hnbc⟩ := facing_props hov
  obtain ⟨-, -, hnbp⟩ := facing_props hov.symm
  have hwithin := iface_within hI hc hnbp h1 h2
  have I1 : IsIface S (facing c p) c.y s e := iface_swap hI hnbp hnbc
  have hse := hI.1
  -- the interval `[s, e]` is the common edges of `c` and `p`
  have Iov := iface_of_overlap hc hp hov
  have hsame := iface_unique I1 Iov (x := s) (Int.le_refl _) hse (by omega) (by omega)
  obtain ⟨q, hRS⟩ := rowScanA_of_paths hc (rowOK_of_tiling ht hc) (freeOn (facing c p) s e)
    (fun u s' e' hu hI' hs' he' => by
      by_cases hmeet : u = facing c p ∧ s' ≤ e ∧ s ≤ e'
      · obtain ⟨rfl, m1, m2⟩ := hmeet
        have := hI'.1
        have heq := iface_unique I1 hI' (x := max s s') (by omega) (by omega) (by omega)
          (by omega)
        exact Or.inr fun x a b => freeOn_in (by omega) (by omega)
      · refine Or.inl fun x a b => ?_
        unfold freeOn
        apply decide_eq_false
        rintro ⟨hu', hxs, hxe⟩
        exact hmeet ⟨hu', by omega, by omega⟩)
    (fun u s' e' hu hI' hs' he' hck => by
      obtain ⟨c', hc', hov', hfc', a1, a2⟩ := neighbor_row hfin hu hs' (by have := hI'.1; omega)
        (hI'.2.1 s' (Int.le_refl _) hI'.1).2
      have hcp : c' ≠ p := by
        intro heq
        subst heq
        have := hI'.1
        have hs'in : s ≤ s' ∧ s' ≤ e := by omega
        have := hck s' (Int.le_refl _) hI'.1
        rw [← hfc', freeOn_in hs'in.1 hs'in.2] at this
        cases this
      have := path_of_msgA hov' (hms c' hc' hov' hcp) (by rw [hfc']; exact hI') hs' he'
        (by have := hI'.1; omega) a2
      rw [hfc'] at this
      exact this)
  refine ⟨pathOf s e (canonHc frame c (fun x => τ (x, c.y))) (q (facing c p).opposite), ?_, ?_,
    fun x a b => ?_⟩
  · unfold pathOf
    rw [ite_eq_left (Or.inl (Int.le_refl _))]
  · unfold pathOf
    rw [ite_eq_left (Or.inr (by omega))]
  · have := tr_of_scan hRS hc hwv I1 hwithin.1 hwithin.2 a b
    rw [agree_of_tiling ht hc hp hov x (by omega) (by omega) (by omega) (by omega)] at this
    exact this

/-- **Correctness of the algorithm of message automata.** If the tiles of `T` are binary and
every tile with the west color `0` has only zeros on its north, east and south sides, a region
has a tiling exactly if every row is accepted. -/
theorem exists_tiling_iff_acceptA (hR : IsRegion S) (hbin : ∀ t ∈ T, IsBinary t)
    (hP0 : ∀ t ∈ T, t.west = 0 → t.north = 0 ∧ t.east = 0 ∧ t.south = 0) :
    (∃ τ, IsWangTiling T S frame τ) ↔ ∀ r, IsRowOf S r → AcceptA T S frame r :=
  exists_tiling_iff_forall_accept hR (MsgOK := MsgOKA T S frame)
    (fun _ _ _ _ h hm => msgA_congr h hm)
    (fun _ _ _ hc hp hov hm => msgA_inv hbin hP0 hc hp hov hm)
    (fun _ hr h => msgA_inv_root hr h)
    (fun _ ht _ _ hc hp hov hms => msgA_con hR.2.1 ht hc hp hov hms)
    (fun _ ht _ hr hms => msgA_con_root hR.2.1 ht hr hms)

end Correct

end Tiling.Wang4
