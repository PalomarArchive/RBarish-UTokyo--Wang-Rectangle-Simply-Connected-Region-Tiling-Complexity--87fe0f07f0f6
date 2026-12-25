module

public import Tiling.Rect3.FollowStepB
import Lean.Elab.Tactic.Omega

/-!
# The invariant of the next row

While an upper branch is filled, its stacks stand at their homes in row `t` as well: a new stack
of a slot fills the slot, which is a block (`ub_sep`), and a storage stack whose rectangle ends
begins its next rectangle between the rectangles of the markers `2` and `3`, which cross the line
at their homes (`LineCtx.exact`). With the labels, lines, locations and storage stacks of the
previous files this gives the invariant of row `t` (`LineCtx.inv`).
-/

@[expose] public section

namespace Tiling.Rect3

open Tiling

namespace LineCtx

variable {P : Plan} {L : List PRect} {t : Int}

/-- A rectangle that begins on `t` covers no separator of `t`. -/
theorem new_not_sep (C : LineCtx P L t) {r : PRect} (hr : r ∈ L) (hc : r.Covers t)
    (hn : ¬ r.Covers (t - 1)) {X : Int} (hX : Sep P L t X) (h1 : r.x ≤ X)
    (h2 : X < r.x + r.w) : False := by
  rcases hX with ⟨c, hcL, c1, c2, c3, c4⟩ | ⟨_, n2⟩
  · have := C.tiles.eq_of_cover hcL hr ⟨c3, c4⟩ c2 ⟨h1, h2⟩ hc
    subst this
    exact hn c1
  · exact n2 (C.tiles.cell_mem hr h1 h2 hc)

/-- A rectangle that begins on `t` between two separators that bound an interval of its width
fills the interval. -/
theorem fill_block (C : LineCtx P L t) {r : PRect} (hr : r ∈ L) (hc : r.Covers t)
    (hn : ¬ r.Covers (t - 1)) {z w : Int} (hs1 : Sep P L t (z - 1)) (hs2 : Sep P L t (z + w))
    (hw : (r.w : Int) = w) (h1 : z - 1 ≤ r.x) (h2 : r.x < z + w) : r.x = z := by
  have hw1 := C.disj.wpos r hr
  have hne : r.x ≠ z - 1 := by
    intro h
    exact C.new_not_sep hr hc hn hs1 (by omega) (by omega)
  apply Classical.byContradiction
  intro hz
  exact C.new_not_sep hr hc hn hs2 (by omega) (by omega)

/-- **The stacks of an upper branch that is filled stand at their homes.** -/
theorem exact (C : LineCtx P L t) : ∀ r ∈ L, r.Covers t → IsUpper P t (labOf P L r) →
    t < fillEnd P (creator P (upBit (labOf P L r))) → r.x = home P (labOf P L r) := by
  intro r hr hc hu hfe
  have hP := C.valid
  have I := C.inv
  by_cases h1 : r.Covers (t - 1)
  · exact I.exact r hr h1 ⟨hu.1, (I.row.rank r hr h1).present, by have := hu.2.2; omega⟩
      (by omega)
  · obtain ⟨c, e, q, hsl, hS, htop, hj⟩ := upper_slot_of hu
    have hcr : creator P (upBit (labOf P L r)) = c := by rw [hS]; exact creator_up_uslot hsl
    rw [hcr] at hfe
    have hhome := home_uslot hsl
    rw [← hS] at hhome
    have hk := (C.rank r hr hc).kind
    have hwid : (r.w : Int) = slotWidth q := by
      have hs := (C.tiles.size r hr).1
      rw [← hk, hS] at hs
      rw [hs]
      unfold slotStk slotWidth
      by_cases h7 : q = 7
      · rw [ite_eq_left h7, ite_eq_left h7]; rfl
      · rw [ite_eq_right h7, ite_eq_right h7]; rfl
    rcases C.new_cases hr hc h1 with hf | ⟨r', hr', hc', he', hl'⟩
    · -- a new stack: its slot is a block
      have ht : upperTop P c e q = t := by rw [← (first_uslot hsl).2, ← hS]; exact hf
      have hb := slot_bounds q hsl.2.2.1
      have hxa := xi_add P (Rb P c) e (nMinus P c)
      obtain ⟨hc0, he, hq, h6⟩ := id hsl
      have hc2 := creAt_le P c
      have hw98 : slotWidth q = 98 ∨ slotWidth q = 122 := hb.2.2.2.2.2.2.2
      have hbound : xi P (Rb P c + e) (nMinus P c) + slotOff q + slotWidth q ≤
          ubX P c + 808 * creAt P c - 98 := by
        unfold ubX
        by_cases h66 : q = 6
        · have := h6 h66; omega
        · have := hb.2.2.1 h66; omega
      have hs1 := ub_sep hP C.tiles I hsl ht
        (x := xi P (Rb P c + e) (nMinus P c) + slotOff q - 1)
        (by unfold ubX; omega) (by omega) (by omega)
      have hs2 := ub_sep hP C.tiles I hsl ht
        (x := xi P (Rb P c + e) (nMinus P c) + slotOff q + slotWidth q)
        (by unfold ubX; omega) (by omega) (by omega)
      have p2 := (C.pos hs2 hr hc).mpr (Or.inr ⟨hf, by rw [hhome]; omega⟩)
      have p1 : ¬ r.x < xi P (Rb P c + e) (nMinus P c) + slotOff q - 1 := by
        rw [C.pos hs1 hr hc]
        rintro (⟨hp, _⟩ | ⟨_, h⟩)
        · have := hp.2.1; omega
        · rw [hhome] at h; omega
      rw [hhome]
      exact C.fill_block hr hc h1 hs1 hs2 hwid (by omega) p2
    · -- a storage stack begins its next rectangle between the markers `2` and `3`
      have hp1 : Present P (labOf P L r) (t - 1) := by
        rw [← hl']; exact (I.row.rank r' hr' hc').present
      have hu1 : IsUpper P (t - 1) (labOf P L r) := ⟨hu.1, hp1, by rw [hcr]; omega⟩
      have hex := I.exact r' hr' hc' (by rw [hl']; exact hu1) (by rw [hl', hcr]; omega)
      rw [hl'] at hex
      have hq7 : q = 7 := by
        apply Classical.byContradiction
        intro h7
        have hSb : labOf P L r = .b (7 * (Rb P c + e) + q) := by
          rw [hS]; unfold slotStk; rw [ite_eq_right h7]
        have := C.ub_b_cross hr' hc' (by rw [hl']; exact hSb) (by rw [← hSb]; exact hu1)
          (by rw [← hSb, hcr]; omega)
        unfold PRect.Covers at this; omega
      subst hq7
      have hSc : labOf P L r = .c (Rb P c + e) := by rw [hS]; rfl
      generalize hj0 : Rb P c + e = j at hSc hhome
      have hjv : j < nBits P := by have := hp1.1; rw [hSc] at this; exact this
      have hcj : creator P j = c := by
        rw [← hj0]; exact (creator_of_uslot hsl).2.1
      have hpc1 : Present P (.c j) (t - 1) := by rw [← hSc]; exact hp1
      -- the markers `2` and `3` at their homes
      have mk : ∀ q', q' ≤ 5 → ∃ s ∈ L, s.Covers (t - 1) ∧ s.Covers t ∧ s.w = 98 ∧
          s.x = xi P j (nMinus P c) + slotOff q' := by
        intro q' hq'
        have hpm := marker_present_of_storage C.valid hq' hpc1
        obtain ⟨s, hs, hcs, hls, -⟩ := C.old_rect hpm
        have hup : upBit (.b (7 * j + q')) = j := by
          simp only [upBit]
          rw [show (7 * j + q') / 7 = j by omega, ite_eq_right (by omega), Nat.add_zero]
        have hmu : IsUpper P (t - 1) (.b (7 * j + q')) :=
          ⟨by simp [Stk.kind], hpm, by rw [hup, hcj]; omega⟩
        have hx := C.ub_b_cross hs hcs hls hmu (by rw [hup, hcj]; omega)
        have hex' := I.exact s hs hcs (by rw [hls]; exact hmu) (by rw [hls, hup, hcj]; omega)
        rw [hls] at hex'
        have hks : kindOf s = .b := by
          rw [← (I.row.rank s hs hcs).kind, hls]; rfl
        refine ⟨s, hs, hcs, hx, (C.tiles.kind_b hs hks).1, ?_⟩
        rw [hex']
        simp only [home, hup, hcj]
        rw [show (7 * j + q') / 7 = j by omega, show (7 * j + q') % 7 = q' by omega]
      obtain ⟨s2, hs2, hc2, hx2, hw2, hp2⟩ := mk 2 (by omega)
      obtain ⟨s3, hs3, hc3, hx3, hw3, hp3⟩ := mk 3 (by omega)
      have o2 : slotOff 2 = 196 := rfl
      have o3 : slotOff 3 = 416 := rfl
      rw [o2] at hp2
      rw [o3] at hp3
      rw [hSc] at hhome
      have hh : home P (.c j) = xi P j (nMinus P c) + 294 := by
        rw [hhome]; rfl
      rw [hSc] at hex ⊢
      rw [hh] at hex ⊢
      have sep1 : Sep P L t (xi P j (nMinus P c) + 294 - 1) :=
        Or.inl ⟨s2, hs2, hc2, hx2, by omega, by omega⟩
      have sep2 : Sep P L t (xi P j (nMinus P c) + 294 + 122) :=
        Or.inl ⟨s3, hs3, hc3, hx3, by omega, by omega⟩
      have hpa : posAt P L (t - 1) (.c j) = r'.x := by
        rw [← hSc, ← hl']; exact posAt_eq C.disj I.row hr' hc'
      have p2 := (C.pos sep2 hr hc).mpr (Or.inl ⟨hp1, by rw [hSc, hpa]; omega⟩)
      have p1 : ¬ r.x < xi P j (nMinus P c) + 294 - 1 := by
        rw [C.pos sep1 hr hc, hSc]
        rintro (⟨_, h⟩ | ⟨h, _⟩)
        · rw [hpa] at h; omega
        · have := hpc1.2.1; omega
      have hw122 : (r.w : Int) = 122 := by rw [hwid]; rfl
      exact C.fill_block hr hc h1 sep1 sep2 hw122 (by omega) p2

/-- **The invariant of the next row.** -/
theorem next (C : LineCtx P L t) (hS : SplitOK P L t) : Inv P L t where
  row := C.rowOK
  line := C.line
  loc := C.loc hS
  betw := C.betw
  exact := C.exact

end LineCtx

end Tiling.Rect3
