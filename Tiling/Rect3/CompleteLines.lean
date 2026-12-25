module

public import Tiling.Rect3.CompleteMain
import Lean.Elab.Tactic.Omega

/-!
# The lines of the stacks

A stack of the tiling consists of rectangles of one size, one below the other, from its first
line to its last line. Its column may change only on its own lines: the lines that are
congruent to its first line modulo its height.

For the stacks of the stored bits this holds by arithmetic alone. A signal passes the marker
`q` of bit `j` on the line of the marker on some level, which is a line of the marker; it passes
the storage stack on a common line of the storage stack and the signal; and the storage stack
changes its gap on the line of a marker that it passes, which is a line of that marker and, by
the choice of the levels of the changes, a line of the storage stack as well (`off_change`).
The last line of a stack is one of its lines (`firstB_lt_lastB`). For a signal, all its passing
lines and its exit line are congruent to its entry line modulo `3`.
-/

@[expose] public section

namespace Tiling.Rect3.Complete

open Tiling Tiling.Rect3.Shape

/-! ## Creators and removers of consecutive bits -/

theorem crt_succ (P : Plan) {j : Nat} (hj : j + 1 < nbits P) :
    crt P j ≤ crt P (j + 1) ∧ (crt P (j + 1) ≠ crt P j → Rb P (crt P (j + 1)) = j + 1) := by
  obtain ⟨a1, a2, a3⟩ := crt_spec P (show j < nbits P by omega)
  obtain ⟨b1, b2, b3⟩ := crt_spec P hj
  have hle : crt P j ≤ crt P (j + 1) := by
    rcases Nat.lt_or_ge (crt P (j + 1)) (crt P j) with h | h
    · have := Rb_mono P (show crt P (j + 1) + 1 ≤ crt P j by omega); omega
    · exact h
  refine ⟨hle, fun hne => ?_⟩
  have := Rb_mono P (show crt P j + 1 ≤ crt P (j + 1) by omega)
  omega

theorem rmv_succ (P : Plan) (hP : Valid P) {j : Nat} (hj : j + 1 < nbits P) :
    rmv P j ≤ rmv P (j + 1) ∧ (rmv P (j + 1) ≠ rmv P j → Lb P (rmv P j + 1) = j + 1) := by
  obtain ⟨a1, a2, a3⟩ := rmv_spec P hP (show j < nbits P by omega)
  obtain ⟨b1, b2, b3⟩ := rmv_spec P hP hj
  have hle : rmv P j ≤ rmv P (j + 1) := by
    rcases Nat.lt_or_ge (rmv P (j + 1)) (rmv P j) with h | h
    · have := Lb_mono P (show rmv P (j + 1) + 1 ≤ rmv P j by omega); omega
    · exact h
  refine ⟨hle, fun hne => ?_⟩
  have := Lb_mono P (show rmv P j + 1 ≤ rmv P (j + 1) by omega)
  omega

/-- The next bit is created no later than the step that removes a bit: the string is never
empty between two steps. -/
theorem crt_succ_le_rmv {P : Plan} (hP : Valid P) {j : Nat} (hj : j + 1 < nbits P) :
    crt P (j + 1) ≤ rmv P j := by
  obtain ⟨b1, b2, b3⟩ := crt_spec P hj
  obtain ⟨r1, r2, r3⟩ := rmv_spec P hP (show j < nbits P by omega)
  apply Nat.le_of_not_lt
  intro hlt
  have h1 := Lb_mono P (show rmv P j + 1 ≤ crt P (j + 1) by omega)
  have h2 := hP.pos (crt P (j + 1) - 1) (by omega)
  rw [show crt P (j + 1) - 1 + 1 = crt P (j + 1) by omega] at h2
  omega

theorem bC_add_le_bR {P : Plan} (hP : Valid P) {j : Nat} (hj : j < nbits P) :
    bC P j + 185 ≤ bR P j := by
  have := base_lt P (crt_lt_rmv hP hj)
  unfold bC bR
  omega

/-- The base levels of the creating and of the removing step of a bit differ by an odd
multiple of `37`. -/
theorem bR_sub_bC {P : Plan} (hP : Valid P) {j : Nat} (hj : j < nbits P) :
    (bR P j - bC P j) % 74 = 37 := by
  have h1 := bC_rel hj
  have h2 := cls_rmv hP hj
  have h3 := tagAt_le P (rmv P j)
  have h4 : bR P j = 37 * ((6 * rmv P j + tagAt P (rmv P j) : Nat) : Int) := by
    unfold bR base; push_cast; rfl
  rw [h1, h4]
  push_cast
  omega

/-! ## First and last lines of the stacks of stored bits -/

theorem firstB_eq (P : Plan) {j q : Nat} (hj : j < nbits P) (hq : q ≠ 6) :
    firstB P j q = (bC P j + 8) * 2938 + 1356 * j + slotTop q := by
  have := (crt_spec P hj).2.1
  unfold firstB upperTop bC
  rw [ite_eq_right hq]
  push_cast
  omega

theorem lastB_eq (P : Plan) (hP : Valid P) {j q : Nat} (hj : j < nbits P) (hq : q ≠ 6) :
    lastB P j q = (bR P j + 84) * 2938 + 1356 * j + slotBot q := by
  have := (rmv_spec P hP hj).2.1
  unfold lastB lowerBot bR
  rw [ite_eq_right hq]
  push_cast
  omega

theorem firstB_six (P : Plan) {j : Nat} (hj : j + 1 < nbits P) :
    ∃ v : Int, firstB P j 6 = lam j 6 v ∧ bC P j + 8 ≤ v ∧ v ≤ base P (crt P (j + 1)) + 45 ∧
      (crt P (j + 1) = crt P j → v = bC P j + 8) := by
  obtain ⟨a1, a2, a3⟩ := crt_spec P (show j < nbits P by omega)
  obtain ⟨h1, h2⟩ := crt_succ P hj
  have hb := base_mono P h1
  by_cases he : crt P (j + 1) = crt P j
  · refine ⟨bC P j + 8, ?_, Int.le_refl _, ?_, fun _ => rfl⟩
    · unfold firstB upperTop lam bC
      rw [ite_eq_left rfl, ite_eq_left he, show slotTop 6 = 1350 from rfl,
        show dq 6 = 1350 from rfl]
      push_cast
      omega
    · unfold bC; rw [he]; omega
  · refine ⟨base P (crt P (j + 1)) + 45, ?_, ?_, Int.le_refl _, fun h => absurd h he⟩
    · have := h2 he
      unfold firstB joinLine lam
      rw [ite_eq_left rfl, ite_eq_right he, this]
      simp only [dq]
      push_cast
      omega
    · unfold bC; omega

theorem lastB_six (P : Plan) (hP : Valid P) {j : Nat} (hj : j + 1 < nbits P) :
    ∃ v : Int, lastB P j 6 = lam j 6 v ∧ bR P j + 74 ≤ v ∧ v ≤ bR P j + 84 := by
  obtain ⟨a1, a2, a3⟩ := rmv_spec P hP (show j < nbits P by omega)
  obtain ⟨h1, h2⟩ := rmv_succ P hP hj
  by_cases he : rmv P (j + 1) = rmv P j
  · refine ⟨bR P j + 84, ?_, by omega, Int.le_refl _⟩
    unfold lastB lowerBot lam bR
    rw [ite_eq_left rfl, ite_eq_left he, show slotBot 6 = 1350 from rfl,
      show dq 6 = 1350 from rfl]
    push_cast
    omega
  · refine ⟨bR P j + 74, ?_, Int.le_refl _, by omega⟩
    have := h2 he
    unfold lastB splitLine lam bR
    rw [ite_eq_left rfl, ite_eq_right he, this]
    simp only [dq]
    push_cast
    omega

/-- **First and last lines.** Every stack of a stored bit begins before it ends, and its last
line is one of its lines. -/
theorem firstB_lt_lastB {P : Plan} (hP : Valid P) {j q : Nat} (hst : isStack P j q) :
    firstB P j q < lastB P j q ∧ (lastB P j q - firstB P j q) % hgt q = 0 := by
  obtain ⟨hj, hq, h6⟩ := hst
  have hord := bC_add_le_bR hP hj
  by_cases hq6 : q = 6
  · subst hq6
    have hj1 := h6 rfl
    obtain ⟨v, hv, v1, v2, _⟩ := firstB_six P hj1
    obtain ⟨w, hw, w1, w2⟩ := lastB_six P hP hj1
    have hc := crt_succ_le_rmv hP hj1
    have hb := base_mono P hc
    rw [hv, hw, show hgt 6 = 2938 from rfl]
    unfold lam
    unfold bR at w1 w2 hord
    unfold bC at v1 hord
    constructor <;> omega
  · rw [firstB_eq P hj hq6, lastB_eq P hP hj hq6]
    have hodd := bR_sub_bC hP hj
    by_cases hq7 : q = 7
    · subst hq7
      rw [show slotTop 7 = 1363 from rfl, show slotBot 7 = -1479 from rfl,
        show hgt 7 = 148 from rfl]
      constructor <;> omega
    · have hT : slotTop q = dq q := by unfold slotTop; rw [ite_eq_right hq7]
      have hB : slotBot q = dq q := by unfold slotBot; rw [ite_eq_right hq7]
      have hH : hgt q = 2938 := by unfold hgt; rw [ite_eq_right hq7]
      rw [hT, hB, hH]
      constructor <;> omega

/-! ## Passing lines are lines of the stacks -/

/-- A signal passes a stack of a stored bit on a line of the stack. -/
theorem PL_cong (P : Plan) (val : Nat → Bool) (s : Signal) {j q : Nat} (hj : j < nbits P)
    (h6 : q = 6 → j + 1 < nbits P) : (PL P val s j q - firstB P j q) % hgt q = 0 := by
  by_cases hq6 : q = 6
  · subst hq6
    obtain ⟨v, hv, _⟩ := firstB_six P (h6 rfl)
    rw [hv, PL_marker P val s j 6 (by decide), show hgt 6 = 2938 from rfl]
    unfold lam
    omega
  · rw [firstB_eq P hj hq6]
    by_cases hq7 : q = 7
    · subst hq7
      rw [PL_storage]
      have hf := (fAfter_bounds (lam j (gapPass P val s j) (s.level + 3 * units0 P val s j))
        (firstC P j + 148 * ((s.level - firstC P j) % 3))).2.2
      have hF := firstC_eq P hj
      rw [show slotTop 7 = 1363 from rfl, show hgt 7 = 148 from rfl]
      omega
    · rw [PL_marker P val s j q hq7]
      have hT : slotTop q = dq q := by unfold slotTop; rw [ite_eq_right hq7]
      have hH : hgt q = 2938 := by unfold hgt; rw [ite_eq_right hq7]
      rw [hT, hH]
      unfold lam
      omega

/-- The passing lines of a signal are congruent to its entry line modulo `3`. -/
theorem PL_entry_cong (P : Plan) (val : Nat → Bool) (s : Signal) (j q : Nat) :
    (PL P val s j q - s.entry) % 3 = 0 := by
  unfold Signal.entry
  by_cases hq7 : q = 7
  · subst hq7
    rw [PL_storage]
    have hf := (fAfter_bounds (lam j (gapPass P val s j) (s.level + 3 * units0 P val s j))
      (firstC P j + 148 * ((s.level - firstC P j) % 3))).2.2
    omega
  · rw [PL_marker P val s j q hq7]
    have := dq_mod_three q
    unfold lam
    omega

theorem exit_entry_cong (s : Signal) : (s.exit - s.entry) % 3 = 0 := by
  unfold Signal.exit Signal.entry
  omega

/-! ## Changes of the gap of the storage stack -/

theorem chg_order {P : Plan} (hP : Valid P) (val : Nat → Bool) {j : Nat} (hj : j < nbits P) :
    chg1 P val j < chg2 P val j ∧ chg2 P val j < chg3 P val j ∧ chg3 P val j < chg4 P val j := by
  have hord := bC_add_le_bR hP hj
  unfold chg1 chg2 chg3 chg4 lam
  cases isRight P val j <;> simp only [dq, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem gap_change {P : Plan} (val : Nat → Bool) {j : Nat} {y : Int}
    (h : gapAt P val j y ≠ gapAt P val j (y - 1)) :
    y = chg1 P val j ∨ y = chg2 P val j ∨ y = chg3 P val j ∨ y = chg4 P val j := by
  apply Classical.byContradiction
  intro hn
  exact h (gapAt_congr P val j (by omega) (by omega) (by omega) (by omega))

theorem gapAt_chgs {P : Plan} (hP : Valid P) (val : Nat → Bool) {j : Nat} (hj : j < nbits P) :
    (gapAt P val j (chg1 P val j) = gIn P val j ∧ gapAt P val j (chg1 P val j - 1) = 2) ∧
    (gapAt P val j (chg2 P val j) = gOut P val j ∧
      gapAt P val j (chg2 P val j - 1) = gIn P val j) ∧
    (gapAt P val j (chg3 P val j) = gIn P val j ∧
      gapAt P val j (chg3 P val j - 1) = gOut P val j) ∧
    (gapAt P val j (chg4 P val j) = 2 ∧ gapAt P val j (chg4 P val j - 1) = gIn P val j) := by
  obtain ⟨o1, o2, o3⟩ := chg_order hP val hj
  unfold gapAt
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (repeat' split) <;> first | rfl | omega

theorem off_two_one (q : Nat) (hq : q < 8) (h : off q 1 ≠ off q 2) : q = 2 ∨ q = 7 := by
  revert h; revert q; decide

theorem off_one_zero (q : Nat) (hq : q < 8) (h : off q 0 ≠ off q 1) : q = 1 ∨ q = 7 := by
  revert h; revert q; decide

theorem off_two_three (q : Nat) (hq : q < 8) (h : off q 3 ≠ off q 2) : q = 3 ∨ q = 7 := by
  revert h; revert q; decide

theorem off_three_four (q : Nat) (hq : q < 8) (h : off q 4 ≠ off q 3) : q = 4 ∨ q = 7 := by
  revert h; revert q; decide

theorem line_marker {y F : Int} {q : Nat} (hq : q ≠ 7) (h : (y - (F + dq q)) % 2938 = 0) :
    (y - (F + slotTop q)) % hgt q = 0 := by
  have hT : slotTop q = dq q := by unfold slotTop; rw [ite_eq_right hq]
  have hH : hgt q = 2938 := by unfold hgt; rw [ite_eq_right hq]
  rw [hT, hH]; exact h

theorem line_storage {y F : Int} (h : (y - (F + 1363)) % 148 = 0) :
    (y - (F + slotTop 7)) % hgt 7 = 0 := h

/-- **Changes of the gap.** If the column of a stack of a stored bit relative to the bit
changes between the rows `y - 1` and `y`, then `y` is a line of the stack. -/
theorem off_change {P : Plan} (hP : Valid P) (val : Nat → Bool) {j q : Nat} (hj : j < nbits P)
    (hq : q < 8) {y : Int} (h : off q (gapAt P val j y) ≠ off q (gapAt P val j (y - 1))) :
    (y - firstB P j q) % hgt q = 0 := by
  have hq6 : q ≠ 6 := by
    rintro rfl
    exact h (by unfold off; simp)
  rw [firstB_eq P hj hq6]
  have hodd := bR_sub_bC hP hj
  have hg : gapAt P val j y ≠ gapAt P val j (y - 1) := fun e => h (by rw [e])
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := gapAt_chgs hP val hj
  rcases gap_change val hg with rfl | rfl | rfl | rfl
  · rw [a1, a2] at h
    unfold gIn at h; unfold chg1 lam
    cases hr : isRight P val j <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · rcases off_two_one q hq h with rfl | rfl
      · exact line_marker (by decide) (by omega)
      · exact line_storage (by simp only [dq]; omega)
    · rcases off_two_three q hq h with rfl | rfl
      · exact line_marker (by decide) (by omega)
      · exact line_storage (by simp only [dq]; omega)
  · rw [b1, b2] at h
    unfold gIn gOut at h; unfold chg2 lam
    cases hr : isRight P val j <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · rcases off_one_zero q hq h with rfl | rfl
      · exact line_marker (by decide) (by omega)
      · exact line_storage (by simp only [dq]; omega)
    · rcases off_three_four q hq h with rfl | rfl
      · exact line_marker (by decide) (by omega)
      · exact line_storage (by simp only [dq]; omega)
  · rw [c1, c2] at h
    unfold gIn gOut at h; unfold chg3 lam
    cases hr : isRight P val j <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · rcases off_one_zero q hq (Ne.symm h) with rfl | rfl
      · exact line_marker (by decide) (by omega)
      · exact line_storage (by simp only [dq]; omega)
    · rcases off_three_four q hq (Ne.symm h) with rfl | rfl
      · exact line_marker (by decide) (by omega)
      · exact line_storage (by simp only [dq]; omega)
  · rw [d1, d2] at h
    unfold gIn at h; unfold chg4 lam
    cases hr : isRight P val j <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · rcases off_two_one q hq (Ne.symm h) with rfl | rfl
      · exact line_marker (by decide) (by omega)
      · exact line_storage (by simp only [dq]; omega)
    · rcases off_two_three q hq (Ne.symm h) with rfl | rfl
      · exact line_marker (by decide) (by omega)
      · exact line_storage (by simp only [dq]; omega)

end Tiling.Rect3.Complete
