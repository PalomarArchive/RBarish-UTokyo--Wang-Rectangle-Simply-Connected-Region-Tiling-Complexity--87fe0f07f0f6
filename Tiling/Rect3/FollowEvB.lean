module

public import Tiling.Rect3.FollowRun
import Lean.Elab.Tactic.Omega

/-!
# The bottom of the slot of a stack of `B`'s in a lower branch

The slots of a lower branch that lie left of the slot of a stack of `B`'s end above it
(`slot_left_bottom`), the bottoms of the slots of a lower branch are pairwise different
(`lowerBot_inj`), and on the bottom line of the slot of a stack of `B`'s no other stack of `B`'s
of the lower branch has a line (`lower_line_only_b`).
-/

@[expose] public section

namespace Tiling.Rect3

open Tiling

theorem slotBot_values (q : Nat) (hq : q < 8) :
    slotBot q = 0 ∨ slotBot q = 447 ∨ slotBot q = 669 ∨ slotBot q = 675 ∨ slotBot q = 897 ∨
      slotBot q = 1344 ∨ slotBot q = 1350 ∨ slotBot q = -1479 := by
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slotBot, dq]

theorem slotBot_inj {q q' : Nat} (hq : q < 8) (hq' : q' < 8) (h : slotBot q = slotBot q') :
    q = q' := by
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
  have h' : q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 ∨ q' = 4 ∨ q' = 5 ∨ q' = 6 ∨ q' = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [slotBot, dq] at h ⊢

/-- The bottoms of the slots of a lower branch are pairwise different. -/
theorem lowerBot_inj {P : Plan} {i e q e' q' : Nat} (hq : q < 8) (hq' : q' < 8) (_he : e ≤ 2)
    (he' : e' ≤ 2) (h : lowerBot P i e q = lowerBot P i e' q') : e = e' ∧ q = q' := by
  rw [lowerBot_eq, lowerBot_eq] at h
  have v := slotBot_values q hq
  have v' := slotBot_values q' hq'
  have hee : e = e' := by
    push_cast at h
    rcases v with v | v | v | v | v | v | v | v <;> rcases v' with v' | v' | v' | v' | v' | v' |
      v' | v' <;> omega
  subst hee
  refine ⟨rfl, slotBot_inj hq hq' ?_⟩
  push_cast at h
  omega

/-- The slots of a lower branch left of the slot of a stack of `B`'s end above it. -/
theorem slot_left_bottom {e q e' q' : Nat} (hq : q < 7) (hq' : q' < 8)
    (h : 808 * e' + slotOff q' < 808 * e + slotOff q) :
    1356 * (e' : Int) + slotBot q' < 1356 * e + slotBot q := by
  have b1 := slot_bounds q (by omega)
  have b2 := slot_bounds q' hq'
  rcases Nat.lt_or_ge e' e with he | he
  · have : (e' : Int) + 1 ≤ e := by omega
    have := (dq_bounds q).1
    have hb : slotBot q = dq q := by unfold slotBot; rw [ite_eq_right (by omega)]
    omega
  · have he' : e' = e := by omega
    subst he'
    clear b1 b2 he
    have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
    have h' : q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 ∨ q' = 4 ∨ q' = 5 ∨ q' = 6 ∨ q' = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [slotOff, slotBot, dq] at h ⊢ <;> omega

theorem dq_res_list : ∀ Δ ∈ [(-2 : Int), -1, 0, 1, 2], ∀ d ∈ [(0 : Int), 447, 669, 675, 897, 1344, 1350],
    ∀ d' ∈ [(0 : Int), 447, 669, 675, 897, 1344, 1350],
      (1356 * Δ + d - d') % 2938 = 0 → Δ = 0 ∧ d = d' := by
  decide

theorem dq_mem (q : Nat) (hq : q < 7) : dq q ∈ [(0 : Int), 447, 669, 675, 897, 1344, 1350] := by
  rcases dq_values q hq with h | h | h | h | h | h | h <;> rw [h] <;> simp

theorem dq_inj {q q' : Nat} (hq : q < 7) (hq' : q' < 7) (h : dq q = dq q') : q = q' := by
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
  have h' : q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 ∨ q' = 4 ∨ q' = 5 ∨ q' = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dq] at h ⊢

theorem delta_mem (Δ : Int) (h1 : -2 ≤ Δ) (h2 : Δ ≤ 2) : Δ ∈ [(-2 : Int), -1, 0, 1, 2] := by
  have : Δ = -2 ∨ Δ = -1 ∨ Δ = 0 ∨ Δ = 1 ∨ Δ = 2 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> simp

/-- On the bottom line of the slot of a stack of `B`'s in a lower branch, no other stack of
`B`'s of that lower branch has a line. -/
theorem lower_line_only_b {P : Plan} (hP : Valid P) {i e q : Nat} (hs : LSlot P i e q)
    (hq7 : q < 7) {t : Int} (ht : lowerBot P i e q = t) {n : Nat} (hS : IsLower P (t - 1) (.b n))
    (hl : (t - phase P (.b n)) % 2938 = 0) : n = 7 * (Lb P i + e) + q := by
  obtain ⟨hi, he, _, h6⟩ := hs
  have hL1 := Lb_succ P i
  have hr3 := remAt_le P i
  have hb := (dq_bounds q).2
  have hbot : lowerBot P i e q = (base P i + 84) * 2938 + 1356 * (Lb P i + e) + dq q := by
    rw [lowerBot_eq]; unfold slotBot; rw [ite_eq_right (by omega)]
  have hV : splitLine P i ≤ t - 1 := by
    unfold splitLine; rw [← ht, hbot]; have := (dq_bounds q).1; omega
  have hB : t - 1 < (base P i + 84) * 2938 + 1356 * Lb P (i + 1) - 5 := by
    rw [← ht, hbot]
    by_cases hq6 : q = 6
    · have := h6 hq6; omega
    · have : dq q ≤ 1344 := by
        have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dq]
      omega
  obtain ⟨c1, c2, c3, c4⟩ := isLower_b hP hS
  have hrs := remover_spec P hP c1
  have := (dq_bounds (n % 7)).2
  have hii : remover P (n / 7) = i := lower_step_unique c3 (by omega) hV hB
  rw [hii] at hrs
  have hph : phase P (.b n) = 1356 * ((n / 7 : Nat) : Int) + dq (n % 7) := rfl
  rw [hph, ← ht, hbot] at hl
  have hmod : (1356 * (((Lb P i + e : Nat) : Int) - ((n / 7 : Nat) : Int)) + dq q - dq (n % 7)) %
      2938 = 0 := by
    have e1 : (base P i + 84) * 2938 + 1356 * ((Lb P i : Int) + e) + dq q -
        (1356 * ((n / 7 : Nat) : Int) + dq (n % 7)) =
        (1356 * (((Lb P i + e : Nat) : Int) - ((n / 7 : Nat) : Int)) + dq q - dq (n % 7)) +
          2938 * (base P i + 84) := by push_cast; omega
    rw [e1, Int.add_mul_emod_self_left] at hl
    exact hl
  have hres := dq_res_list _ (delta_mem _ (by omega) (by omega)) _ (dq_mem q hq7) _
    (dq_mem (n % 7) (by omega)) hmod
  have hq := dq_inj (by omega) hq7 hres.2.symm
  omega

end Tiling.Rect3
