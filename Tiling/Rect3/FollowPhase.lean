module

public import Tiling.Rect3.FollowInv
import Lean.Elab.Tactic.Omega

/-!
# Consecutive stacks never end on a common line

The lines of two stacks of `B`'s that are consecutive in their order differ by `447`, `222`, `6`,
`222`, `447`, `6` or `6` modulo `2938`; those of two consecutive storage stacks by `24` or `98`
modulo `148`; and consecutive signals have levels that differ modulo `3`. So two consecutive
stacks of one kind never have a common line (`consec_b`, `consec_c`, `consec_a`).
-/

@[expose] public section

namespace Tiling.Rect3

open Tiling

theorem cls_le_one' (P : Plan) (j : Nat) : cls P j ≤ 1 := by
  unfold cls
  have h : ∀ x ∈ classes P, x ≤ 1 := by
    intro x hx
    unfold classes at hx
    rw [List.mem_flatMap] at hx
    obtain ⟨s, _, hs⟩ := hx
    rw [List.eq_of_mem_replicate hs]
    exact Bool.toNat_le _
  cases hc : (classes P)[j]? with
  | none => simp
  | some v =>
    simp only [Option.getD_some]
    exact h v (List.mem_of_getElem? hc)

theorem phase_b (P : Plan) (j q : Nat) (hq : q < 7) :
    phase P (.b (7 * j + q)) = 1356 * j + dq q := by
  simp only [phase]
  rw [show (7 * j + q) / 7 = j by omega, show (7 * j + q) % 7 = q by omega]

/-- Two consecutive stacks of `B`'s have no common line. -/
theorem consec_b (P : Plan) (n : Nat) (t : Int) (h1 : (t - phase P (.b n)) % 2938 = 0)
    (h2 : (t - phase P (.b (n + 1))) % 2938 = 0) : False := by
  obtain ⟨j, q, rfl, hq⟩ : ∃ j q, n = 7 * j + q ∧ q < 7 := ⟨n / 7, n % 7, by omega, by omega⟩
  rw [phase_b P j q hq] at h1
  by_cases h6 : q = 6
  · subst h6
    rw [show 7 * j + 6 + 1 = 7 * (j + 1) + 0 by omega, phase_b P (j + 1) 0 (by omega)] at h2
    simp only [dq] at h1 h2
    push_cast at h2
    omega
  · rw [show 7 * j + q + 1 = 7 * j + (q + 1) by omega, phase_b P j (q + 1) (by omega)] at h2
    have hq' : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [dq] at h1 h2 <;> omega

/-- Two consecutive storage stacks have no common line. -/
theorem consec_c (P : Plan) (j : Nat) (t : Int) (h1 : (t - phase P (.c j)) % 148 = 0)
    (h2 : (t - phase P (.c (j + 1))) % 148 = 0) : False := by
  have a1 := cls_le_one' P j
  have a2 := cls_le_one' P (j + 1)
  simp only [phase] at h1 h2
  push_cast at h1 h2
  omega

/-- Two consecutive signals have no common line. -/
theorem consec_a (P : Plan) {k : Nat} (hk : k + 1 < nSigs P) (t : Int)
    (h1 : (t - phase P (.a k)) % 3 = 0) (h2 : (t - phase P (.a (k + 1))) % 3 = 0) : False := by
  have hc := signals_consec P k (sigAt P k) (sigAt P (k + 1)) (sigAt_get P (by omega))
    (sigAt_get P hk)
  have := hc.2
  simp only [phase] at h1 h2
  omega

end Tiling.Rect3
