module

import Lean.Elab.Tactic.Omega

/-!
# Aligning two interleaved sequences of events

This file proves an arithmetic lemma about two rows of cells that lie on top of each other.
Along the common columns `1, …, N`, some cells of the upper row are *upper events* (`mu j = 1`)
and some cells of the lower row are *lower events* (`ml j = 1`); the difference `δ j` of two
counting functions changes by `ml (j + 1) - mu (j + 1)` from the cut `j` to the cut `j + 1`.
Suppose that

* below an upper event there is no lower event, and the difference before an upper event is
  odd (`hF1`);
* between two lower events there is an upper event (`hF2`).

Then an even shift `e` brings the difference into `[-1, 1]` at all cuts and makes it exactly
`1` before every upper event (`seq_shift`). If there is an upper event, the shift is the one
that makes the difference `1` before the first of them; then the difference is `1` before
every upper event, `0` after it, and it rises to `1` at the unique lower event between two
consecutive upper events.
-/

@[expose] public section

namespace Tiling.Wang4

/-- A property of numbers that holds somewhere holds at a least number. -/
theorem exists_least (P : Nat → Prop) (h : ∃ j, P j) : ∃ j, P j ∧ ∀ i, i < j → ¬ P i := by
  obtain ⟨j, hj⟩ := h
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hmin : ∃ i, i < j ∧ P i
    · obtain ⟨i, hij, hi⟩ := hmin
      exact ih i hij hi
    · exact ⟨j, hj, fun i hi hP => hmin ⟨i, hi, hP⟩⟩

/-- **Aligning two interleaved sequences of events.** -/
theorem seq_shift (N : Nat) (δ : Nat → Int) (mu ml : Nat → Nat)
    (hmu : ∀ j, mu j ≤ 1) (hml : ∀ j, ml j ≤ 1)
    (hstep : ∀ j, j < N → δ (j + 1) = δ j + ml (j + 1) - mu (j + 1))
    (hF1 : ∀ j, j < N → mu (j + 1) = 1 → ml (j + 1) = 0 ∧ δ j % 2 = 1)
    (hF2 : ∀ i i', 1 ≤ i → i < i' → i' ≤ N → ml i = 1 → ml i' = 1 →
      ∃ z, i < z ∧ z < i' ∧ mu z = 1) :
    ∃ e : Int, e % 2 = 0 ∧ (∀ j, j ≤ N → -1 ≤ δ j + e ∧ δ j + e ≤ 1) ∧
      ∀ j, j < N → mu (j + 1) = 1 → δ j + e = 1 := by
  by_cases hU : ∃ j, j < N ∧ mu (j + 1) = 1
  · -- the first upper event fixes the shift
    obtain ⟨j₁, ⟨hj₁N, hj₁⟩, hmin⟩ := exists_least (fun j => j < N ∧ mu (j + 1) = 1) hU
    clear hU
    have hodd := (hF1 j₁ hj₁N hj₁).2
    have hml₁ := (hF1 j₁ hj₁N hj₁).1
    refine ⟨1 - δ j₁, by omega, ?_⟩
    have hnoU : ∀ j, j < j₁ → mu (j + 1) = 0 := by
      intro j hj
      have := hmin j hj
      have := hmu (j + 1)
      have : j < N := by omega
      omega
    -- after the first upper event
    have fwd : ∀ k, j₁ + 1 + k ≤ N →
        (δ (j₁ + 1 + k) + (1 - δ j₁) = 0 ∨ δ (j₁ + 1 + k) + (1 - δ j₁) = 1) ∧
        (δ (j₁ + 1 + k) + (1 - δ j₁) = 1 → ∃ i, j₁ + 1 < i ∧ i ≤ j₁ + 1 + k ∧ ml i = 1 ∧
          ∀ z, i < z → z ≤ j₁ + 1 + k → mu z = 0) := by
      intro k
      induction k with
      | zero =>
        intro _
        have := hstep j₁ hj₁N
        simp only [Nat.add_zero]
        constructor
        · omega
        · intro h; omega
      | succ k ih =>
        intro hk
        obtain ⟨h1, h2⟩ := ih (by omega)
        have hs := hstep (j₁ + 1 + k) (by omega)
        have e1 : j₁ + 1 + (k + 1) = j₁ + 1 + k + 1 := by omega
        rw [e1]
        have hmu' := hmu (j₁ + 1 + k + 1)
        have hml' := hml (j₁ + 1 + k + 1)
        by_cases hu : mu (j₁ + 1 + k + 1) = 1
        · obtain ⟨hl, ho⟩ := hF1 (j₁ + 1 + k) (by omega) hu
          clear h2
          constructor
          · omega
          · intro h; omega
        · have hu0 : mu (j₁ + 1 + k + 1) = 0 := by omega
          by_cases hl : ml (j₁ + 1 + k + 1) = 1
          · have hprev : δ (j₁ + 1 + k) + (1 - δ j₁) = 0 := by
              rcases h1 with h | h
              · exact h
              · exfalso
                obtain ⟨i, hi1, hi2, hi3, hi4⟩ := h2 h
                obtain ⟨z, hz1, hz2, hz3⟩ := hF2 i (j₁ + 1 + k + 1) (by omega) (by omega)
                  (by omega) hi3 hl
                have := hi4 z hz1 (by omega)
                omega
            clear h2
            constructor
            · omega
            · intro _
              refine ⟨j₁ + 1 + k + 1, by omega, Nat.le_refl _, hl, fun z hz1 hz2 => ?_⟩
              omega
          · have hl0 : ml (j₁ + 1 + k + 1) = 0 := by omega
            have hsame : δ (j₁ + 1 + k + 1) = δ (j₁ + 1 + k) := by omega
            constructor
            · clear h2; omega
            · intro h
              rw [hsame] at h
              obtain ⟨i, hi1, hi2, hi3, hi4⟩ := h2 h
              refine ⟨i, hi1, by omega, hi3, fun z hz1 hz2 => ?_⟩
              by_cases hz : z = j₁ + 1 + k + 1
              · rw [hz]; exact hu0
              · exact hi4 z hz1 (by omega)
    -- before the first upper event
    have bwd : ∀ k, k ≤ j₁ →
        (δ (j₁ - k) + (1 - δ j₁) = 0 ∨ δ (j₁ - k) + (1 - δ j₁) = 1) ∧
        (δ (j₁ - k) + (1 - δ j₁) = 0 → ∃ i, j₁ - k < i ∧ i ≤ j₁ ∧ ml i = 1) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [Nat.sub_zero]
        constructor
        · omega
        · intro h; omega
      | succ k ih =>
        intro hk
        obtain ⟨h1, h2⟩ := ih (by omega)
        have hs := hstep (j₁ - (k + 1)) (by omega)
        have e1 : j₁ - (k + 1) + 1 = j₁ - k := by omega
        rw [e1] at hs
        have hu0 := hnoU (j₁ - (k + 1)) (by omega)
        rw [e1] at hu0
        have hml' := hml (j₁ - k)
        by_cases hl : ml (j₁ - k) = 1
        · have hcur : δ (j₁ - k) + (1 - δ j₁) = 1 := by
            rcases h1 with h | h
            · exfalso
              obtain ⟨i, hi1, hi2, hi3⟩ := h2 h
              obtain ⟨z, hz1, hz2, hz3⟩ := hF2 (j₁ - k) i (by omega) hi1 (by omega) hl hi3
              have := hnoU (z - 1) (by omega)
              have e2 : z - 1 + 1 = z := by omega
              rw [e2] at this
              omega
            · exact h
          clear h2
          constructor
          · omega
          · intro _
            exact ⟨j₁ - k, by omega, by omega, hl⟩
        · have hl0 : ml (j₁ - k) = 0 := by omega
          have hsame : δ (j₁ - (k + 1)) = δ (j₁ - k) := by omega
          constructor
          · clear h2; omega
          · intro h
            rw [hsame] at h
            obtain ⟨i, hi1, hi2, hi3⟩ := h2 h
            exact ⟨i, by omega, hi2, hi3⟩
    refine ⟨fun j hj => ?_, fun j hj hu => ?_⟩
    · by_cases hjj : j₁ + 1 ≤ j
      · have := (fwd (j - (j₁ + 1)) (by omega)).1
        have e1 : j₁ + 1 + (j - (j₁ + 1)) = j := by omega
        rw [e1] at this
        omega
      · have := (bwd (j₁ - j) (by omega)).1
        have e1 : j₁ - (j₁ - j) = j := by omega
        rw [e1] at this
        omega
    · have hodd' := (hF1 j hj hu).2
      by_cases hjj : j₁ + 1 ≤ j
      · have := (fwd (j - (j₁ + 1)) (by omega)).1
        have e1 : j₁ + 1 + (j - (j₁ + 1)) = j := by omega
        rw [e1] at this
        omega
      · have hj' : j = j₁ := by
          by_cases hlt : j < j₁
          · exact absurd ⟨hj, hu⟩ (hmin j hlt)
          · omega
        subst hj'
        omega
  · -- no upper event: the difference rises at most once
    have hnoU : ∀ j, j < N → mu (j + 1) = 0 := by
      intro j hj
      have := hmu (j + 1)
      by_cases h : mu (j + 1) = 1
      · exact absurd ⟨j, hj, h⟩ hU
      · omega
    let e : Int := if δ 0 % 2 = 0 then -δ 0 else -δ 0 - 1
    have he : e % 2 = 0 ∧ (δ 0 + e = 0 ∨ δ 0 + e = -1) := by
      show (if δ 0 % 2 = 0 then -δ 0 else -δ 0 - 1) % 2 = 0 ∧
        (δ 0 + (if δ 0 % 2 = 0 then -δ 0 else -δ 0 - 1) = 0 ∨
          δ 0 + (if δ 0 % 2 = 0 then -δ 0 else -δ 0 - 1) = -1)
      split <;> omega
    have inv : ∀ j, j ≤ N → (δ j = δ 0 ∨ δ j = δ 0 + 1) ∧
        (δ j = δ 0 + 1 → ∃ i, 1 ≤ i ∧ i ≤ j ∧ ml i = 1) := by
      intro j
      induction j with
      | zero =>
        intro _
        constructor
        · omega
        · intro h; omega
      | succ j ih =>
        intro hj
        obtain ⟨h1, h2⟩ := ih (by omega)
        have hs := hstep j (by omega)
        have hu := hnoU j (by omega)
        have hml' := hml (j + 1)
        by_cases hl : ml (j + 1) = 1
        · have hcur : δ j = δ 0 := by
            rcases h1 with h | h
            · exact h
            · exfalso
              obtain ⟨i, hi1, hi2, hi3⟩ := h2 h
              obtain ⟨z, hz1, hz2, hz3⟩ := hF2 i (j + 1) hi1 (by omega) hj hi3 hl
              have := hnoU (z - 1) (by omega)
              have e2 : z - 1 + 1 = z := by omega
              rw [e2] at this
              omega
          clear h2
          constructor
          · omega
          · intro _
            exact ⟨j + 1, by omega, Nat.le_refl _, hl⟩
        · have hsame : δ (j + 1) = δ j := by omega
          constructor
          · clear h2; omega
          · intro h
            rw [hsame] at h
            obtain ⟨i, hi1, hi2, hi3⟩ := h2 h
            exact ⟨i, hi1, by omega, hi3⟩
    refine ⟨e, he.1, fun j hj => ?_, fun j hj hu => ?_⟩
    · have := (inv j hj).1
      omega
    · have := hnoU j hj
      omega

end Tiling.Wang4
