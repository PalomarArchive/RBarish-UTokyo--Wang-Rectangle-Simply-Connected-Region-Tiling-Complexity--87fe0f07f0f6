module

public import Tiling.Rect3.FollowEvN
import Lean.Elab.Tactic.Omega

/-!
# Lines on the top line of a slot of an upper branch

The top lines of the slots of an upper branch are pairwise different (`upperTop_inj`), and on
the top line of a slot no stack of the upper branch that is present in the row above has a line
(`upper_no_line`): the differences of the top lines and of the lines of the stacks are checked
on finite tables of residues.
-/

@[expose] public section

namespace Tiling.Rect3

open Tiling

theorem slotTop_values (q : Nat) (hq : q < 8) :
    slotTop q = 0 ∨ slotTop q = 447 ∨ slotTop q = 669 ∨ slotTop q = 675 ∨ slotTop q = 897 ∨
      slotTop q = 1344 ∨ slotTop q = 1350 ∨ slotTop q = 1363 := by
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slotTop, dq]

theorem slotTop_mem (q : Nat) (hq : q < 8) :
    slotTop q ∈ [(0 : Int), 447, 669, 675, 897, 1344, 1350, 1363] := by
  rcases slotTop_values q hq with h | h | h | h | h | h | h | h <;> rw [h] <;> simp

theorem slotTop_inj {q q' : Nat} (hq : q < 8) (hq' : q' < 8) (h : slotTop q = slotTop q') :
    q = q' := by
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
  have h' : q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 ∨ q' = 4 ∨ q' = 5 ∨ q' = 6 ∨ q' = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [slotTop, dq] at h ⊢

/-- The top lines of the slots of an upper branch are pairwise different. -/
theorem upperTop_inj {P : Plan} {i e q e' q' : Nat} (hq : q < 8) (hq' : q' < 8) (_he : e ≤ 1)
    (he' : e' ≤ 1) (h : upperTop P i e q = upperTop P i e' q') : e = e' ∧ q = q' := by
  rw [upperTop_eq, upperTop_eq] at h
  have v := slotTop_values q hq
  have v' := slotTop_values q' hq'
  have hee : e = e' := by
    push_cast at h
    rcases v with v | v | v | v | v | v | v | v <;> rcases v' with v' | v' | v' | v' | v' | v' |
      v' | v' <;> omega
  subst hee
  refine ⟨rfl, slotTop_inj hq hq' ?_⟩
  push_cast at h
  omega

theorem top_res_b : ∀ Δ ∈ [(-1 : Int), 0, 1], ∀ d ∈ [(0 : Int), 447, 669, 675, 897, 1344, 1350],
    ∀ s ∈ [(0 : Int), 447, 669, 675, 897, 1344, 1350, 1363],
      (1356 * Δ + s - d) % 2938 = 0 → Δ = 0 ∧ s = d := by
  decide

theorem top_res_c : ∀ Δ ∈ [(-1 : Int), 0, 1],
    ∀ s ∈ [(0 : Int), 447, 669, 675, 897, 1344, 1350, 1363],
      (1356 * Δ + s - 1363) % 148 = 0 → Δ = 0 ∧ s = 1363 := by
  decide

theorem delta1_mem (Δ : Int) (h1 : -1 ≤ Δ) (h2 : Δ ≤ 1) : Δ ∈ [(-1 : Int), 0, 1] := by
  have : Δ = -1 ∨ Δ = 0 ∨ Δ = 1 := by omega
  rcases this with rfl | rfl | rfl <;> simp

/-- A slot of an upper branch begins above the join line of its step. -/
theorem upperTop_lt_join {P : Plan} {i e q : Nat} (hs : USlot P i e q) :
    upperTop P i e q < joinLine P i := by
  obtain ⟨_, he, hq, _⟩ := hs
  have hc2 := creAt_le P i
  have hb := slot_bounds q hq
  rw [upperTop_eq]
  unfold joinLine
  omega

/-- **On the top line of a slot of an upper branch, no stack of the upper branches that is
present in the row above has a line.** -/
theorem upper_no_line {P : Plan} (_hP : Valid P) {i e q : Nat} (hs : USlot P i e q) {t : Int}
    (ht : upperTop P i e q = t) {S : Stk} (hS : IsUpper P (t - 1) S)
    (hl : (t - phase P S) % (S.kind.height : Int) = 0) : False := by
  have hjt := upperTop_lt_join hs
  have hfu := (first_uslot hs).2
  obtain ⟨hi, he, hq, h6⟩ := hs
  have hc2 := creAt_le P i
  have hR1 := Rb_succ P i
  have htop0 := upperTop_ge P i e q hq
  rw [upperTop_zero] at htop0
  have hT := upperTop_eq P i e q
  have hcre : ∀ c, c < P.length → (base P c + 8) * 2938 + 1356 * Rb P c ≤ t - 1 →
      t - 1 < joinLine P c → c = i := by
    intro c _ h1 h2
    rcases Nat.lt_trichotomy c i with h | h | h
    · have := base_lt P h
      have := Rb_mono P (Nat.le_of_lt h)
      unfold joinLine at h2
      omega
    · exact h
    · have := base_lt P h
      have := Rb_mono P (Nat.le_of_lt h)
      unfold joinLine at hjt
      omega
  cases S with
  | a k => exact hS.1 rfl
  | b n =>
    obtain ⟨c1, -, -, c4, c5⟩ := isUpper_b hS
    have hcs := creator_spec P c1
    have hdq := dq_bounds (n % 7)
    have hci : creator P (n / 7) = i := hcre _ hcs.1 (by omega) c5
    rw [hci] at hcs
    have hph : phase P (.b n) = 1356 * ((n / 7 : Nat) : Int) + dq (n % 7) := rfl
    simp only [Stk.kind, Kd.height] at hl
    have hmod : (1356 * (((Rb P i + e : Nat) : Int) - ((n / 7 : Nat) : Int)) + slotTop q -
        dq (n % 7)) % 2938 = 0 := by
      rw [show (1356 * (((Rb P i + e : Nat) : Int) - ((n / 7 : Nat) : Int)) + slotTop q -
          dq (n % 7)) = (t - phase P (.b n)) + 2938 * (-((base P i : Int) + 8)) by
            rw [hph]; omega, Int.add_mul_emod_self_left]
      exact hl
    have hres := top_res_b _ (delta1_mem _ (by omega) (by omega)) _
      (dq_mem (n % 7) (by omega)) _ (slotTop_mem q hq) hmod
    have hq7 : q ≠ 7 := by
      intro h7
      subst h7
      have : slotTop 7 = 1363 := rfl
      have := hdq.2
      omega
    have hsq : slotTop q = dq q := by unfold slotTop; rw [ite_eq_right hq7]
    have hqq := dq_inj (by omega) (by omega) (hsq.symm.trans hres.2)
    have hn : n = 7 * (Rb P i + e) + q := by omega
    unfold slotStk at hfu
    rw [ite_eq_right hq7, ← hn, ht] at hfu
    have := hS.2.1.2.1
    omega
  | c j =>
    obtain ⟨_, ⟨hv, hf1, _⟩, h3⟩ := hS
    simp only [upBit] at h3
    have hcs := creator_spec P hv
    have hfs := first_storage P hv
    have hci : creator P j = i := hcre _ hcs.1 (by omega) h3
    rw [hci] at hcs hfs
    have hcl := cls_eq_tag P i j hi hcs.2.1 hcs.2.2
    have hbase : base P i = 37 * (6 * i + tagAt P i) := rfl
    have htag := tagAt_le P i
    have hph : phase P (.c j) = 1356 * (j : Int) + 447 + 74 * (cls P j : Int) := rfl
    simp only [Stk.kind, Kd.height] at hl
    have hmod : (1356 * (((Rb P i + e : Nat) : Int) - (j : Int)) + slotTop q - 1363) % 148 = 0 := by
      rw [show (1356 * (((Rb P i + e : Nat) : Int) - (j : Int)) + slotTop q - 1363) =
          (t - phase P (.c j)) + 148 * (-(4407 * (i : Int) + 734 * (tagAt P i : Int) + 165)) by
            rw [hph, hcl]; omega, Int.add_mul_emod_self_left]
      exact hl
    have hres := top_res_c _ (delta1_mem _ (by omega) (by omega)) _ (slotTop_mem q hq) hmod
    have hq7 : q = 7 := slotTop_inj hq (by omega) (hres.2.trans rfl)
    subst hq7
    have hj : j = Rb P i + e := by omega
    simp only [slotStk, ite_true] at hfu
    rw [← hj, ht] at hfu
    omega

/-- Every column of the range of an upper branch lies in one of its slots. -/
theorem ub_slot_of {P : Plan} {i : Nat} (hi : i < P.length) {x : Int} (h1 : ubX P i ≤ x)
    (h2 : x < ubX P i + 808 * creAt P i - 98) :
    ∃ e' q', USlot P i e' q' ∧ xi P (Rb P i + e') (nMinus P i) + slotOff q' ≤ x ∧
      x < xi P (Rb P i + e') (nMinus P i) + slotOff q' + slotWidth q' := by
  have hu := upper_full hi h1 h2
  obtain ⟨i', e', q', hi', he', hq', h6', hx1, hx2, hy1, hy2⟩ := hu
  have hii : i' = i := by
    have hf := upper_facts (x := x) (y := joinLine P i - 1) hi' he' hq' h6' hx1 hx2 hy1 hy2
    have h0 : upperTop P i 0 0 ≤ joinLine P i - 1 := by
      rw [upperTop_zero]; unfold joinLine; omega
    exact upper_step_unique hf.2.2.2.2 hy2 h0 (by omega)
  subst hii
  exact ⟨e', q', ⟨hi', he', hq', h6'⟩, hx1, hx2⟩

end Tiling.Rect3
