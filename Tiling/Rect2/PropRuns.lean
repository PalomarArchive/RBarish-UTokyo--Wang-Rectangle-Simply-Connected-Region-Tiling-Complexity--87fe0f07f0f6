module

public import Tiling.Rect2.PropSufficient
import Lean.Elab.Tactic.Omega

/-!
# Grouping a stair of blocks into runs

A stair of blocks found by descending from a block at the chosen edge is a sequence of blocks at
`(As j, yt - s - j s)`, `j ≤ k`, from the top down. Grouping consecutive blocks with equal left
ends into maximal runs gives the description by runs used for proposals: `k'` runs with left ends
`A i` and numbers of layers `L i`, from the bottom up, where consecutive runs have different left
ends (`exists_runs` for an arbitrary sequence, `stair_to_runs` for a stair).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-- The sum `L 0 + ⋯ + L (i - 1)`. -/
def psum (L : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => psum L i + L i

theorem psum_succ (L : Nat → Nat) (i : Nat) : psum L (i + 1) = psum L i + L i := rfl

theorem ord_eq_psum (s : Nat) (y₀ : Int) (L : Nat → Nat) :
    ∀ i, ord s y₀ L i = y₀ + s * (psum L i : Int)
  | 0 => by show y₀ = y₀ + s * ((0 : Nat) : Int); rw [Int.natCast_zero, Int.mul_zero, Int.add_zero]
  | i + 1 => by
    rw [ord_succ, ord_eq_psum s y₀ L i, psum_succ, Int.natCast_add, Int.mul_add]; omega

theorem psum_congr {L L' : Nat → Nat} {k : Nat} (h : ∀ i, i < k → L' i = L i) :
    ∀ i, i ≤ k → psum L' i = psum L i
  | 0, _ => rfl
  | i + 1, hi => by rw [psum_succ, psum_succ, psum_congr h i (by omega), h i (by omega)]

theorem psum_mono {L : Nat → Nat} {i j : Nat} (h : i ≤ j) : psum L i ≤ psum L j := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j + 1
    · rw [e]; exact Nat.le_refl _
    · have := ih (by omega); rw [psum_succ]; omega

/-- **Grouping into maximal runs.** Every sequence of `K ≥ 1` values is the concatenation of
`k ≥ 1` constant runs, consecutive runs having different values. -/
theorem exists_runs (a : Nat → Int) : ∀ K, 0 < K →
    ∃ (k : Nat) (A : Nat → Int) (L : Nat → Nat), 0 < k ∧ (∀ i, i < k → 0 < L i) ∧
      psum L k = K ∧ (∀ i, i < k → ∀ l, l < L i → a (psum L i + l) = A i) ∧
      (∀ i, i + 1 < k → A (i + 1) ≠ A i) := by
  intro K
  induction K with
  | zero => intro h; omega
  | succ K ih =>
    intro _
    by_cases hK : K = 0
    · subst hK
      obtain ⟨L, hL⟩ : ∃ L : Nat → Nat, ∀ i, L i = 1 := ⟨fun _ => 1, fun _ => rfl⟩
      obtain ⟨A, hA⟩ : ∃ A : Nat → Int, ∀ i, A i = a 0 := ⟨fun _ => a 0, fun _ => rfl⟩
      refine ⟨1, A, L, by omega, fun i _ => by rw [hL]; omega, ?_,
        fun i hi l hl => ?_, fun i hi => by omega⟩
      · rw [psum_succ, hL]; rfl
      · rw [hL] at hl
        rw [show i = 0 by omega, show l = 0 by omega, hA]
        rfl
    obtain ⟨k, A, L, hk, hL, hsum, hmem, hne⟩ := ih (by omega)
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    by_cases heq : a K = A j
    · obtain ⟨L', hL'⟩ : ∃ L' : Nat → Nat, ∀ i, L' i = if i = j then L i + 1 else L i :=
        ⟨_, fun _ => rfl⟩
      have e : ∀ i, i ≤ j → psum L' i = psum L i :=
        psum_congr (fun i hi => by rw [hL', ite_eq_right (by omega)])
      refine ⟨j + 1, A, L', hk, fun i hi => ?_, ?_, fun i hi l hl => ?_, hne⟩
      · rw [hL']; split <;> (have := hL i hi; omega)
      · rw [psum_succ, e j (Nat.le_refl _), hL', ite_eq_left rfl]
        rw [psum_succ] at hsum
        omega
      · rw [e i (by omega)]
        rw [hL'] at hl
        by_cases hi' : i = j
        · rw [ite_eq_left hi'] at hl
          by_cases hl' : l < L i
          · exact hmem i hi l hl'
          · rw [show l = L i by omega, hi', ← psum_succ, hsum]; exact heq
        · rw [ite_eq_right hi'] at hl
          exact hmem i hi l hl
    · obtain ⟨L', hL'⟩ : ∃ L' : Nat → Nat, ∀ i, L' i = if i = j + 1 then 1 else L i :=
        ⟨_, fun _ => rfl⟩
      obtain ⟨A', hA'⟩ : ∃ A' : Nat → Int, ∀ i, A' i = if i = j + 1 then a K else A i :=
        ⟨_, fun _ => rfl⟩
      have e : ∀ i, i ≤ j + 1 → psum L' i = psum L i :=
        psum_congr (fun i hi => by rw [hL', ite_eq_right (by omega)])
      refine ⟨j + 1 + 1, A', L', by omega, fun i hi => ?_, ?_, fun i hi l hl => ?_,
        fun i hi => ?_⟩
      · rw [hL']; split
        · omega
        · exact hL i (by omega)
      · rw [psum_succ, e (j + 1) (Nat.le_refl _), hL', ite_eq_left rfl, hsum]
      · rw [e i (by omega), hA']
        rw [hL'] at hl
        by_cases hi' : i = j + 1
        · rw [ite_eq_left hi'] at hl ⊢
          rw [show l = 0 by omega, hi', hsum]
          rfl
        · rw [ite_eq_right hi'] at hl ⊢
          exact hmem i (by omega) l hl
      · rw [hA', hA']
        by_cases hi' : i + 1 = j + 1
        · rw [ite_eq_left hi', ite_eq_right (by omega), show i = j by omega]
          exact heq
        · rw [ite_eq_right hi', ite_eq_right (by omega)]
          exact hne i (by omega)

/-- **From a stair of blocks to runs.** Blocks at `(As j, yt - s - j s)` for `j ≤ k` (from the
top down) with consecutive left ends differing by less than `W` group into runs from the bottom
up: the run `i` consists of the blocks at `(A i, ord i + s l)`, `l < L i`, the lowest ordinate is
`yt - s - k s`, the top of the last run is `yt`, the first run starts with the lowest block, the
last run ends with the highest block, and consecutive runs have different left ends that differ by
less than `W`. -/
theorem stair_to_runs {W : Int} {Q : Int → Int → Prop} {k : Nat} {As : Nat → Int} {yt : Int}
    (s : Nat) (hQ : ∀ j, j ≤ k → Q (As j) (yt - s - (j : Int) * s))
    (hstep : ∀ j, j < k → As (j + 1) - As j < W ∧ As j - As (j + 1) < W) :
    ∃ (kk : Nat) (A : Nat → Int) (L : Nat → Nat), 0 < kk ∧ (∀ i, i < kk → 0 < L i) ∧
      ord s (yt - s - (k : Int) * s) L kk = yt ∧
      (∀ i, i < kk → ∀ l, l < L i → Q (A i) (ord s (yt - s - (k : Int) * s) L i + s * l)) ∧
      (∀ i, i + 1 < kk → A (i + 1) ≠ A i ∧ A (i + 1) - A i < W ∧ A i - A (i + 1) < W) ∧
      A 0 = As k ∧ A (kk - 1) = As 0 := by
  obtain ⟨kk, A, L, hkk, hL, hsum, hmem, hne⟩ := exists_runs (fun i => As (k - i)) (k + 1)
    (by omega)
  have hbound : ∀ i, i < kk → ∀ l, l < L i → psum L i + l ≤ k := by
    intro i hi l hl
    have := psum_mono (L := L) (show i + 1 ≤ kk by omega)
    rw [psum_succ] at this
    omega
  refine ⟨kk, A, L, hkk, hL, ?_, fun i hi l hl => ?_, fun i hi => ⟨hne i hi, ?_⟩, ?_, ?_⟩
  · rw [ord_eq_psum, hsum, Int.natCast_add, Int.mul_add]
    have := Int.mul_comm (k : Int) (s : Int)
    omega
  · have hb := hbound i hi l hl
    have e1 := hmem i hi l hl
    rw [← e1, ord_eq_psum]
    have := hQ (k - (psum L i + l)) (by omega)
    rw [Int.natCast_sub hb, Int.natCast_add] at this
    have e2 : yt - s - ((k : Int) - ((psum L i : Int) + l)) * s =
        yt - s - (k : Int) * s + s * (psum L i : Int) + s * l := by
      rw [Int.sub_mul, Int.add_mul, Int.mul_comm (psum L i : Int), Int.mul_comm (l : Int)]
      omega
    rw [e2] at this
    exact this
  · -- the last block of the run `i` and the first block of the run `i + 1`
    have h1 := hmem i (by omega) (L i - 1) (by have := hL i (by omega); omega)
    have h2 := hmem (i + 1) hi 0 (hL (i + 1) hi)
    have hb := hbound (i + 1) hi 0 (hL (i + 1) hi)
    rw [psum_succ, Nat.add_zero] at h2 hb
    have hLi := hL i (by omega)
    have hst := hstep (k - (psum L i + L i)) (by omega)
    rw [show k - (psum L i + L i) + 1 = k - (psum L i + (L i - 1)) by omega, h1, h2] at hst
    omega
  · have := hmem 0 hkk 0 (hL 0 hkk)
    rw [← this]
    rfl
  · have hl := hL (kk - 1) (by omega)
    have := hmem (kk - 1) (by omega) (L (kk - 1) - 1) (by omega)
    rw [← this]
    obtain ⟨j, rfl⟩ : ∃ j, kk = j + 1 := ⟨kk - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hl ⊢
    rw [psum_succ] at hsum
    rw [show k - (psum L j + (L j - 1)) = 0 by omega]

end Tiling.Rect2
