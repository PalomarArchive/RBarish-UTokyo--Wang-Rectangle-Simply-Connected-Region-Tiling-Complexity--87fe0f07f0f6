module

public import Tiling.Rect2.GenBlock
import Lean.Elab.Tactic.Omega

/-!
# Below a block

Let a block at `(A, y₀)` (the `m` copies of `T` at `(A + k r, y₀)`) have a low left end and a
horizontal node `C` of height `K - 1`, where `K` bounds the heights of all edges of the tiling and
exceeds those of the exterior edges (`MaxCtx`), and let all cells just below the block belong to
`D`. The tiles just below the block meet its bottom with their tops, whose node is `C`.

* A copy of `T` there has a wall that is not low, because `m ∤ r`; that wall has height `K`, so
  the copy of `T` belongs to a block whose top is the bottom of the first block; the left ends of
  the two blocks differ by a multiple of `m`, since the labels agree on the common part.
* A copy of `R` there has both walls low, since a vertical side of height `K` belongs to a copy of
  `T`. If all tiles below the block are copies of `R`, they are the `r` copies of `R` at
  `(A + i m, y₀ - n)` (`MaxCtx.below_block`).

The file also contains the facts on grids of copies of a rectangle that the exchanges use.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-! ### Grids of copies of a rectangle -/

/-- The copies of the rectangle `a × b` in the grid that tiles the rectangle of width `k a` and
height `l b` at `(x₀, y₀)`. -/
theorem mem_grid {a b k l : Nat} (ha : 0 < a) (hb : 0 < b) {x₀ y₀ : Int}
    (u : Nat × Nat × Cell) :
    u ∈ bricksOf a b (k * a, l * b, (x₀, y₀)) ↔
      ∃ i j : Nat, i < k ∧ j < l ∧ u = (a, b, (x₀ + (i : Int) * a, y₀ + (j : Int) * b)) := by
  rw [mem_bricksOf]
  dsimp only
  rw [Nat.mul_div_cancel k ha, Nat.mul_div_cancel l hb]
  constructor
  · rintro ⟨i, j, hi, hj, rfl⟩
    exact ⟨i, j, hi, hj, by rw [Int.mul_comm (a : Int), Int.mul_comm (b : Int)]⟩
  · rintro ⟨i, j, hi, hj, rfl⟩
    exact ⟨i, j, hi, hj, by rw [Int.mul_comm (a : Int), Int.mul_comm (b : Int)]⟩

/-- The grid tiles the rectangle. -/
theorem grid_tiling {a b k l : Nat} (ha : 0 < a) (hb : 0 < b) (x₀ y₀ : Int) :
    IsRectTiling [(a, b)] (InRect (k * a) (l * b) (x₀, y₀))
      (bricksOf a b (k * a, l * b, (x₀, y₀))) :=
  bricksOf_tiling a b ha hb (k * a, l * b, (x₀, y₀)) (Nat.dvd_mul_left a k) (Nat.dvd_mul_left b l)

/-- The copies in a grid are pairwise distinct. -/
theorem grid_nodup {a b k l : Nat} (ha : 0 < a) (hb : 0 < b) (x₀ y₀ : Int) :
    (bricksOf a b (k * a, l * b, (x₀, y₀))).Nodup :=
  nodup_of_tiling (grid_tiling ha hb x₀ y₀) (fun z hz => by
    rw [List.mem_singleton.mp hz]; exact ⟨ha, hb⟩)

/-- A sum over the copies in a grid. -/
theorem lsum_grid {a b k l : Nat} (ha : 0 < a) (hb : 0 < b) (x₀ y₀ : Int)
    (f : Nat × Nat × Cell → Nat) :
    lsum f (bricksOf a b (k * a, l * b, (x₀, y₀))) =
      rsum k (fun i => rsum l (fun j => f (a, b, (x₀ + (i : Int) * a, y₀ + (j : Int) * b)))) := by
  unfold bricksOf rsum
  dsimp only
  rw [Nat.mul_div_cancel k ha, Nat.mul_div_cancel l hb, lsum_flatMap]
  apply lsum_congr
  intro i _
  rw [lsum_map]
  apply lsum_congr
  intro j _
  rw [Int.mul_comm (a : Int), Int.mul_comm (b : Int)]

theorem rsum_add_const (k c : Nat) (g : Nat → Nat) :
    rsum k (fun i => g i + c) = rsum k g + k * c := by
  induction k with
  | zero => rw [rsum_zero, rsum_zero, Nat.zero_mul]
  | succ k ih => rw [rsum_succ, rsum_succ, ih, Nat.succ_mul]; omega

/-- The product of two natural numbers is bounded as expected. -/
theorem mul_succ_le {i k a : Nat} (h : i < k) : (i : Int) * a + a ≤ (k : Int) * a := by
  have : (i + 1) * a ≤ k * a := Nat.mul_le_mul_right a h
  have e1 : (((i + 1) * a : Nat) : Int) = (i : Int) * a + a := by
    rw [Int.natCast_mul, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
  have e2 : ((k * a : Nat) : Int) = (k : Int) * a := Int.natCast_mul k a
  omega

theorem mul_nonneg' (i a : Nat) : (0 : Int) ≤ (i : Int) * a := Int.mul_nonneg (by omega) (by omega)

namespace MaxCtx

variable {m n r s : Nat} {D : Cell → Prop} {ρ : Bool} {T : LabTiling m n r s D} {K : Nat}

/-- **The tiles just below a block.** Under the hypotheses of the analysis of the largest height
`K`, let the block at `(A, y₀)` have a low left end and a horizontal node of height `K - 1`, and
let all cells just below it belong to `D`. Then there is a block at `(A', y₀ - s)` with a low left
end, a horizontal node of height `K - 1`, `A' ≡ A (mod m)` and `|A' - A| < m r`, or the tiles below
the block are the `r` copies of `R` at `(A + i m, y₀ - n)`. -/
theorem below_block (h : MaxCtx ρ T K) {A y₀ : Int} (hB : HasBlock m r s T.placed A y₀)
    (hlow : IsLow ρ true (T.lam (A, y₀))) (hC : height ρ (nodeOf true (T.lam (A, y₀))) + 1 = K)
    (hD : ∀ x, A ≤ x → x < A + (m : Int) * r → D (x, y₀ - 1)) :
    (∃ A', HasBlock m r s T.placed A' (y₀ - s) ∧ IsLow ρ true (T.lam (A', y₀ - s)) ∧
      height ρ (nodeOf true (T.lam (A', y₀ - s))) + 1 = K ∧ (m : Int) ∣ A' - A ∧
      A - (m : Int) * r < A' ∧ A' < A + (m : Int) * r) ∨
    (∀ i : Nat, i < r → (m, n, (A + (i : Int) * m, y₀ - n)) ∈ T.placed) := by
  have hg := h.gen
  obtain ⟨hm, hn, hr, hs, hmr, hns⟩ := hg
  obtain ⟨gA, hgA⟩ : ∃ g, T.lam (A, y₀) = g := ⟨_, rfl⟩
  rw [hgA] at hlow hC
  have hbot := T.block_bottom (by omega) (by omega) hB
  have hlowiff : ∀ e : Int, IsLow ρ true (gA.hz e) ↔ (m : Int) ∣ e := isLow_hz_iff (by omega) hlow
  -- a wall below the block that is not low has height `K`
  have hKwall : ∀ e : Int, ¬ (m : Int) ∣ e → height ρ (nodeOf false (gA.hz e)) = K := by
    intro e hne
    rcases height_adj ρ true (gA.hz e) with h' | h'
    · have h2 : height ρ (nodeOf false (gA.hz e)) = height ρ (nodeOf true (gA.hz e)) + 1 := h'
      rw [h2, nodeOf_hz]; omega
    · exact absurd ((hlowiff e).mp h') hne
  -- the tile below a column of the block
  have below : ∀ x, A ≤ x → x < A + (m : Int) * r → ∃ (w hh : Nat) (a : Int),
      (w, hh, (a, y₀ - (hh : Int))) ∈ T.placed ∧ a ≤ x ∧ x < a + w ∧
      T.lam (a, y₀) = gA.hz (a - A) ∧ ((w = m ∧ hh = n) ∨ (w = r ∧ hh = s)) := by
    intro x h1 h2
    obtain ⟨⟨w, hh, a, b⟩, ht, hc⟩ := T.cover (hD x h1 h2)
    obtain ⟨k, hk, h3, h4⟩ := LabTiling.block_index (m := m) (r := r) (by omega) h1 h2
    have hTk := hB k hk
    have hcases := T.tile_cases ht
    dsimp only at hcases
    have hnc : ¬ Covers (w, hh, a, b) (x, y₀) := fun hc' => by
      have e := tiling_eq_of_covers T.tiling ht hTk hc' (by unfold Covers InRect; dsimp only; omega)
      rw [e] at hc; unfold Covers InRect at hc; dsimp only at hc; omega
    unfold Covers InRect at hc hnc
    dsimp only at hc hnc
    have hb : b = y₀ - hh := by omega
    have htop := T.label.hrun (y := y₀) (x₀ := a) (x₁ := a + w) (fun x' h1 h2 => by
      have := tEdgeE_top T.tiling ht (by dsimp only; omega) (x := x') (by dsimp only; omega)
        (by dsimp only; omega)
      dsimp only at this
      rw [show b + (hh : Int) = y₀ by omega] at this
      exact this) x (by omega) (by omega)
    have e := hbot x h1 (by omega)
    rw [hgA, htop] at e
    have e2 : T.lam (a, y₀) = gA.hz (a - A) := by
      have := congrArg (fun g => g.hz (-(x - a))) e
      rw [FP.hz_add, FP.hz_add, Int.add_right_neg, FP.hz_zero,
        show x - A + -(x - a) = a - A by omega] at this
      exact this
    exact ⟨w, hh, a, by rw [← hb]; exact ht, by omega, by omega, e2, hcases⟩
  by_cases hT : ∃ x a, A ≤ x ∧ x < A + (m : Int) * r ∧ (r, s, (a, y₀ - s)) ∈ T.placed ∧
      a ≤ x ∧ x < a + r
  · -- a copy of `T` below the block
    left
    obtain ⟨x, a, h1, h2, hta, h3, h4⟩ := hT
    obtain ⟨w', hh', a', hta', h5, h6, hla', hc'⟩ := below x h1 h2
    have e := tiling_eq_of_covers T.tiling hta hta' (c := (x, y₀ - 1))
      (by unfold Covers InRect; dsimp only; omega) (by
        unfold Covers InRect; dsimp only
        rcases hc' with ⟨_, e2⟩ | ⟨_, e2⟩ <;> subst e2 <;> omega)
    have ea : a' = a := by
      have := congrArg (fun t => t.2.2.1) e; dsimp only at this; omega
    rw [ea] at hla'
    -- the labels at the two walls of the copy of `T`
    have htop := T.label.hrun (y := y₀) (x₀ := a) (x₁ := a + r) (fun x' h1 h2 => by
      have := tEdgeE_top T.tiling hta (by dsimp only; omega) (x := x') (by dsimp only; omega)
        (by dsimp only; omega)
      dsimp only at this
      rw [show y₀ - (s : Int) + s = y₀ by omega] at this
      exact this) (a + r) (by omega) (by omega)
    rw [hla', FP.hz_add, show a - A + (a + r - a) = a + r - A by omega] at htop
    -- a wall that is not low
    obtain ⟨wl, hwl1, hwl2, hwl3⟩ : ∃ wl, (wl = a ∨ wl = a + r) ∧ ¬ (m : Int) ∣ wl - A ∧
        T.lam (wl, y₀) = gA.hz (wl - A) := by
      by_cases hd : (m : Int) ∣ a - A
      · refine ⟨a + r, Or.inr rfl, fun hd' => not_dvd_r h.gen ?_, htop⟩
        have := Int.dvd_sub hd' hd
        rwa [show a + (r : Int) - A - (a - A) = r by omega] at this
      · exact ⟨a, Or.inl rfl, hd, hla'⟩
    have hedge : TEdgeN D T.placed wl (y₀ - 1) := by
      rcases hwl1 with rfl | rfl
      · have := tEdgeN_left T.tiling hta (by dsimp only; omega) (y := y₀ - 1)
          (by dsimp only; omega) (by dsimp only; omega)
        exact this
      · have := tEdgeN_right T.tiling hta (by dsimp only; omega) (y := y₀ - 1)
          (by dsimp only; omega) (by dsimp only; omega)
        exact this
    have hK' : htN ρ T.lam wl (y₀ - 1) = K := by
      unfold htN
      have e3 := T.label.north wl (y₀ - 1) hedge
      rw [show y₀ - 1 + 1 = y₀ by omega, hwl3] at e3
      rw [← nodeOf_vz (T.lam (wl, y₀ - 1)) 1, ← e3]
      exact hKwall _ hwl2
    obtain ⟨A', y₀', hB', hlow', hC', hy1, hy2, hA1, hA2, hdr⟩ := h.block_of_side hedge hK'
    -- the new block contains the copy of `T`
    have hdA : (r : Int) ≤ wl - A' := Int.le_of_dvd (by omega) hdr
    have hdA' : (r : Int) ≤ A' + (m : Int) * r - wl := Int.le_of_dvd (by omega) (by
      have := Int.dvd_sub (Int.dvd_mul_left (m : Int) (r : Int)) hdr
      rwa [show (m : Int) * r - (wl - A') = A' + (m : Int) * r - wl by omega] at this)
    obtain ⟨k, hk, h7, h8⟩ := LabTiling.block_index (m := m) (r := r) (A := A') (x := x) (by omega)
      (by rcases hwl1 with rfl | rfl <;> omega) (by rcases hwl1 with rfl | rfl <;> omega)
    have e4 := tiling_eq_of_covers T.tiling (hB' k hk) hta (c := (x, y₀ - 1))
      (by unfold Covers InRect; dsimp only; omega) (by unfold Covers InRect; dsimp only; omega)
    have ey : y₀' = y₀ - s := by
      have := congrArg (fun t => t.2.2.2) e4; dsimp only at this; omega
    rw [ey] at hB' hlow' hC'
    -- the left ends of the two blocks are congruent modulo `m`
    have htop' := T.block_top (by omega) (by omega) (by omega) hB' x
      (by rcases hwl1 with rfl | rfl <;> omega) (by rcases hwl1 with rfl | rfl <;> omega)
    rw [show y₀ - (s : Int) + s = y₀ by omega, hbot x h1 (by omega), hgA] at htop'
    have e5 : T.lam (A', y₀ - s) = gA.hz (A' - A) := by
      have := congrArg (fun g => g.hz (-(x - A'))) htop'
      rw [FP.hz_add, FP.hz_add, Int.add_right_neg, FP.hz_zero,
        show x - A + -(x - A') = A' - A by omega] at this
      exact this.symm
    refine ⟨A', hB', hlow', hC', ?_, by rcases hwl1 with rfl | rfl <;> omega,
      by rcases hwl1 with rfl | rfl <;> omega⟩
    rw [e5] at hlow'
    exact (hlowiff _).mp hlow'
  · -- only copies of `R` below the block
    right
    intro i hi
    have hx := mul_succ_le (a := m) hi
    have hx0 := mul_nonneg' i m
    obtain ⟨w', hh', a, hta, h5, h6, hla, hc'⟩ := below (A + (i : Int) * m) (by omega)
      (by rw [Int.mul_comm (m : Int)]; omega)
    have hR : w' = m ∧ hh' = n := by
      rcases hc' with e | ⟨e1, e2⟩
      · exact e
      · subst e1 e2
        exact absurd ⟨A + (i : Int) * m, a, by omega, by rw [Int.mul_comm (m : Int)]; omega,
          hta, h5, h6⟩ hT
    obtain ⟨e1, e2⟩ := hR
    rw [e1, e2] at hta
    rw [e1] at h6
    -- the left wall is low
    have hdl : (m : Int) ∣ a - A := by
      apply Classical.byContradiction
      intro hnd
      have hedge : TEdgeN D T.placed a (y₀ - 1) := by
        have := tEdgeN_left T.tiling hta (by dsimp only; omega) (y := y₀ - 1)
          (by dsimp only; omega) (by dsimp only; omega)
        exact this
      have hK' : htN ρ T.lam a (y₀ - 1) = K := by
        unfold htN
        have e3 := T.label.north a (y₀ - 1) hedge
        rw [show y₀ - 1 + 1 = y₀ by omega, hla] at e3
        rw [← nodeOf_vz (T.lam (a, y₀ - 1)) 1, ← e3]
        exact hKwall _ hnd
      obtain ⟨y', hy1, hy2, hT1, _, _⟩ := h.side hedge hK'
      have e := tiling_eq_of_covers T.tiling hT1 hta (c := (a, y₀ - 1))
        (by unfold Covers InRect; dsimp only; omega)
        (by unfold Covers InRect; dsimp only; omega)
      have e6 : r = m := congrArg Prod.fst e
      have hmr' := hmr
      unfold Nat.Coprime at hmr'
      rw [e6, Nat.gcd_self] at hmr'
      omega
    have : a = A + (i : Int) * m := by
      apply Classical.byContradiction
      intro hne
      have hd : (m : Int) ∣ a - (A + (i : Int) * m) := by
        have := Int.dvd_sub hdl (Int.dvd_mul_left (i : Int) (m : Int))
        rwa [show a - A - (i : Int) * m = a - (A + (i : Int) * m) by omega] at this
      exact not_dvd_of_abs_lt (by omega) (by omega) (by omega) hd
    rw [← this]
    exact hta

end MaxCtx

/-! ### Exchanging a row of copies of `R` and a block -/

/-- The labels of the rectangle in which a row of copies of `R` and the block above it are
exchanged, from the lower left corner with label `g₀`: `g₀ H^i V^j` in the lower part
(`j ≤ s`, the copies of `T`) and `g₀ V^(j - s) H^i` in the upper part (the copies of `R`). -/
def exLab {m s : Nat} (g₀ : FP m s) (i j : Int) : FP m s :=
  if j ≤ s then (g₀.hz i).vz j else (g₀.vz (j - s)).hz i

theorem exLab_low {m s : Nat} {g₀ : FP m s} {i j : Int} (h : j ≤ s) :
    exLab g₀ i j = (g₀.hz i).vz j := by
  unfold exLab; rw [ite_eq_left h]

theorem exLab_high {m s : Nat} {g₀ : FP m s} {i j : Int} (h : (s : Int) < j) :
    exLab g₀ i j = (g₀.vz (j - s)).hz i := by
  unfold exLab; rw [ite_eq_right (by omega)]

theorem exLab_s {m s : Nat} (g₀ : FP m s) (i : Int) : exLab g₀ i s = g₀.hz i := by
  rw [exLab_low (Int.le_refl _), FP.vz_self]

namespace LabTiling

variable {m n r s : Nat} {D : Cell → Prop} {ρ : Bool} {T : LabTiling m n r s D}

/-- **No row of copies of `R` below a block in a minimal labeled tiling.** If a block at `(A, y₀)`
has a low left end and lies on the `r` copies of `R` at `(A + i m, y₀ - n)`, then exchanging the
row and the block (the copies of `T` move down by `n`, the copies of `R` up by `s`) gives a
labeled tiling with the same labels at the boundary points, whose primary sum is not larger
(the vertical sides of the copies of `R` keep their node, the new horizontal node of the copies
of `T` is adjacent to it and at most as high as the old one), and whose secondary sum is smaller
if the primary sums are equal. So a minimal labeled tiling has no such configuration. -/
theorem IsMin.not_rows_below {B : Int} (hmin : T.IsMin ρ B)
    (hlb : ∀ c, D c → B ≤ c.1 ∧ B ≤ c.2) (hg : IsGenPair m n r s) {A y₀ : Int}
    (hB : HasBlock m r s T.placed A y₀) (hlow : IsLow ρ true (T.lam (A, y₀)))
    (hR : ∀ i : Nat, i < r → (m, n, (A + (i : Int) * m, y₀ - n)) ∈ T.placed) : False := by
  obtain ⟨hm, hn, hr, hs, hmr, _⟩ := hg
  have hmr' : m ≠ r := by
    intro e; unfold Nat.Coprime at hmr; rw [e, Nat.gcd_self] at hmr; omega
  have hW : ((m * r : Nat) : Int) = (m : Int) * r := Int.natCast_mul m r
  have hW' : ((r * m : Nat) : Int) = (m : Int) * r := by rw [Int.natCast_mul, Int.mul_comm]
  have hW0 := mul_nonneg' m r
  obtain ⟨g₀, hg₀⟩ : ∃ g, T.lam (A, y₀ - n) = g := ⟨_, rfl⟩
  have hR0 := hR 0 (by omega)
  rw [show A + ((0 : Nat) : Int) * m = A by omega] at hR0
  have hB0 := hB 0 (by omega)
  rw [show A + ((0 : Nat) : Int) * r = A by omega] at hB0
  have hRl := hR (r - 1) (by omega)
  have eRl : A + ((r - 1 : Nat) : Int) * m + m = A + (m : Int) * r := by
    have := Int.natCast_add (r - 1) 1
    rw [show r - 1 + 1 = r by omega] at this
    rw [Int.mul_comm (m : Int), this, Int.add_mul, Int.natCast_one, Int.one_mul]; omega
  have hBl := hB (m - 1) (by omega)
  have eBl : A + ((m - 1 : Nat) : Int) * r + r = A + (m : Int) * r := by
    have := Int.natCast_add (m - 1) 1
    rw [show m - 1 + 1 = m by omega] at this
    rw [this, Int.add_mul, Int.natCast_one, Int.one_mul]; omega
  have hcellB : B ≤ y₀ - n := (hlb (A, y₀ - n) (tiling_mem T.tiling hR0 (c := (A, y₀ - n))
    (by unfold Covers InRect; dsimp only; omega))).2
  -- the labels on the perimeter of the rectangle
  have hRbot : ∀ x, A ≤ x → x ≤ A + (m : Int) * r → T.lam (x, y₀ - n) = g₀.hz (x - A) := by
    rw [← hg₀]
    exact T.label.hrun (fun x' h1 h2 => by
      obtain ⟨i, hi, h3, h4⟩ := block_index (m := r) (r := m) (by omega) (A := A) (x := x') h1
        (by rw [Int.mul_comm (r : Int)]; omega)
      exact tEdgeE_bottom T.tiling (hR i hi) (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega))
  have hleft : ∀ y, y₀ - n ≤ y → y ≤ y₀ + s → T.lam (A, y) = g₀.vz (y - (y₀ - n)) := by
    rw [← hg₀]
    exact T.label.vrun (fun y' h1 h2 => by
      by_cases hy : y' < y₀
      · exact tEdgeN_left T.tiling hR0 (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; omega)
      · exact tEdgeN_left T.tiling hB0 (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; omega))
  have hright : ∀ y, y₀ - n ≤ y → y ≤ y₀ + s →
      T.lam (A + (m : Int) * r, y) = g₀.vz (y - (y₀ - n)) := by
    have hbase : T.lam (A + (m : Int) * r, y₀ - n) = g₀ := by
      rw [hRbot _ (by omega) (Int.le_refl _), show A + (m : Int) * r - A = (m : Int) * r by omega,
        FP.hz_of_dvd _ (Int.dvd_mul_right _ _)]
    rw [← hbase]
    exact T.label.vrun (fun y' h1 h2 => by
      by_cases hy : y' < y₀
      · have := tEdgeN_right T.tiling hRl (by dsimp only; omega) (y := y') (by dsimp only; omega)
          (by dsimp only; omega)
        dsimp only at this; rw [eRl] at this; exact this
      · have := tEdgeN_right T.tiling hBl (by dsimp only; omega) (y := y') (by dsimp only; omega)
          (by dsimp only; omega)
        dsimp only at this; rw [eBl] at this; exact this)
  have hgA : T.lam (A, y₀) = g₀.vz n := by
    rw [hleft y₀ (by omega) (by omega), show y₀ - (y₀ - (n : Int)) = n by omega]
  have htop : ∀ x, A ≤ x → x ≤ A + (m : Int) * r → T.lam (x, y₀ + s) = (g₀.vz n).hz (x - A) := by
    intro x h1 h2
    rw [T.block_top (by omega) (by omega) (by omega) hB x h1 h2, hgA]
  -- the old and the new tiles of the rectangle
  have hmemR := fun u => mem_grid (a := m) (b := n) (k := r) (l := 1) (by omega) (by omega)
    (x₀ := A) (y₀ := y₀ - n) u
  have hmemT := fun u => mem_grid (a := r) (b := s) (k := m) (l := 1) (by omega) (by omega)
    (x₀ := A) (y₀ := y₀) u
  have hmemT' := fun u => mem_grid (a := r) (b := s) (k := m) (l := 1) (by omega) (by omega)
    (x₀ := A) (y₀ := y₀ - n) u
  have hmemR' := fun u => mem_grid (a := m) (b := n) (k := r) (l := 1) (by omega) (by omega)
    (x₀ := A) (y₀ := y₀ - n + s) u
  have hold : ∀ u, u ∈ bricksOf m n (r * m, 1 * n, (A, y₀ - n)) ++
      bricksOf r s (m * r, 1 * s, (A, y₀)) →
      u ∈ T.placed ∧ ∀ d, Covers u d → InRect (m * r) (n + s) (A, y₀ - n) d := by
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨i, j, hi, hj, rfl⟩ := (hmemR u).mp hu
      have hx := mul_succ_le (a := m) hi
      rw [Int.mul_comm (r : Int)] at hx
      have hx0 := mul_nonneg' i m
      refine ⟨by rw [show y₀ - (n : Int) + (j : Int) * n = y₀ - n by
        rw [show j = 0 by omega]; omega]; exact hR i hi, fun d hd => ?_⟩
      unfold Covers at hd; unfold InRect at hd ⊢; dsimp only at hd ⊢
      rw [hW]
      have : (j : Int) * n = 0 := by rw [show j = 0 by omega]; omega
      omega
    · obtain ⟨k, j, hk, hj, rfl⟩ := (hmemT u).mp hu
      have hx := mul_succ_le (a := r) hk
      have hx0 := mul_nonneg' k r
      have hj0 : (j : Int) * s = 0 := by rw [show j = 0 by omega]; omega
      refine ⟨by rw [hj0, Int.add_zero]; exact hB k hk, fun d hd => ?_⟩
      unfold Covers at hd; unfold InRect at hd ⊢; dsimp only at hd ⊢
      rw [hW]
      omega
  have hcov : ∀ c, InRect (m * r) (n + s) (A, y₀ - n) c → ∃ u, u ∈
      bricksOf m n (r * m, 1 * n, (A, y₀ - n)) ++ bricksOf r s (m * r, 1 * s, (A, y₀)) ∧
      Covers u c := by
    intro c hc
    unfold InRect at hc; dsimp only at hc
    rw [hW] at hc
    by_cases hy : c.2 < y₀
    · obtain ⟨u, hu, huc⟩ := ((grid_tiling (k := r) (l := 1) (a := m) (b := n) (by omega)
        (by omega) A (y₀ - n)).2.2 c).mp (by unfold InRect; dsimp only; rw [hW']; omega)
      exact ⟨u, List.mem_append_left _ hu, huc⟩
    · obtain ⟨u, hu, huc⟩ := ((grid_tiling (k := m) (l := 1) (a := r) (b := s) (by omega)
        (by omega) A y₀).2.2 c).mp (by unfold InRect; dsimp only; rw [hW]; omega)
      exact ⟨u, List.mem_append_right _ hu, huc⟩
  have hnd : (bricksOf m n (r * m, 1 * n, (A, y₀ - n)) ++
      bricksOf r s (m * r, 1 * s, (A, y₀))).Nodup := by
    refine List.nodup_append.mpr ⟨grid_nodup (by omega) (by omega) _ _,
      grid_nodup (by omega) (by omega) _ _, fun a ha b hb e => ?_⟩
    obtain ⟨i, j, _, _, rfl⟩ := (hmemR a).mp ha
    obtain ⟨k, l, _, _, rfl⟩ := (hmemT b).mp hb
    exact hmr' (congrArg Prod.fst e)
  have hsize : ∀ z, z ∈ ([(r, s)] : List (Nat × Nat)) → z ∈ genSizes m n r s := by
    intro z hz; rw [List.mem_singleton.mp hz]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hsize' : ∀ z, z ∈ ([(m, n)] : List (Nat × Nat)) → z ∈ genSizes m n r s := by
    intro z hz; rw [List.mem_singleton.mp hz]; exact List.mem_cons_self
  have hnew : IsRectTiling (genSizes m n r s) (InRect (m * r) (n + s) (A, y₀ - n))
      (bricksOf r s (m * r, 1 * s, (A, y₀ - n)) ++ bricksOf m n (r * m, 1 * n, (A, y₀ - n + s))) :=
    tiling_append (tiling_mono_sizes (grid_tiling (by omega) (by omega) _ _) hsize)
      (tiling_mono_sizes (grid_tiling (by omega) (by omega) _ _) hsize')
      (fun c h1 h2 => by
        unfold InRect at h1 h2; dsimp only at h1 h2; omega)
      (fun c => by
        unfold InRect; dsimp only; rw [hW, hW']
        constructor
        · intro h; by_cases hy : c.2 < y₀ - n + s
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        · rintro (h | h) <;> omega)
  -- the prescribed labels
  have hper : ∀ i j : Int, 0 ≤ i → i ≤ ((m * r : Nat) : Int) → 0 ≤ j → j ≤ ((n + s : Nat) : Int) →
      (i = 0 ∨ i = ((m * r : Nat) : Int) ∨ j = 0 ∨ j = ((n + s : Nat) : Int)) →
      T.lam (A + i, y₀ - n + j) = exLab g₀ i j := by
    intro i j h1 h2 h3 h4 h5
    rw [hW] at h2 h5
    rcases h5 with rfl | rfl | rfl | h5
    · rw [Int.add_zero, hleft _ (by omega) (by omega), show y₀ - n + j - (y₀ - n) = j by omega]
      by_cases hj : j ≤ s
      · rw [exLab_low hj, FP.hz_zero]
      · rw [exLab_high (by omega), FP.hz_zero, FP.vz_eq_vz_iff (by omega)]
        exact ⟨-1, by omega⟩
    · rw [hright _ (by omega) (by omega), show y₀ - n + j - (y₀ - n) = j by omega]
      by_cases hj : j ≤ s
      · rw [exLab_low hj, FP.hz_of_dvd _ (Int.dvd_mul_right _ _)]
      · rw [exLab_high (by omega), FP.hz_of_dvd _ (Int.dvd_mul_right _ _),
          FP.vz_eq_vz_iff (by omega)]
        exact ⟨-1, by omega⟩
    · rw [Int.add_zero, hRbot _ (by omega) (by omega), exLab_low (by omega), FP.vz_zero,
        show A + i - A = i by omega]
    · rw [show y₀ - n + j = y₀ + s by omega, htop _ (by omega) (by omega),
        exLab_high (by omega), show A + i - A = i by omega, show j - s = (n : Int) by omega]
  have hL1 : ∀ i j : Int, 0 ≤ i → i < ((m * r : Nat) : Int) → 0 ≤ j → j ≤ ((n + s : Nat) : Int) →
      ¬ SameTile (bricksOf r s (m * r, 1 * s, (A, y₀ - n)) ++
        bricksOf m n (r * m, 1 * n, (A, y₀ - n + s))) (A + i, y₀ - n + j) (A + i, y₀ - n + j - 1) →
      exLab g₀ (i + 1) j = (exLab g₀ i j).hz 1 := by
    intro i j h1 h2 h3 h4 hns
    rw [hW] at h2
    by_cases hj0 : j = 0
    · rw [hj0, exLab_low (by omega), exLab_low (by omega), FP.vz_zero, FP.vz_zero, FP.hz_add]
    · by_cases hjs : j = s
      · rw [hjs, exLab_s, exLab_s, FP.hz_add]
      · by_cases hjh : (s : Int) < j
        · rw [exLab_high hjh, exLab_high hjh, FP.hz_add]
        · exfalso
          apply hns
          obtain ⟨k, hk, h5, h6⟩ := block_index (m := m) (r := r) (by omega) (A := A)
            (x := A + i) (by omega) (by omega)
          refine ⟨(r, s, (A + (k : Int) * r, y₀ - n + ((0 : Nat) : Int) * s)),
            List.mem_append_left _ ((hmemT' _).mpr ⟨k, 0, hk, by omega, rfl⟩), ?_, ?_⟩ <;>
          (unfold InRect; dsimp only; omega)
  have hL2 : ∀ i j : Int, 0 ≤ i → i ≤ ((m * r : Nat) : Int) → 0 ≤ j → j < ((n + s : Nat) : Int) →
      ¬ SameTile (bricksOf r s (m * r, 1 * s, (A, y₀ - n)) ++
        bricksOf m n (r * m, 1 * n, (A, y₀ - n + s))) (A + i, y₀ - n + j) (A + i - 1, y₀ - n + j) →
      exLab g₀ i (j + 1) = (exLab g₀ i j).vz 1 := by
    intro i j h1 h2 h3 h4 hns
    rw [hW] at h2
    by_cases hjs : j < s
    · rw [exLab_low (by omega), exLab_low (by omega), FP.vz_add]
    · by_cases hmi : (m : Int) ∣ i
      · rw [exLab_high (by omega), FP.hz_of_dvd _ hmi]
        by_cases hj : j = s
        · rw [hj, exLab_s, FP.hz_of_dvd _ hmi, show (s : Int) + 1 - s = 1 by omega]
        · rw [exLab_high (by omega), FP.hz_of_dvd _ hmi, FP.vz_add,
            show j - s + 1 = j + 1 - s by omega]
      · exfalso
        apply hns
        have hi0 : i ≠ 0 := by intro e; rw [e] at hmi; exact hmi (Int.dvd_zero _)
        obtain ⟨k, hk, h5, h6⟩ := block_index (m := r) (r := m) (by omega) (A := A)
          (x := A + i - 1) (by omega) (by rw [Int.mul_comm (r : Int)]; omega)
        have h7 : A + i < A + (k : Int) * m + m := by
          apply Classical.byContradiction
          intro hc
          apply hmi
          rw [show i = (k : Int) * m + m by omega]
          exact Int.dvd_add (Int.dvd_mul_left _ _) (Int.dvd_refl _)
        refine ⟨(m, n, (A + (k : Int) * m, y₀ - n + s + ((0 : Nat) : Int) * n)),
          List.mem_append_right _ ((hmemR' _).mpr ⟨k, 0, hk, by omega, rfl⟩), ?_, ?_⟩ <;>
        (unfold InRect; dsimp only; omega)
  -- the exchange
  obtain ⟨T', hlam', hbd, hprim, hsec⟩ := T.exchange (by omega) (by omega) (by omega) (by omega)
    hold hcov hnd hnew (exLab g₀) hper hL1 hL2 ρ B
  have hclosed : ∀ i j : Int, 0 ≤ i → i ≤ (m : Int) * r → 0 ≤ j → j ≤ (n : Int) + s →
      T'.lam (A + i, y₀ - n + j) = exLab g₀ i j := by
    intro i j h1 h2 h3 h4
    rw [hlam']
    by_cases hin : A < A + i ∧ A + i < A + ((m * r : Nat) : Int) ∧ y₀ - n < y₀ - n + j ∧
        y₀ - n + j < y₀ - n + ((n + s : Nat) : Int)
    · rw [ite_eq_left hin, show A + i - A = i by omega, show y₀ - n + j - (y₀ - n) = j by omega]
    · rw [ite_eq_right hin]
      apply hper i j h1 (by rw [hW]; omega) h3 (by omega)
      rw [hW] at hin ⊢
      omega
  -- the levels of the old and the new tiles
  obtain ⟨hV, hVe⟩ : ∃ v, height ρ (nodeOf false g₀) = v := ⟨_, rfl⟩
  obtain ⟨hT0, hT0e⟩ : ∃ v, height ρ (nodeOf true g₀) = v := ⟨_, rfl⟩
  have hC0 : height ρ (nodeOf true (g₀.vz n)) = hV + 1 := by
    have := hlow
    unfold IsLow at this
    rw [hgA] at this
    have e : height ρ (nodeOf false (g₀.vz n)) + 1 = height ρ (nodeOf true (g₀.vz n)) := this
    rw [nodeOf_vz, hVe] at e
    omega
  have hT0le : hT0 ≤ hV + 1 := by
    rcases height_adj ρ false g₀ with h' | h'
    · have e : height ρ (nodeOf true g₀) = height ρ (nodeOf false g₀) + 1 := h'
      omega
    · unfold IsLow at h'
      have e : height ρ (nodeOf true g₀) + 1 = height ρ (nodeOf false g₀) := h'
      omega
  have hlevR : ∀ i : Nat, i < r →
      primTerm ρ T.lam (m, n, (A + (i : Int) * m, y₀ - n + ((0 : Nat) : Int) * n)) =
      m * n * hV := by
    intro i hi
    have hx := mul_succ_le (a := m) hi
    rw [Int.mul_comm (r : Int)] at hx
    have hx0 := mul_nonneg' i m
    unfold primTerm level
    dsimp only
    rw [ite_eq_left rfl, show y₀ - (n : Int) + ((0 : Nat) : Int) * n = y₀ - n by omega,
      hRbot _ (by omega) (by omega), show A + (i : Int) * m - A = (i : Int) * m by omega,
      FP.hz_of_dvd _ (Int.dvd_mul_left _ _), hVe]
  have hlevT : ∀ k : Nat, k < m →
      primTerm ρ T.lam (r, s, (A + (k : Int) * r, y₀ + ((0 : Nat) : Int) * s)) =
      r * s * (hV + 1) := by
    intro k hk
    have hx := mul_succ_le (a := r) hk
    have hx0 := mul_nonneg' k r
    unfold primTerm level
    dsimp only
    rw [ite_eq_right (Ne.symm hmr'), show y₀ + ((0 : Nat) : Int) * s = y₀ by omega,
      T.block_bottom (by omega) (by omega) hB _ (by omega) (by omega), hgA, nodeOf_hz, hC0]
  have hlevT' : ∀ k : Nat, k < m →
      primTerm ρ T'.lam (r, s, (A + (k : Int) * r, y₀ - n + ((0 : Nat) : Int) * s)) =
        r * s * hT0 := by
    intro k hk
    have hx := mul_succ_le (a := r) hk
    have hx0 := mul_nonneg' k r
    unfold primTerm level
    dsimp only
    rw [ite_eq_right (Ne.symm hmr'),
      show y₀ - (n : Int) + ((0 : Nat) : Int) * s = y₀ - n + 0 by omega,
      hclosed _ _ (by omega) (by omega) (by omega) (by omega), exLab_low (by omega), FP.vz_zero,
      nodeOf_hz, hT0e]
  have hlevR' : ∀ i : Nat, i < r →
      primTerm ρ T'.lam (m, n, (A + (i : Int) * m, y₀ - n + s + ((0 : Nat) : Int) * n)) =
        m * n * hV := by
    intro i hi
    have hx := mul_succ_le (a := m) hi
    rw [Int.mul_comm (r : Int)] at hx
    have hx0 := mul_nonneg' i m
    unfold primTerm level
    dsimp only
    rw [ite_eq_left rfl, show y₀ - (n : Int) + s + ((0 : Nat) : Int) * n = y₀ - n + s by omega,
      hclosed _ _ (by omega) (by omega) (by omega) (by omega), exLab_s,
      FP.hz_of_dvd _ (Int.dvd_mul_left _ _), hVe]
  have hold_prim : lsum (primTerm ρ T.lam) (bricksOf m n (r * m, 1 * n, (A, y₀ - n)) ++
      bricksOf r s (m * r, 1 * s, (A, y₀))) = r * (m * n * hV) + m * (r * s * (hV + 1)) := by
    rw [lsum_append, lsum_grid (by omega) (by omega), lsum_grid (by omega) (by omega),
      ← rsum_const r (m * n * hV), ← rsum_const m (r * s * (hV + 1))]
    congr 1
    · exact rsum_congr (fun i hi => by rw [rsum_one]; exact hlevR i hi)
    · exact rsum_congr (fun k hk => by rw [rsum_one]; exact hlevT k hk)
  have hnew_prim : lsum (primTerm ρ T'.lam) (bricksOf r s (m * r, 1 * s, (A, y₀ - n)) ++
      bricksOf m n (r * m, 1 * n, (A, y₀ - n + s))) = m * (r * s * hT0) + r * (m * n * hV) := by
    rw [lsum_append, lsum_grid (by omega) (by omega), lsum_grid (by omega) (by omega),
      ← rsum_const m (r * s * hT0), ← rsum_const r (m * n * hV)]
    congr 1
    · exact rsum_congr (fun k hk => by rw [rsum_one]; exact hlevT' k hk)
    · exact rsum_congr (fun i hi => by rw [rsum_one]; exact hlevR' i hi)
  have hle : m * (r * s * hT0) ≤ m * (r * s * (hV + 1)) :=
    Nat.mul_le_mul_left m (Nat.mul_le_mul_left (r * s) hT0le)
  rw [hold_prim, hnew_prim] at hprim
  -- the secondary sums
  have hsecT : ∀ k : Nat, k < m →
      secTerm m B (r, s, (A + (k : Int) * r, y₀ + ((0 : Nat) : Int) * s)) =
        secTerm m B (r, s, (A + (k : Int) * r, y₀ - n + ((0 : Nat) : Int) * s)) + n := by
    intro k _
    unfold secTerm
    dsimp only
    rw [ite_eq_right (Ne.symm hmr'), ite_eq_right (Ne.symm hmr')]
    omega
  have hsecR : ∀ i : Nat, i < r →
      secTerm m B (m, n, (A + (i : Int) * m, y₀ - n + ((0 : Nat) : Int) * n)) =
        secTerm m B (m, n, (A + (i : Int) * m, y₀ - n + s + ((0 : Nat) : Int) * n)) := by
    intro i _
    unfold secTerm
    dsimp only
    rw [ite_eq_left rfl, ite_eq_left rfl]
  have hsec_old : lsum (secTerm m B) (bricksOf m n (r * m, 1 * n, (A, y₀ - n)) ++
      bricksOf r s (m * r, 1 * s, (A, y₀))) = lsum (secTerm m B)
      (bricksOf r s (m * r, 1 * s, (A, y₀ - n)) ++ bricksOf m n (r * m, 1 * n, (A, y₀ - n + s))) +
      m * n := by
    rw [lsum_append, lsum_append, lsum_grid (by omega) (by omega), lsum_grid (by omega) (by omega),
      lsum_grid (by omega) (by omega), lsum_grid (by omega) (by omega)]
    have e1 : rsum r (fun i => rsum 1 (fun j => secTerm m B
        (m, n, (A + (i : Int) * m, y₀ - n + (j : Int) * n)))) =
        rsum r (fun i => rsum 1 (fun j => secTerm m B
        (m, n, (A + (i : Int) * m, y₀ - n + s + (j : Int) * n)))) :=
      rsum_congr (fun i hi => by rw [rsum_one, rsum_one]; exact hsecR i hi)
    have e2 : rsum m (fun k => rsum 1 (fun j => secTerm m B
        (r, s, (A + (k : Int) * r, y₀ + (j : Int) * s)))) =
        rsum m (fun k => rsum 1 (fun j => secTerm m B
        (r, s, (A + (k : Int) * r, y₀ - n + (j : Int) * s))) + n) :=
      rsum_congr (fun k hk => by rw [rsum_one, rsum_one]; exact hsecT k hk)
    have e3 : rsum m (fun k => rsum 1 (fun j => secTerm m B
        (r, s, (A + (k : Int) * r, y₀ - n + (j : Int) * s))) + n) =
        rsum m (fun k => rsum 1 (fun j => secTerm m B
        (r, s, (A + (k : Int) * r, y₀ - n + (j : Int) * s)))) + m * n :=
      rsum_add_const m n _
    rw [e1, e2, e3]
    omega
  rw [hsec_old] at hsec
  apply hmin.not_lt T' hbd
  by_cases hlt : T'.prim ρ < T.prim ρ
  · exact Or.inl hlt
  · right
    refine ⟨by omega, ?_⟩
    have : 0 < m * n := Nat.mul_pos (by omega) (by omega)
    omega

end LabTiling

end Tiling.Rect2
