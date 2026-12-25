module

public import Tiling.Wang4.HtPotP
import Lean.Elab.Tactic.Omega

/-!
# Three palettes decided by integer functions on the corners

The tiling problems of the palettes `{0, 3, 5, 12}`, `{1, 2, 4, 13}` and `{1, 2, 4, 8}` are in
P. For each palette, the colors of a tiling are read as differences of an integer function `H`
on the corners (`wangTiling_inP_of_reader`).

* `{0, 3, 5, 12}` is the set of binary words `nesw` with `n + w = e + s`, `n ≤ e` and
  `e + s ≤ 1`. With the corners `p₁, p₂, p₃, p₄` (north-west, north-east, south-east,
  south-west), the colors are `n = H p₂ - H p₁`, `e = H p₂ - H p₃`, `s = H p₃ - H p₄`,
  `w = H p₁ - H p₄`, and the two inequalities read `H p₃ ≤ H p₁` and `H p₂ - H p₄ ≤ 1`.
* `{1, 2, 4, 13}` is the set of binary words with `e + s + w = n + 1`, `n ≤ e` and
  `e + s ≤ 1`. In even columns the colors are read as for `{0, 3, 5, 12}` except
  `w = 1 + H p₄ - H p₁`; in odd columns they are `n = H p₁ - H p₂`, `e = 1 + H p₃ - H p₂`,
  `s = H p₄ - H p₃`, `w = H p₁ - H p₄`, and the inequalities read `H p₁ - H p₃ ≤ 1` and
  `H p₄ ≤ H p₂`.
* `{1, 2, 4, 8}` is the set of binary words with exactly one `1`. Writing the potential of the
  numbers `±(4k - 1)` on the edges (with the sign of the checkerboard) as `4 K + ρ`, where the
  residue `ρ` depends only on the parities of the point, the colors are differences of `K` plus
  offsets: on the horizontal edge from `(x, y)` they are `K (x + 1, y) - K (x, y) + 1`,
  `K (x + 1, y) - K (x, y)`, `1 - K (x + 1, y) + K (x, y)` and `K (x, y) - K (x + 1, y)` for the
  parities `(0, 0)`, `(1, 1)`, `(1, 0)` and `(0, 1)`; on the vertical edge from `(x, y)` they
  are `K (x, y) - K (x, y + 1)` for equal parities and `K (x, y + 1) - K (x, y)` otherwise.
  The four colors of a cell then add up to `1` for every function `K`.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo Tiling.Poly Complexity

/-! ## The palette `{0, 3, 5, 12}` -/

/-- The reader of `{0, 3, 5, 12}`: all signs positive, no offsets. -/
def reader0 : Reader where
  hs _ _ := true
  ho _ _ := 0
  vs _ _ := true
  vo _ _ := 0

/-- The extra conditions of `{0, 3, 5, 12}`: `H p₃ - H p₁ ≤ 0` and `H p₂ - H p₄ ≤ 1`. -/
def ex0 : Bool → Bool → List (Fin 4 × Fin 4 × Int) := fun _ _ => [(2, 0, 0), (1, 3, 1)]

theorem localSpec_0_3_5_12 : LocalSpec reader0 ex0 (paletteTiles [0, 3, 5, 12]) := by
  intro px py h hr
  have h1 := hr .north
  have h2 := hr .east
  have h3 := hr .south
  have h4 := hr .west
  simp only [lcol_north, lcol_east, lcol_south, lcol_west, reader0, ↓reduceIte] at h1 h2 h3 h4
  rw [mem_palette_0_3_5_12]
  simp only [ExOK, ex0, ltile, IsBinary, lcol_north, lcol_east, lcol_south, lcol_west, reader0,
    ↓reduceIte, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]
  omega

/-- **The palette `{0, 3, 5, 12}` is in P.** -/
theorem wangTiling_inP_palette_0_3_5_12 : InP (WangTiling (paletteTiles [0, 3, 5, 12])) :=
  wangTiling_inP_of_reader reader0 ex0 _ localSpec_0_3_5_12 (by unfold FlatSpec; decide)
    (fun _ => isBinary_of_mem_paletteTiles) (by unfold OffSpec; decide)

/-! ## The palette `{1, 2, 4, 13}` -/

/-- The reader of `{1, 2, 4, 13}`: horizontal edges positive in even columns and negative in
odd columns; vertical edges positive with offset `0` at odd `x` and negative with offset `1` at
even `x`. -/
def reader13 : Reader where
  hs px _ := !px
  ho _ _ := 0
  vs px _ := px
  vo px _ := if px then 0 else 1

/-- The extra conditions of `{1, 2, 4, 13}`: in even columns `H p₃ - H p₁ ≤ 0` and
`H p₂ - H p₄ ≤ 1`, in odd columns `H p₁ - H p₃ ≤ 1` and `H p₄ - H p₂ ≤ 0`. -/
def ex13 : Bool → Bool → List (Fin 4 × Fin 4 × Int) :=
  fun px _ => if px then [(0, 2, 1), (3, 1, 0)] else [(2, 0, 0), (1, 3, 1)]

theorem localSpec_1_2_4_13 : LocalSpec reader13 ex13 (paletteTiles [1, 2, 4, 13]) := by
  intro px py h hr
  have h1 := hr .north
  have h2 := hr .east
  have h3 := hr .south
  have h4 := hr .west
  rw [mem_palette_1_2_4_13]
  cases px <;>
  · simp only [lcol_north, lcol_east, lcol_south, lcol_west, reader13, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 h4
    simp only [ExOK, ex13, ltile, IsBinary, lcol_north, lcol_east, lcol_south, lcol_west,
      reader13, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]
    omega

/-- **The palette `{1, 2, 4, 13}` is in P.** -/
theorem wangTiling_inP_palette_1_2_4_13 : InP (WangTiling (paletteTiles [1, 2, 4, 13])) :=
  wangTiling_inP_of_reader reader13 ex13 _ localSpec_1_2_4_13 (by unfold FlatSpec; decide)
    (fun _ => isBinary_of_mem_paletteTiles) (by unfold OffSpec; decide)

/-! ## The palette `{1, 2, 4, 8}` -/

/-- The reader of `{1, 2, 4, 8}`: horizontal edges positive for equal parities and negative
otherwise, with offset `1` at even `y`; vertical edges positive for equal parities and negative
otherwise, without offsets. -/
def reader8 : Reader where
  hs px py := px == py
  ho _ py := if py then 0 else 1
  vs px py := px == py
  vo _ _ := 0

/-- `{1, 2, 4, 8}` has no extra conditions. -/
def ex8 : Bool → Bool → List (Fin 4 × Fin 4 × Int) := fun _ _ => []

theorem localSpec_1_2_4_8 : LocalSpec reader8 ex8 (paletteTiles [1, 2, 4, 8]) := by
  intro px py h hr
  have h1 := hr .north
  have h2 := hr .east
  have h3 := hr .south
  have h4 := hr .west
  rw [mem_palette_1_2_4_8]
  cases px <;> cases py <;>
  · simp only [lcol_north, lcol_east, lcol_south, lcol_west, reader8, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_beq,
      Bool.false_beq] at h1 h2 h3 h4
    simp only [ExOK, ex8, ltile, IsBinary, lcol_north, lcol_east, lcol_south, lcol_west,
      reader8, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true, Bool.true_beq, Bool.false_beq, List.not_mem_nil, false_imp_iff,
      imp_true_iff, true_iff]
    omega

/-- **The palette `{1, 2, 4, 8}` is in P.** -/
theorem wangTiling_inP_palette_1_2_4_8 : InP (WangTiling (paletteTiles [1, 2, 4, 8])) :=
  wangTiling_inP_of_reader reader8 ex8 _ localSpec_1_2_4_8 (by unfold FlatSpec; decide)
    (fun _ => isBinary_of_mem_paletteTiles) (by unfold OffSpec; decide)

end Tiling.Wang4
