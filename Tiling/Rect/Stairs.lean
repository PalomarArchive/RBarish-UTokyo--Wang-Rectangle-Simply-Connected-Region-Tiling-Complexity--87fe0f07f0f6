module

public import Tiling.Rect.Search
import Lean.Elab.Tactic.Omega

/-!
# Small regions with unique tilings by `3 × 4` and `5 × 3`

The published proof of Rémila's theorem on two rectangles removes a horizontal stair of tiles
when certain labels on its edges are consistent with the labels on the boundary. The regions of
this file show that a stair can pass such tests and still be impossible to remove: each region
has exactly one tiling by the rectangles `3 × 4` and `5 × 3`, and a block of three rectangles
`5 × 3` that is not part of it leaves a remainder without any tiling. All facts are decided
exactly by the search of `Tiling.Rect.Search`, evaluated in the kernel.

The cells are given by their coordinates; a block `[a, b) × [c, d)` is the set of cells `(x, y)`
with `a ≤ x < b` and `c ≤ y < d`, and a placed rectangle `(w, h, p)` covers the block
`[p.1, p.1 + w) × [p.2, p.2 + h)`.
-/

@[expose] public section

namespace Tiling

/-- The sizes `3 × 4` and `5 × 3`. -/
def sizes34and53 : List (Nat × Nat) := [(3, 4), (5, 3)]

theorem sizes34and53_pos : ∀ s ∈ sizes34and53, 0 < s.1 ∧ 0 < s.2 := by decide

/-- The block `[a, b) × [c, d)` of cells, as a list. -/
def blockCells (a b c d : Int) : List Cell :=
  rectCells (b - a).toNat (d - c).toNat (a, c)

/-! ## A long row with a step -/

/-- The region `[1, 6) × [2, 5) ∪ [6, 21) × [1, 7)`, with `105` cells. -/
def stepRegion : List Cell := blockCells 1 6 2 5 ++ blockCells 6 21 1 7

/-- The unique tiling of the step region: seven rectangles `5 × 3`. -/
def stepTiling : List (Nat × Nat × Cell) :=
  [(5, 3, (6, 1)), (5, 3, (11, 1)), (5, 3, (16, 1)), (5, 3, (1, 2)), (5, 3, (6, 4)),
    (5, 3, (11, 4)), (5, 3, (16, 4))]

theorem stepRegion_nodup : stepRegion.Nodup := by decide +kernel

theorem stepRegion_length : stepRegion.length = 105 := by decide +kernel

theorem searchTilings_stepRegion :
    searchTilings sizes34and53 stepRegion.length stepRegion = [stepTiling] := by
  decide +kernel

/-- **The step region has exactly one tiling** by `3 × 4` and `5 × 3`, the tiling by seven
rectangles `5 × 3`. -/
theorem stepRegion_unique_tiling :
    IsRectTiling sizes34and53 (fun c => c ∈ stepRegion) stepTiling ∧
      ∀ l, IsRectTiling sizes34and53 (fun c => c ∈ stepRegion) l → ∀ t, t ∈ l ↔ t ∈ stepTiling :=
  tiling_unique_of_searchTilings _ sizes34and53_pos _ stepRegion_nodup _ searchTilings_stepRegion

/-- The block `[1, 16) × [2, 5)`, a horizontal stair of one block. -/
def stepBlock : List Cell := blockCells 1 16 2 5

/-- The block has exactly one tiling, by three rectangles `5 × 3`. -/
theorem stepBlock_unique_tiling :
    IsRectTiling sizes34and53 (fun c => c ∈ stepBlock) [(5, 3, (1, 2)), (5, 3, (6, 2)), (5, 3, (11, 2))] ∧
      ∀ l, IsRectTiling sizes34and53 (fun c => c ∈ stepBlock) l →
        ∀ t, t ∈ l ↔ t ∈ [(5, 3, (1, 2)), (5, 3, (6, 2)), (5, 3, (11, 2))] :=
  tiling_unique_of_searchTilings _ sizes34and53_pos _ (by decide +kernel) _ (by decide +kernel)

/-- The block lies in the step region. -/
theorem stepBlock_sub : ∀ c ∈ stepBlock, c ∈ stepRegion := by decide +kernel

/-- The step region without the block. -/
def stepRest : List Cell := stepRegion.filter (fun c => c ∉ stepBlock)

/-- After the block is removed, the cell `(6, 1)` lies in a strip of height one: neither
`(6, 0)` nor `(6, 2)` belongs to the rest. -/
theorem stepRest_strip : ((6 : Int), (1 : Int)) ∈ stepRest ∧ ((6 : Int), (0 : Int)) ∉ stepRest ∧
    ((6 : Int), (2 : Int)) ∉ stepRest := by decide +kernel

/-- **The rest has no tiling** by `3 × 4` and `5 × 3`, although the block has a tiling and
the step region has one. -/
theorem stepRest_no_tiling : ∀ l, ¬ IsRectTiling sizes34and53 (fun c => c ∈ stepRest) l :=
  no_tiling_of_searchTilings_nil _ sizes34and53_pos _ (by decide +kernel) (by decide +kernel)

/-! ## A row of rectangles `3 × 4` -/

/-- The region `[1, 7) × [2, 6) ∪ [7, 19) × [1, 5)`, with `72` cells. -/
def offsetRegion : List Cell := blockCells 1 7 2 6 ++ blockCells 7 19 1 5

/-- The unique tiling of the offset region: six rectangles `3 × 4`. -/
def offsetTiling : List (Nat × Nat × Cell) :=
  [(3, 4, (7, 1)), (3, 4, (10, 1)), (3, 4, (13, 1)), (3, 4, (16, 1)), (3, 4, (1, 2)),
    (3, 4, (4, 2))]

theorem offsetRegion_nodup : offsetRegion.Nodup := by decide +kernel

theorem offsetRegion_length : offsetRegion.length = 72 := by decide +kernel

/-- **The offset region has exactly one tiling** by `3 × 4` and `5 × 3`, the tiling by six
rectangles `3 × 4`. -/
theorem offsetRegion_unique_tiling :
    IsRectTiling sizes34and53 (fun c => c ∈ offsetRegion) offsetTiling ∧
      ∀ l, IsRectTiling sizes34and53 (fun c => c ∈ offsetRegion) l → ∀ t, t ∈ l ↔ t ∈ offsetTiling :=
  tiling_unique_of_searchTilings _ sizes34and53_pos _ offsetRegion_nodup _ (by decide +kernel)

/-- The block `[2, 17) × [2, 5)`. -/
def offsetBlock : List Cell := blockCells 2 17 2 5

/-- The block lies in the offset region and has exactly one tiling, by three rectangles
`5 × 3`. -/
theorem offsetBlock_facts : (∀ c ∈ offsetBlock, c ∈ offsetRegion) ∧
    searchTilings sizes34and53 offsetBlock.length offsetBlock =
      [[(5, 3, (2, 2)), (5, 3, (7, 2)), (5, 3, (12, 2))]] := by
  decide +kernel

/-- **The offset region without the block has no tiling.** -/
theorem offsetRest_no_tiling :
    ∀ l, ¬ IsRectTiling sizes34and53 (fun c => c ∈ offsetRegion.filter (fun c => c ∉ offsetBlock)) l :=
  no_tiling_of_searchTilings_nil _ sizes34and53_pos _ (by decide +kernel) (by decide +kernel)

/-! ## Two tilings that test paths -/

/-- The rectangle `3 × 4` on `[1, 4) × [2, 6)` and the rectangle `5 × 3` on `[4, 9) × [1, 4)`. -/
def pathPair : List (Nat × Nat × Cell) := [(3, 4, (1, 2)), (5, 3, (4, 1))]

/-- The unit edge from `(5, 2)` to `(6, 2)` lies inside the rectangle `5 × 3`: the two cells on
either side of it, `(5, 1)` and `(5, 2)`, both belong to this rectangle. -/
theorem pathPair_edge_inside : InRect 5 3 (4, 1) (5, 1) ∧ InRect 5 3 (4, 1) (5, 2) := by
  unfold InRect
  omega

/-- The region `[1, 4) × [2, 6) ∪ [1, 4) × [7, 11) ∪ [4, 14) × [1, 19)`. -/
def twoPathRegion : List Cell := blockCells 1 4 2 6 ++ blockCells 1 4 7 11 ++ blockCells 4 14 1 19

/-- Its tiling by two rectangles `3 × 4` and four rectangles `5 × 9`. -/
def twoPathTiling : List (Nat × Nat × Cell) :=
  [(5, 9, (4, 1)), (5, 9, (9, 1)), (3, 4, (1, 2)), (3, 4, (1, 7)), (5, 9, (4, 10)), (5, 9, (9, 10))]

/-- The region has exactly one tiling by `3 × 4` and `5 × 9`, by two rectangles `3 × 4` and four
rectangles `5 × 9`. -/
theorem twoPathRegion_unique_tiling :
    IsRectTiling [(3, 4), (5, 9)] (fun c => c ∈ twoPathRegion) twoPathTiling ∧
      ∀ l, IsRectTiling [(3, 4), (5, 9)] (fun c => c ∈ twoPathRegion) l →
        ∀ t, t ∈ l ↔ t ∈ twoPathTiling :=
  tiling_unique_of_searchTilings _ (by decide) _ (by decide +kernel) _ (by decide +kernel)

/-- Both horizontal parts of the path from `(3, 2)` east to `(9, 2)` and from `(9, 11)` west to
`(3, 11)` run through rectangles `5 × 9`: the unit edges from `(x, 2)` to `(x + 1, 2)` and from
`(x, 11)` to `(x + 1, 11)` for `4 ≤ x < 8` have a cell of the same rectangle on either side. -/
theorem twoPathRegion_paths_inside (x : Int) (hx : 4 ≤ x ∧ x < 8) :
    (InRect 5 9 (4, 1) (x, 1) ∧ InRect 5 9 (4, 1) (x, 2)) ∧
      (InRect 5 9 (4, 10) (x, 10) ∧ InRect 5 9 (4, 10) (x, 11)) := by
  unfold InRect
  omega

end Tiling
