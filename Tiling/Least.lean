module

public import Tiling.Thresholds
public import Tiling.Rect3.Final
public import Tiling.Rect2.AtMostTwo
public import Tiling.Wang4.AtMostFour

/-!
# The thresholds are sharp

Unless P = NP, three rectangles, five Wang tiles and two colors are the least numbers for which
the tiling problem of simply connected regions is NP-complete; and if P ≠ NP, every set of Wang
tiles with an NP-hard tiling problem shows two different colors on each of the four sides. The
hardness results for the five Wang tiles and for the three rectangles, and the algorithms for at
most two rectangles, at most four Wang tiles and a constant side, give the hypotheses of
`leastPossible_of`.
-/

@[expose] public section

namespace Tiling

open Complexity

/-- **The thresholds are sharp.** Unless P = NP, three rectangles, five Wang tiles and two
colors are the least numbers for which the tiling problem is NP-complete; and if P ≠ NP, every
set of Wang tiles with an NP-hard tiling problem shows two different colors on each of the four
sides. -/
theorem leastPossible :
    ((¬ PEqualsNP ↔ LeastRectangles 3) ∧ (¬ PEqualsNP ↔ LeastWangTiles 5) ∧
      (¬ PEqualsNP ↔ LeastColors 2)) ∧
    (¬ PEqualsNP → ∀ T : List WangTile, NPHard (WangTiling T) →
      ∀ d : Side, ∃ t ∈ T, ∃ t' ∈ T, t.color d ≠ t'.color d) :=
  leastPossible_of threeRectangles_np_complete rectTiling_inP_of_length_le_two
    wangTiling_inP_of_length_le_four wangTiling_inP_of_constant_side

end Tiling
