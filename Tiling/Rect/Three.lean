module

public import Tiling.Rect.Member

/-!
# The three rectangles

The three rectangles `97 × 3`, `98 × 2938` and `122 × 148`, and membership in NP of their
tiling problem.
-/

@[expose] public section

namespace Tiling

open Complexity

/-- The tiling problem for the three rectangles is in NP. -/
theorem threeRectangles_inNP : InNP (RectTiling threeRectangles) :=
  rectTiling_inNP threeRectangles

end Tiling
