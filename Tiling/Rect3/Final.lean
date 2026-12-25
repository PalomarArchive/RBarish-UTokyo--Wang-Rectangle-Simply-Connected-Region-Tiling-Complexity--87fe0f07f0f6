module

public import Tiling.Rect3.EmitHard
public import Tiling.Rect3.FollowSound
public import Tiling.Rect3.CompleteTiling
public import Tiling.Rect3.ShapeRegion

/-!
# Tiling with the three rectangles is NP-complete

The region of the plan of the swept program of a fitting addressed program is a region
(`Rect3.region_isRegion`); it has a tiling by the rectangles `97 × 3`, `98 × 2938` and
`122 × 148` exactly if the swept program is feasible (`Rect3.soundness`, `Rect3.completeness`).
Together with the polynomial-time computation of the word of the region of the swept program of
an occurrence table (`Rect3.threeRectangles_reduction`), this makes the tiling problem for the
three rectangles NP-hard, and with membership in NP it is NP-complete.
-/

@[expose] public section

namespace Tiling

open Complexity

/-- **The tiling problem for the three rectangles `97 × 3`, `98 × 2938` and `122 × 148` is
NP-hard.** -/
theorem threeRectangles_np_hard : NPHard (RectTiling threeRectangles) :=
  Rect3.threeRectangles_np_hard_of Rect3.soundness Rect3.completeness Rect3.region_isRegion

/-- **The tiling problem for the three rectangles `97 × 3`, `98 × 2938` and `122 × 148` is
NP-complete.** -/
theorem threeRectangles_np_complete : NPComplete (RectTiling threeRectangles) :=
  ⟨threeRectangles_inNP, threeRectangles_np_hard⟩

end Tiling
