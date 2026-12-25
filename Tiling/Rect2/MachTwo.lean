module

public import Tiling.Rect2.MachBarP

/-!
# At most two rectangles in polynomial time, given the general case

The tiling problem for a list of at most two rectangles is in P if the general case (two
rectangles with all four sides at least two, coprime widths and coprime heights) is
decided in polynomial time under the promise that the complement of the set of cells is
connected (`GenInP`). All other cases have polynomial-time machines: sizes with a side of
length zero, one rectangle (the machine of anchors), the reduction by common factors to
coprime sides, the unit square, two rectangles of height one or of width one (rows and
columns), and a bar with a second rectangle (`barInP`, by rounds that remove short rows and
selected tiles).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity

/-- **The tiling problem for at most two rectangles is in P**, given a polynomial-time
decision of the general case under the promise that the complement of the set of cells is
connected. -/
theorem rectTiling_inP_of_length_le_two_of_gen (hgen : GenInP) (sizes : List (Nat × Nat))
    (h : sizes.length ≤ 2) : InP (RectTiling sizes) :=
  rectTiling_inP_of_length_le_two_of_gen_bar hgen barInP sizes h

end Tiling.Rect2
