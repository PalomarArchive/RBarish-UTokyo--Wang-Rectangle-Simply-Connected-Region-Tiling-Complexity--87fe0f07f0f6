module

public import Tiling.Rect2.MachTwo
public import Tiling.Rect2.MachGP

/-!
# At most two rectangles

For every set of at most two rectangles, the tiling problem for regions is in P. Pairs with a
common factor of the widths or of the heights are reduced to pairs without one; pairs with a
side of length one are decided by rows, by the unit square, or by the procedure for a bar and a
second rectangle; and pairs whose four sides are at least `2` are decided by the procedure that
removes, round by round, either a stair of blocks found by a layered search or a single
rectangle at a highest exterior edge (Rémila's theorem, with a self-contained proof). Each
procedure runs in polynomial time as a sequence of rounds of first-order rules.
-/

@[expose] public section

namespace Tiling

open Complexity

/-- **For every set of at most two rectangles, the tiling problem for regions is in P.** -/
theorem rectTiling_inP_of_length_le_two (sizes : List (Nat × Nat)) (h : sizes.length ≤ 2) :
    InP (RectTiling sizes) :=
  Rect2.rectTiling_inP_of_length_le_two_of_gen Rect2.genInP sizes h

end Tiling
