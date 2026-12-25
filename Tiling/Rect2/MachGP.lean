module

public import Tiling.Rect2.MachGCoreC
public import Tiling.Rect2.MachGSearchComplete

/-!
# Tilings by two rectangles in the general case, in polynomial time

For two rectangles `R = m × n` and `T = r × s` with all sides at least `2`, coprime widths and
coprime heights, tileability of an input whose set of cells has a connected complement is
decided in polynomial time (`genInP`). The machine iterates rounds on the components of the
remaining cells; every round is a step or a rejection of the procedure in the normal position of
the frame of its chosen edge (`frameCore_of_found`), given the completeness of the layered search
(`foundOK_holds`).
-/

@[expose] public section

namespace Tiling.Rect2

/-- **The general case of two rectangles in polynomial time**: for all sizes with sides at least
`2`, coprime widths and coprime heights, tileability by the two rectangles is decided in
polynomial time on the inputs whose set of cells has a connected complement. -/
theorem genInP : GenInP := genInP_of_found foundOK_holds

end Tiling.Rect2
