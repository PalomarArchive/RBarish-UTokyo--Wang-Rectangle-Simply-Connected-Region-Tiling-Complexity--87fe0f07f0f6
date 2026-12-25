module

public import Tiling.Wang4.HtFour
public import Tiling.Wang4.MsgWords
public import Tiling.Wang4.MsgAutP

/-!
# At most four Wang tiles

For every set of at most four Wang tiles, with any colors, the tiling problem for framed regions
is in P. Sets of at most three tiles, sets with two adjacent sides that separate the tiles, and
sets with a functional side are decided directly; every other set of four tiles is equivalent,
under a symmetry of the square and a renaming of colors, to one of 27 binary palettes. Of these,
ten are decided by 2-CNF formulas in the colors of a tile, two by 2-CNF formulas in the colors
of the horizontal edges, ten by messages of polynomial size along the tree of rows (or of
columns), one (`{0, 1, 7, 13}`) by messages that are layered automata of bounded width, and
four (`{1, 2, 4, 8}`, `{0, 3, 5, 12}`, `{1, 2, 4, 13}`, `{1, 2, 4, 9}`) by integer heights,
found as the largest solution of a system that is closed under maxima.
-/

@[expose] public section

namespace Tiling

open Complexity

/-- **For every set of at most four Wang tiles, the tiling problem for framed regions is in
P.** -/
theorem wangTiling_inP_of_length_le_four (T : List WangTile) (hT : T.length ≤ 4) :
    InP (WangTiling T) :=
  Wang4.wangTiling_inP_of_length_le_four_of_words Wang4.wangTiling_inP_of_mem_wordPalettes
    Wang4.wangTiling_inP_palette_0_1_7_13 T hT

/-- **If all tiles of a set of Wang tiles show the same color on one side, the tiling problem
for framed regions is in P.** -/
theorem wangTiling_inP_of_constant_side (T : List WangTile) (d : Side) (k : Nat)
    (h : ∀ t ∈ T, t.color d = k) : InP (WangTiling T) :=
  Wang4.wangTiling_inP_of_constant_side T d k h

end Tiling
