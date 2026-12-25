module

public import Tiling.Wang4.Main
public import Tiling.Wang4.HtPal
public import Tiling.Wang4.HtPal9
import Lean.Elab.Tactic.Omega

/-!
# At most four Wang tiles: the reduction to eleven palettes

The tiling problem of every set of at most four Wang tiles, with any colors, is in P if the
tiling problems of eleven binary palettes are in P: the four palettes in which the north sides
of a row of tiles show at most one `1`, the three palettes in which the east sides of a column
show at most one `1`, the three palettes in which the east sides of a column show a word
`0 … 0 1 … 1`, and the palette `{0, 1, 7, 13}`
(`wangTiling_inP_of_length_le_four_of_words`).

The other four of the fifteen open palettes are settled by heights: `{1, 2, 4, 8}`,
`{0, 3, 5, 12}` and `{1, 2, 4, 13}` by integer functions on the corners, and `{1, 2, 4, 9}` by
the heights of the rows.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Poly Complexity

/-- **At most four Wang tiles, given eleven palettes.** If the tiling problems of the ten
palettes described by words in rows and columns and of the palette `{0, 1, 7, 13}` are in P,
the tiling problem of every set of at most four Wang tiles, with any colors, is in P. -/
theorem wangTiling_inP_of_length_le_four_of_words
    (hwords : ∀ Q ∈ rowWordPalettes ++ columnOnePalettes ++ columnStepPalettes,
      InP (WangTiling (paletteTiles Q)))
    (h13 : InP (WangTiling (paletteTiles [0, 1, 7, 13])))
    (T : List WangTile) (hT : T.length ≤ 4) : InP (WangTiling T) := by
  apply wangTiling_inP_of_length_le_four_of_open _ T hT
  intro Q hQ
  unfold openPalettes at hQ
  rw [List.mem_append] at hQ
  rcases hQ with hQ | hQ
  · exact hwords Q hQ
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl | rfl | rfl | rfl
    · exact wangTiling_inP_palette_1_2_4_8
    · exact wangTiling_inP_palette_0_3_5_12
    · exact wangTiling_inP_palette_1_2_4_13
    · exact h13
    · exact wangTiling_inP_palette_1_2_4_9

end Tiling.Wang4
