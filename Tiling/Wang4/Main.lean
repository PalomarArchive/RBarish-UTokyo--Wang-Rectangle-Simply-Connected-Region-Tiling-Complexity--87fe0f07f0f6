module

public import Tiling.Wang4.Horiz13P
import Lean.Elab.Tactic.Omega

/-!
# At most four Wang tiles: the reduction to fifteen palettes

The tiling problem of every set of at most four Wang tiles, with any colors, is in P if the
tiling problems of fifteen binary palettes are in P (`openPalettes`,
`wangTiling_inP_of_length_le_four_of_open`). The other twelve of the 27 remaining palettes are
settled: the ten palettes whose tiles are the satisfying assignments of formulas in 2-CNF
(`wangTiling_inP_of_mem_twoCNFPalettes`) and the palettes `{0, 1, 6, 12}` and `{0, 1, 6, 13}`,
which are decided by formulas in 2-CNF in the horizontal edges
(`wangTiling_inP_palette_0_1_6_12`, `wangTiling_inP_palette_0_1_6_13`).

The fifteen palettes are the four palettes in which the north sides of a row of tiles show at
most one `1`, the three palettes in which the east sides of a column show at most one `1`, the
three palettes in which the east sides of a column show a word `0 … 0 1 … 1`, and the palettes
`{1, 2, 4, 8}`, `{0, 3, 5, 12}`, `{1, 2, 4, 13}`, `{0, 1, 7, 13}` and `{1, 2, 4, 9}`.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Poly Complexity

/-- The fifteen palettes whose tiling problems remain to be decided in polynomial time. -/
def openPalettes : List (List Nat) :=
  rowWordPalettes ++ columnOnePalettes ++ columnStepPalettes ++
    [[1, 2, 4, 8], [0, 3, 5, 12], [1, 2, 4, 13], [0, 1, 7, 13], [1, 2, 4, 9]]

theorem length_openPalettes : openPalettes.length = 15 := by decide

/-- **At most four Wang tiles, given fifteen palettes.** If the tiling problems of the fifteen
open palettes are in P, the tiling problem of every set of at most four Wang tiles, with any
colors, is in P. -/
theorem wangTiling_inP_of_length_le_four_of_open
    (hopen : ∀ Q ∈ openPalettes, InP (WangTiling (paletteTiles Q)))
    (T : List WangTile) (hT : T.length ≤ 4) : InP (WangTiling T) := by
  apply wangTiling_inP_of_length_le_four_of_seventeen _ T hT
  intro Q hQ
  have hmem : ∀ Q', Q' ∈ rowWordPalettes ++ columnOnePalettes ++ columnStepPalettes →
      Q' ∈ openPalettes := by
    intro Q' h
    unfold openPalettes
    exact List.mem_append_left _ h
  rw [List.mem_append] at hQ
  rcases hQ with hQ | hQ
  · exact hopen Q (hmem Q hQ)
  · unfold specialPalettes at hQ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl | hQ
    · exact wangTiling_inP_palette_0_1_6_12
    · exact wangTiling_inP_palette_0_1_6_13
    · apply hopen
      unfold openPalettes
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inr hQ

end Tiling.Wang4
