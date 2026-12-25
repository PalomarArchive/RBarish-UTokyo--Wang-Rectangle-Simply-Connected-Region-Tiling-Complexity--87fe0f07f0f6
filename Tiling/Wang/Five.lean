module

public import Tiling.Wang.Member

/-!
# The five Wang tiles

The five Wang tiles `0000`, `0010`, `1110`, `1011` and `0101`, their colors, and membership in
NP of their tiling problem.
-/

@[expose] public section

namespace Tiling

open Complexity

/-- The tiling problem for the five Wang tiles is in NP. -/
theorem fiveTiles_inNP : InNP (WangTiling fiveTiles) :=
  wangTiling_inNP fiveTiles

/-- The colors of the five tiles on the north, east, south and west sides: the five tiles use the
two colors `0` and `1`, and both colors occur on each of the four sides. -/
theorem fiveTiles_colors :
    fiveTiles.map (·.north) = [0, 0, 1, 1, 0] ∧ fiveTiles.map (·.east) = [0, 0, 1, 0, 1] ∧
    fiveTiles.map (·.south) = [0, 1, 1, 1, 0] ∧ fiveTiles.map (·.west) = [0, 0, 0, 1, 1] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Every color of the five tiles is `0` or `1`, and each side shows both colors. -/
theorem fiveTiles_two_colors_each_side :
    (∀ t ∈ fiveTiles, ∀ d : Side, t.color d ≤ 1) ∧
    ∀ d : Side, (∃ t ∈ fiveTiles, t.color d = 0) ∧ ∃ t ∈ fiveTiles, t.color d = 1 := by
  refine ⟨?_, ?_⟩
  · intro t ht d
    simp only [fiveTiles, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> cases d <;> decide
  · intro d
    cases d
    · exact ⟨⟨_, List.mem_cons_self, rfl⟩, ⟨⟨1, 1, 1, 0⟩, by simp [fiveTiles], rfl⟩⟩
    · exact ⟨⟨_, List.mem_cons_self, rfl⟩, ⟨⟨1, 1, 1, 0⟩, by simp [fiveTiles], rfl⟩⟩
    · exact ⟨⟨_, List.mem_cons_self, rfl⟩, ⟨⟨0, 0, 1, 0⟩, by simp [fiveTiles], rfl⟩⟩
    · exact ⟨⟨_, List.mem_cons_self, rfl⟩, ⟨⟨1, 0, 1, 1⟩, by simp [fiveTiles], rfl⟩⟩

end Tiling
