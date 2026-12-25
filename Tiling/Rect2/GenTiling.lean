module

public import Tiling.Rect2.FreeProd
public import Tiling.Rect.Defs
import Lean.Elab.Tactic.Omega

/-!
# Two rectangles without a unit side: tilings and their labelings

The *general case* of tilings by two rectangles concerns the tiles `R = m × n` and `T = r × s`
(translations only) with `m, n, r, s ≥ 2`, coprime widths and coprime heights (`IsGenPair`).

As in the other files on two rectangles, a *point* `(x, y)` is the lower left corner of the cell
`(x, y)`, and the second coordinate is read as increasing to the north. The *east edge* at the
point `(x, y)` is the unit edge from `(x, y)` to `(x + 1, y)`; it separates the cells `(x, y)`
and `(x, y - 1)`. The *north edge* at `(x, y)` is the unit edge from `(x, y)` to `(x, y + 1)`;
it separates the cells `(x, y)` and `(x - 1, y)`. An edge of a set `D` is an *edge of a tiling*
of `D` if one of its two cells belongs to `D` and the two cells do not belong to the same tile
(`TEdgeE`, `TEdgeN`).

A *labeling* of a tiling with values in the group `⟨H, V | H^a = V^b = 1⟩` (`FP a b`) is a map
from the points to the group that is multiplied on the right by `H` along every edge of the
tiling that leads to the east and by `V` along every edge of the tiling that leads to the north
(`IsLabeling`). Around a tile `w × h` one reads `H^w V^h H^(-w) V^(-h)`, which is `1` if `a`
divides `w` or `b` divides `h`. For the tiles `R` and `T` this holds in the two groups
`G₁ = ⟨H, V | H^m = V^s = 1⟩` (`FP m s`) and `G₂ = ⟨h, v | h^r = v^n = 1⟩` (`FP r n`); a
*labeled tiling* carries one labeling in each of them (`GTiling`).

This file contains only these definitions; they are shared by all files on the general case.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-- The sizes of the two tiles of the general case: `R = m × n` and `T = r × s`. -/
abbrev genSizes (m n r s : Nat) : List (Nat × Nat) := [(m, n), (r, s)]

/-- The parameters of the general case: all four sides are at least `2`, the widths are coprime
and the heights are coprime. -/
def IsGenPair (m n r s : Nat) : Prop :=
  2 ≤ m ∧ 2 ≤ n ∧ 2 ≤ r ∧ 2 ≤ s ∧ Nat.Coprime m r ∧ Nat.Coprime n s

/-- The two cells `c` and `c'` lie in one tile of `placed`. -/
def SameTile (placed : List (Nat × Nat × Cell)) (c c' : Cell) : Prop :=
  ∃ t, t ∈ placed ∧ InRect t.1 t.2.1 t.2.2 c ∧ InRect t.1 t.2.1 t.2.2 c'

/-- The east edge at the point `(x, y)` is an edge of the tiling `placed` of `D`: one of the
cells `(x, y)` and `(x, y - 1)` belongs to `D`, and they do not lie in one tile. -/
def TEdgeE (D : Cell → Prop) (placed : List (Nat × Nat × Cell)) (x y : Int) : Prop :=
  (D (x, y) ∨ D (x, y - 1)) ∧ ¬ SameTile placed (x, y) (x, y - 1)

/-- The north edge at the point `(x, y)` is an edge of the tiling `placed` of `D`: one of the
cells `(x, y)` and `(x - 1, y)` belongs to `D`, and they do not lie in one tile. -/
def TEdgeN (D : Cell → Prop) (placed : List (Nat × Nat × Cell)) (x y : Int) : Prop :=
  (D (x, y) ∨ D (x - 1, y)) ∧ ¬ SameTile placed (x, y) (x - 1, y)

/-- `lam` is a labeling of the tiling `placed` of `D` with values in `⟨H, V | H^a = V^b = 1⟩`:
along every edge of the tiling the label is multiplied on the right by `H` toward the east and
by `V` toward the north. -/
structure IsLabeling {a b : Nat} (D : Cell → Prop) (placed : List (Nat × Nat × Cell))
    (lam : Cell → FP a b) : Prop where
  /-- The rule along the edges of the tiling that lead to the east. -/
  east : ∀ x y, TEdgeE D placed x y → lam (x + 1, y) = (lam (x, y)).hz 1
  /-- The rule along the edges of the tiling that lead to the north. -/
  north : ∀ x y, TEdgeN D placed x y → lam (x, y + 1) = (lam (x, y)).vz 1

/-- A labeled tiling of `D` by `R = m × n` and `T = r × s`: a tiling with a labeling in
`G₁ = ⟨H, V | H^m = V^s = 1⟩` and a labeling in `G₂ = ⟨h, v | h^r = v^n = 1⟩`. -/
structure GTiling (m n r s : Nat) (D : Cell → Prop) where
  /-- The tiles. -/
  placed : List (Nat × Nat × Cell)
  /-- The labels in the first group. -/
  lam₁ : Cell → FP m s
  /-- The labels in the second group. -/
  lam₂ : Cell → FP r n
  /-- The tiles form a tiling of `D`. -/
  tiling : IsRectTiling (genSizes m n r s) D placed
  /-- The labels in the first group form a labeling of the tiling. -/
  label₁ : IsLabeling D placed lam₁
  /-- The labels in the second group form a labeling of the tiling. -/
  label₂ : IsLabeling D placed lam₂

/-- The *normalized second label* at the point `(x, y)`: `λ₂(x, y) h^(-x)`. -/
def GTiling.norm₂ {m n r s : Nat} {D : Cell → Prop} (T : GTiling m n r s D) (x y : Int) :
    FP r n :=
  (T.lam₂ (x, y)).hz (-x)

end Tiling.Rect2
