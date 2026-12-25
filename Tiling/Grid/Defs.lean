module

public import Complexity.Classes

/-!
# Cells, regions, and their description by binary words

The square grid, simply connected regions of the grid, and the bitmap by which a region is
given to a machine.
-/

@[expose] public section

namespace Tiling

/-- A cell of the square grid. The cell `(x, y)` is the unit square `[x, x + 1] × [y, y + 1]`;
`x` increases to the east and `y` increases to the south. -/
abbrev Cell := Int × Int

/-- Two cells are adjacent: they share a side. -/
def Adjacent (c d : Cell) : Prop :=
  (c.1 = d.1 ∧ (c.2 + 1 = d.2 ∨ d.2 + 1 = c.2)) ∨ (c.2 = d.2 ∧ (c.1 + 1 = d.1 ∨ d.1 + 1 = c.1))

/-- `Joined S c d`: the cell `d` is reached from the cell `c` by a sequence of cells in which
consecutive cells are adjacent and every cell after `c` belongs to `S`. -/
inductive Joined (S : Cell → Prop) : Cell → Cell → Prop where
  | refl (c : Cell) : Joined S c c
  | step {c d e : Cell} (path : Joined S c d) (adjacent : Adjacent d e) (mem : S e) : Joined S c e

/-- A set of cells is connected: any two of its cells are joined by a sequence of cells of the
set in which consecutive cells are adjacent. -/
def Connected (S : Cell → Prop) : Prop :=
  ∀ c d, S c → S d → Joined S c d

/-- A region: a nonempty finite set of cells such that both the set and its complement in the
grid are connected (a finite simply connected region). -/
def IsRegion (S : Cell → Prop) : Prop :=
  (∃ c, S c) ∧ (∃ cells : List Cell, ∀ c, S c → c ∈ cells) ∧
    Connected S ∧ Connected (fun c => ¬ S c)

/-- The pairing `(a + b)² + a` of two natural numbers, which is injective. -/
def pair (a b : Nat) : Nat := (a + b) * (a + b) + a

/-- The set of cells that a binary word describes: the cell `(x, y)` with `x, y ≥ 1` belongs
to the set if and only if the bit of the word at the position `2 ((x + y)² + x)` is `1`. Bits
beyond the end of the word count as `0`. -/
def wordCells (u : List Bool) (c : Cell) : Prop :=
  1 ≤ c.1 ∧ 1 ≤ c.2 ∧ u[2 * pair c.1.toNat c.2.toNat]? = some true

end Tiling
