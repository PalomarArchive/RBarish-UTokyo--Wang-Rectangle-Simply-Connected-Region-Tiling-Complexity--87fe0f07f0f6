module

public import Tiling.Grid.Defs

/-!
# Tilings by framed Wang tiles

A Wang tile is a unit square with a color on each of its four sides. Tiles are translated and
never rotated, and every tile may be used any number of times. The input prescribes a color on
every edge of the boundary of the region (the frame); adjacent tiles must agree on their
common side, and the tiles along the boundary must agree with the frame.
-/

@[expose] public section

namespace Tiling

/-- The four sides of a cell. -/
inductive Side where
  | north | east | south | west

/-- The opposite side. -/
def Side.opposite : Side → Side
  | .north => .south
  | .east => .west
  | .south => .north
  | .west => .east

/-- The number of a side: north 0, east 1, south 2, west 3. -/
def Side.index : Side → Nat
  | .north => 0
  | .east => 1
  | .south => 2
  | .west => 3

/-- The cell on the other side of the side `d` of the cell `c` (recall that `y` increases to
the south). -/
def neighbor (c : Cell) : Side → Cell
  | .north => (c.1, c.2 - 1)
  | .east => (c.1 + 1, c.2)
  | .south => (c.1, c.2 + 1)
  | .west => (c.1 - 1, c.2)

/-- A Wang tile: a unit square with a color on each side. Colors are natural numbers. A tile
is written as the word of its colors on the north, east, south and west side. -/
structure WangTile where
  north : Nat
  east : Nat
  south : Nat
  west : Nat

/-- The color of a tile on a side. -/
def WangTile.color (t : WangTile) : Side → Nat
  | .north => t.north
  | .east => t.east
  | .south => t.south
  | .west => t.west

/-- A tiling of the set `S` with the frame `frame` by the tiles of `T`: every cell of `S`
receives a tile of `T`; two tiles on adjacent cells have the same color on their common side;
and on every boundary edge (a side of a cell of `S` whose other cell is not in `S`) the tile
has the color that the frame prescribes. -/
def IsWangTiling (T : List WangTile) (S : Cell → Prop) (frame : Cell → Side → Nat)
    (tile : Cell → WangTile) : Prop :=
  ∀ c, S c → tile c ∈ T ∧ ∀ d : Side,
    (S (neighbor c d) → (tile c).color d = (tile (neighbor c d)).color d.opposite) ∧
    (¬ S (neighbor c d) → (tile c).color d = frame c d)

/-- The marks of a word for the frame: the triple of the cell `(x, y)`, the side `d` and the
color `k` is marked if the bit of the word at the odd position
`2 * pair (pair x y) (pair d.index k) + 1` is `1`. -/
def wordMarks (u : List Bool) (c : Cell) (d : Side) (k : Nat) : Prop :=
  u[2 * pair (pair c.1.toNat c.2.toNat) (pair d.index k) + 1]? = some true

/-- `frame` is the frame that the word `u` describes on the set `S`: on every boundary edge
of `S` the word marks the color of the frame and no other color. -/
def IsFrameOf (u : List Bool) (S : Cell → Prop) (frame : Cell → Side → Nat) : Prop :=
  ∀ c d, S c → ¬ S (neighbor c d) → ∀ k, wordMarks u c d k ↔ k = frame c d

/-- The tiling problem for a fixed set of Wang tiles: the words that describe a region and a
frame of it such that the framed region has a tiling by the tiles of `T`. A word that does
not describe a region, or that does not mark exactly one color on every boundary edge, is not
in the language. -/
def WangTiling (T : List WangTile) (u : List Bool) : Prop :=
  IsRegion (wordCells u) ∧ ∃ frame, IsFrameOf u (wordCells u) frame ∧
    ∃ tile, IsWangTiling T (wordCells u) frame tile

/-- The word marks only the colors `0` and `1`, so that a frame that it describes has at most
two colors. -/
def BinaryFrame (u : List Bool) : Prop :=
  ∀ c d k, wordMarks u c d k → k ≤ 1

/-- The tiling problem for a fixed set of Wang tiles and frames with the colors `0` and `1`:
the words of `WangTiling T` that mark only these two colors. -/
def WangTilingBinary (T : List WangTile) (u : List Bool) : Prop :=
  BinaryFrame u ∧ WangTiling T u

/-- The five Wang tiles `0000`, `0010`, `1110`, `1011` and `0101`, written with their colors
on the north, east, south and west side. -/
def fiveTiles : List WangTile :=
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨1, 1, 1, 0⟩, ⟨1, 0, 1, 1⟩, ⟨0, 1, 0, 1⟩]

end Tiling
