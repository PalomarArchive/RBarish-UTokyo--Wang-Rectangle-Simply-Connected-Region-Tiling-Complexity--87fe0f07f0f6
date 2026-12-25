module

public import Tiling.Grid.Defs

/-!
# Tilings by rectangles

Rectangles have integer sides and are translated, never rotated: the `2 × 3` and the `3 × 2`
rectangle are different tiles. The width is given first and the height second.
-/

@[expose] public section

namespace Tiling

/-- The cell `c` lies in the rectangle of width `w` and height `h` whose north-west cell is
`p`: the rectangle consists of the cells `(p.1 + i, p.2 + j)` with `0 ≤ i < w`, `0 ≤ j < h`. -/
def InRect (w h : Nat) (p c : Cell) : Prop :=
  p.1 ≤ c.1 ∧ c.1 < p.1 + w ∧ p.2 ≤ c.2 ∧ c.2 < p.2 + h

/-- A tiling of the set `S` by rectangles with sizes in `sizes`: a list of placed rectangles
`(w, h, p)`, with width `w`, height `h` and north-west cell `p`, that have sizes in `sizes`,
are pairwise disjoint, and whose union is `S`. -/
def IsRectTiling (sizes : List (Nat × Nat)) (S : Cell → Prop)
    (placed : List (Nat × Nat × Cell)) : Prop :=
  (∀ t, t ∈ placed → (t.1, t.2.1) ∈ sizes) ∧
  placed.Pairwise (fun t t' => ∀ c, ¬ (InRect t.1 t.2.1 t.2.2 c ∧ InRect t'.1 t'.2.1 t'.2.2 c)) ∧
  ∀ c, S c ↔ ∃ t, t ∈ placed ∧ InRect t.1 t.2.1 t.2.2 c

/-- The tiling problem for a fixed set of rectangles: the words that describe a region which
has a tiling by rectangles with sizes in `sizes`. A word that does not describe a region is
not in the language. -/
def RectTiling (sizes : List (Nat × Nat)) (u : List Bool) : Prop :=
  IsRegion (wordCells u) ∧ ∃ placed, IsRectTiling sizes (wordCells u) placed

/-- The three rectangles `97 × 3`, `98 × 2938` and `122 × 148` (width × height). -/
def threeRectangles : List (Nat × Nat) := [(97, 3), (98, 2938), (122, 148)]

end Tiling
