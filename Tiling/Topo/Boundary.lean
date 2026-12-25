module

public import Tiling.Topo.Separation
import Lean.Elab.Tactic.Omega

/-!
# Boundary points and boundary edges

A *boundary point* of a set `S` of cells is a point at which a cell of `S` and a cell outside
`S` meet (`BoundaryPoint`). A *boundary edge* is a unit edge that is a side of exactly one
cell of `S`; it is directed so that the cell of `S` lies on its right-hand side, in a picture
in which `y` increases downward (`BEdge S p q`). The boundary edges of a single cell thus run
to the east along its north side, to the south along its east side, to the west along its
south side, and to the north along its west side.

For a region, the corner lemma excludes that the four cells at a point lie in the region and
outside it alternately. Hence at every boundary point exactly two boundary edges meet: exactly
one leaves the point and exactly one arrives at it (`bEdge_out_unique`, `bEdge_in_unique`,
`exists_bEdge_out`, `exists_bEdge_in`, `boundary_degree_two`).
-/

@[expose] public section

namespace Tiling.Topo

open Tiling

/-- Membership of a cell, with its coordinates rewritten. -/
theorem mem_cell {S : Cell → Prop} {a b a' b' : Int} (h : S (a, b)) (ha : a = a')
    (hb : b = b') : S (a', b') := by
  subst ha; subst hb; exact h

/-- A boundary point of `S`: a point that is a corner of a cell of `S` and a corner of a cell
outside `S`. -/
def BoundaryPoint (S : Cell → Prop) (p : Point) : Prop :=
  (∃ c, S c ∧ IsCorner p c) ∧ ∃ c, ¬ S c ∧ IsCorner p c

/-- A directed boundary edge of `S`: the unit edge from the point `p` to the point `q` has a
cell of `S` on its right-hand side and a cell outside `S` on its left-hand side (in a picture in
which `y` increases downward). The four cases are the edges to the east, to the south, to the
west and to the north. -/
def BEdge (S : Cell → Prop) (p q : Point) : Prop :=
  (q = (p.1 + 1, p.2) ∧ S (p.1, p.2) ∧ ¬ S (p.1, p.2 - 1)) ∨
  (q = (p.1, p.2 + 1) ∧ S (p.1 - 1, p.2) ∧ ¬ S (p.1, p.2)) ∨
  (q = (p.1 - 1, p.2) ∧ S (p.1 - 1, p.2 - 1) ∧ ¬ S (p.1 - 1, p.2)) ∨
  (q = (p.1, p.2 - 1) ∧ S (p.1, p.2 - 1) ∧ ¬ S (p.1 - 1, p.2 - 1))

/-! ## The four directions -/

section directions

variable (S : Cell → Prop)

/-- The edge to the east from `(X, Y)`: the cell below it is `(X, Y)`, the cell above it is
`(X, Y - 1)`. -/
theorem bEdge_east_iff (X Y : Int) :
    BEdge S (X, Y) (X + 1, Y) ↔ S (X, Y) ∧ ¬ S (X, Y - 1) := by
  unfold BEdge
  dsimp only
  constructor
  · rintro (⟨_, h1, h2⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩)
    · exact ⟨h1, h2⟩
    all_goals (exfalso; rw [Prod.mk.injEq] at h; omega)
  · exact fun h => Or.inl ⟨rfl, h⟩

/-- The edge to the south from `(X, Y)`: the cell to its west is `(X - 1, Y)`, the cell to its
east is `(X, Y)`. -/
theorem bEdge_south_iff (X Y : Int) :
    BEdge S (X, Y) (X, Y + 1) ↔ S (X - 1, Y) ∧ ¬ S (X, Y) := by
  unfold BEdge
  dsimp only
  constructor
  · rintro (⟨h, _, _⟩ | ⟨_, h1, h2⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩)
    · exfalso; rw [Prod.mk.injEq] at h; omega
    · exact ⟨h1, h2⟩
    all_goals (exfalso; rw [Prod.mk.injEq] at h; omega)
  · exact fun h => Or.inr (Or.inl ⟨rfl, h⟩)

/-- The edge to the west from `(X + 1, Y)` to `(X, Y)`: the cell above it is `(X, Y - 1)`, the
cell below it is `(X, Y)`. -/
theorem bEdge_west_iff (X Y : Int) :
    BEdge S (X + 1, Y) (X, Y) ↔ S (X, Y - 1) ∧ ¬ S (X, Y) := by
  have e : X + 1 - 1 = X := by omega
  unfold BEdge
  dsimp only
  rw [e]
  constructor
  · rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h1, h2⟩ | ⟨h, _, _⟩)
    · exfalso; rw [Prod.mk.injEq] at h; omega
    · exfalso; rw [Prod.mk.injEq] at h; omega
    · exact ⟨h1, h2⟩
    · exfalso; rw [Prod.mk.injEq] at h; omega
  · exact fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))

/-- The edge to the north from `(X, Y + 1)` to `(X, Y)`: the cell to its east is `(X, Y)`, the
cell to its west is `(X - 1, Y)`. -/
theorem bEdge_north_iff (X Y : Int) :
    BEdge S (X, Y + 1) (X, Y) ↔ S (X, Y) ∧ ¬ S (X - 1, Y) := by
  have e : Y + 1 - 1 = Y := by omega
  unfold BEdge
  dsimp only
  rw [e]
  constructor
  · rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h1, h2⟩)
    · exfalso; rw [Prod.mk.injEq] at h; omega
    · exfalso; rw [Prod.mk.injEq] at h; omega
    · exfalso; rw [Prod.mk.injEq] at h; omega
    · exact ⟨h1, h2⟩
  · exact fun h => Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))

/-- The north side of a cell of `S` whose north neighbor is outside `S` is a boundary edge,
directed to the east. -/
theorem bEdge_of_north {c : Cell} (hc : S c) (hn : ¬ S (c.1, c.2 - 1)) :
    BEdge S c (c.1 + 1, c.2) := (bEdge_east_iff S c.1 c.2).mpr ⟨hc, hn⟩

/-- The east side of a cell of `S` whose east neighbor is outside `S` is a boundary edge,
directed to the south. -/
theorem bEdge_of_east {c : Cell} (hc : S c) (he : ¬ S (c.1 + 1, c.2)) :
    BEdge S (c.1 + 1, c.2) (c.1 + 1, c.2 + 1) :=
  (bEdge_south_iff S (c.1 + 1) c.2).mpr ⟨mem_cell hc (by omega) rfl, he⟩

/-- The south side of a cell of `S` whose south neighbor is outside `S` is a boundary edge,
directed to the west. -/
theorem bEdge_of_south {c : Cell} (hc : S c) (hs : ¬ S (c.1, c.2 + 1)) :
    BEdge S (c.1 + 1, c.2 + 1) (c.1, c.2 + 1) :=
  (bEdge_west_iff S c.1 (c.2 + 1)).mpr ⟨mem_cell hc rfl (by omega), hs⟩

/-- The west side of a cell of `S` whose west neighbor is outside `S` is a boundary edge,
directed to the north. -/
theorem bEdge_of_west {c : Cell} (hc : S c) (hw : ¬ S (c.1 - 1, c.2)) :
    BEdge S (c.1, c.2 + 1) c := (bEdge_north_iff S c.1 c.2).mpr ⟨hc, hw⟩

/-- The boundary edges that arrive at a point `p`, in terms of the four cells at `p`: from the
west, from the north, from the east and from the south. -/
theorem bEdge_in_iff (p q : Point) :
    BEdge S q p ↔
      (q = (p.1 - 1, p.2) ∧ S (p.1 - 1, p.2) ∧ ¬ S (p.1 - 1, p.2 - 1)) ∨
      (q = (p.1, p.2 - 1) ∧ S (p.1 - 1, p.2 - 1) ∧ ¬ S (p.1, p.2 - 1)) ∨
      (q = (p.1 + 1, p.2) ∧ S (p.1, p.2 - 1) ∧ ¬ S (p.1, p.2)) ∨
      (q = (p.1, p.2 + 1) ∧ S (p.1, p.2) ∧ ¬ S (p.1 - 1, p.2)) := by
  obtain ⟨px, py⟩ := p
  obtain ⟨qx, qy⟩ := q
  unfold BEdge
  simp only [Prod.mk.injEq]
  constructor
  · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩)
    · exact Or.inl ⟨⟨by omega, by omega⟩, mem_cell h3 (by omega) (by omega),
        fun h => h4 (mem_cell h (by omega) (by omega))⟩
    · exact Or.inr (Or.inl ⟨⟨by omega, by omega⟩, mem_cell h3 (by omega) (by omega),
        fun h => h4 (mem_cell h (by omega) (by omega))⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, mem_cell h3 (by omega) (by omega),
        fun h => h4 (mem_cell h (by omega) (by omega))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, mem_cell h3 (by omega) (by omega),
        fun h => h4 (mem_cell h (by omega) (by omega))⟩))
  · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩)
    · exact Or.inl ⟨⟨by omega, by omega⟩, mem_cell h3 (by omega) (by omega),
        fun h => h4 (mem_cell h (by omega) (by omega))⟩
    · exact Or.inr (Or.inl ⟨⟨by omega, by omega⟩, mem_cell h3 (by omega) (by omega),
        fun h => h4 (mem_cell h (by omega) (by omega))⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, mem_cell h3 (by omega) (by omega),
        fun h => h4 (mem_cell h (by omega) (by omega))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, mem_cell h3 (by omega) (by omega),
        fun h => h4 (mem_cell h (by omega) (by omega))⟩))

/-- A cell with a given property has the point `p` as a corner if and only if one of the four
cells at `p` has the property. -/
theorem exists_corner_iff (P : Cell → Prop) (p : Point) :
    (∃ c, P c ∧ IsCorner p c) ↔
      P (p.1 - 1, p.2 - 1) ∨ P (p.1, p.2 - 1) ∨ P (p.1 - 1, p.2) ∨ P (p.1, p.2) := by
  constructor
  · rintro ⟨⟨cx, cy⟩, hc, h1, h2⟩
    dsimp only at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inr (Or.inr (Or.inr (mem_cell hc (by omega) (by omega))))
    · exact Or.inr (Or.inl (mem_cell hc (by omega) (by omega)))
    · exact Or.inr (Or.inr (Or.inl (mem_cell hc (by omega) (by omega))))
    · exact Or.inl (mem_cell hc (by omega) (by omega))
  · rintro (h | h | h | h)
    · exact ⟨_, h, by unfold IsCorner; dsimp only; omega⟩
    · exact ⟨_, h, by unfold IsCorner; dsimp only; omega⟩
    · exact ⟨_, h, by unfold IsCorner; dsimp only; omega⟩
    · exact ⟨_, h, by unfold IsCorner; dsimp only; omega⟩

/-- Boundary points in terms of the four cells at the point. -/
theorem boundaryPoint_iff (p : Point) :
    BoundaryPoint S p ↔
      (S (p.1 - 1, p.2 - 1) ∨ S (p.1, p.2 - 1) ∨ S (p.1 - 1, p.2) ∨ S (p.1, p.2)) ∧
      (¬ S (p.1 - 1, p.2 - 1) ∨ ¬ S (p.1, p.2 - 1) ∨ ¬ S (p.1 - 1, p.2) ∨ ¬ S (p.1, p.2)) := by
  unfold BoundaryPoint
  rw [exists_corner_iff S p, exists_corner_iff (fun c => ¬ S c) p]

end directions

/-! ## Boundary edges and boundary points -/

/-- The two ends of a boundary edge are one unit apart. -/
theorem BEdge.adjacent {S : Cell → Prop} {p q : Point} (h : BEdge S p q) : Adjacent p q := by
  unfold BEdge at h
  unfold Adjacent
  rcases h with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> rw [h] <;> dsimp only <;> omega

/-- A boundary edge is not a boundary edge in the opposite direction. -/
theorem BEdge.asymm {S : Cell → Prop} {p q : Point} (h : BEdge S p q) : ¬ BEdge S q p := by
  intro h'
  rw [bEdge_in_iff] at h'
  unfold BEdge at h
  rcases h with ⟨hq, a, b⟩ | ⟨hq, a, b⟩ | ⟨hq, a, b⟩ | ⟨hq, a, b⟩ <;>
    rcases h' with ⟨hq', c, d⟩ | ⟨hq', c, d⟩ | ⟨hq', c, d⟩ | ⟨hq', c, d⟩ <;>
    first
      | exact absurd a d
      | exact absurd c b
      | (rw [hq] at hq'; rw [Prod.mk.injEq] at hq'; omega)

/-- The start of a boundary edge is a boundary point. -/
theorem BEdge.left {S : Cell → Prop} {p q : Point} (h : BEdge S p q) : BoundaryPoint S p := by
  rw [boundaryPoint_iff]
  unfold BEdge at h
  rcases h with ⟨_, a, b⟩ | ⟨_, a, b⟩ | ⟨_, a, b⟩ | ⟨_, a, b⟩
  · exact ⟨Or.inr (Or.inr (Or.inr a)), Or.inr (Or.inl b)⟩
  · exact ⟨Or.inr (Or.inr (Or.inl a)), Or.inr (Or.inr (Or.inr b))⟩
  · exact ⟨Or.inl a, Or.inr (Or.inr (Or.inl b))⟩
  · exact ⟨Or.inr (Or.inl a), Or.inl b⟩

/-- The end of a boundary edge is a boundary point. -/
theorem BEdge.right {S : Cell → Prop} {p q : Point} (h : BEdge S p q) : BoundaryPoint S q := by
  rw [boundaryPoint_iff]
  rw [bEdge_in_iff] at h
  rcases h with ⟨_, a, b⟩ | ⟨_, a, b⟩ | ⟨_, a, b⟩ | ⟨_, a, b⟩
  · exact ⟨Or.inr (Or.inr (Or.inl a)), Or.inl b⟩
  · exact ⟨Or.inl a, Or.inr (Or.inl b)⟩
  · exact ⟨Or.inr (Or.inl a), Or.inr (Or.inr (Or.inr b))⟩
  · exact ⟨Or.inr (Or.inr (Or.inr a)), Or.inr (Or.inr (Or.inl b))⟩

/-- Four statements that imply each other cyclically all hold or all fail. -/
theorem four_cycle {a b c d : Prop} (h1 : ¬ (d ∧ ¬ b)) (h2 : ¬ (c ∧ ¬ d)) (h3 : ¬ (a ∧ ¬ c))
    (h4 : ¬ (b ∧ ¬ a)) (hor : a ∨ b ∨ c ∨ d) (hnot : ¬ a ∨ ¬ b ∨ ¬ c ∨ ¬ d) : False := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> simp_all

/-- Four statements that imply each other cyclically, in the other direction, all hold or all
fail. -/
theorem four_cycle' {a b c d : Prop} (h1 : ¬ (c ∧ ¬ a)) (h2 : ¬ (a ∧ ¬ b)) (h3 : ¬ (b ∧ ¬ d))
    (h4 : ¬ (d ∧ ¬ c)) (hor : a ∨ b ∨ c ∨ d) (hnot : ¬ a ∨ ¬ b ∨ ¬ c ∨ ¬ d) : False := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> simp_all

/-- A boundary edge leaves every boundary point. -/
theorem exists_bEdge_out {S : Cell → Prop} {p : Point} (hp : BoundaryPoint S p) :
    ∃ q, BEdge S p q := by
  rw [boundaryPoint_iff] at hp
  obtain ⟨h1, h2⟩ := hp
  by_cases hE : S (p.1, p.2) ∧ ¬ S (p.1, p.2 - 1)
  · exact ⟨_, Or.inl ⟨rfl, hE⟩⟩
  by_cases hS : S (p.1 - 1, p.2) ∧ ¬ S (p.1, p.2)
  · exact ⟨_, Or.inr (Or.inl ⟨rfl, hS⟩)⟩
  by_cases hW : S (p.1 - 1, p.2 - 1) ∧ ¬ S (p.1 - 1, p.2)
  · exact ⟨_, Or.inr (Or.inr (Or.inl ⟨rfl, hW⟩))⟩
  by_cases hN : S (p.1, p.2 - 1) ∧ ¬ S (p.1 - 1, p.2 - 1)
  · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨rfl, hN⟩))⟩
  exact (four_cycle hE hS hW hN h1 h2).elim

/-- A boundary edge arrives at every boundary point. -/
theorem exists_bEdge_in {S : Cell → Prop} {p : Point} (hp : BoundaryPoint S p) :
    ∃ q, BEdge S q p := by
  rw [boundaryPoint_iff] at hp
  obtain ⟨h1, h2⟩ := hp
  by_cases hW : S (p.1 - 1, p.2) ∧ ¬ S (p.1 - 1, p.2 - 1)
  · exact ⟨_, (bEdge_in_iff S p _).mpr (Or.inl ⟨rfl, hW⟩)⟩
  by_cases hN : S (p.1 - 1, p.2 - 1) ∧ ¬ S (p.1, p.2 - 1)
  · exact ⟨_, (bEdge_in_iff S p _).mpr (Or.inr (Or.inl ⟨rfl, hN⟩))⟩
  by_cases hE : S (p.1, p.2 - 1) ∧ ¬ S (p.1, p.2)
  · exact ⟨_, (bEdge_in_iff S p _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, hE⟩)))⟩
  by_cases hS : S (p.1, p.2) ∧ ¬ S (p.1 - 1, p.2)
  · exact ⟨_, (bEdge_in_iff S p _).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, hS⟩)))⟩
  exact (four_cycle' hW hN hE hS h1 h2).elim

/-! ## Boundary points of a region -/

section region

variable {R : Cell → Prop} (hR : IsRegion R)
include hR

/-- The corner lemma at a point: the north-west and the south-east cell do not belong to the
region while the two other cells are outside. -/
theorem no_diag_at (p : Point) :
    ¬ (R (p.1 - 1, p.2 - 1) ∧ R (p.1, p.2) ∧ ¬ R (p.1, p.2 - 1) ∧ ¬ R (p.1 - 1, p.2)) := by
  have h := region_no_diagonal hR (p.1 - 1) (p.2 - 1)
  have e1 : p.1 - 1 + 1 = p.1 := by omega
  have e2 : p.2 - 1 + 1 = p.2 := by omega
  rw [e1, e2] at h
  exact h

/-- The corner lemma at a point: the north-east and the south-west cell do not belong to the
region while the two other cells are outside. -/
theorem no_antidiag_at (p : Point) :
    ¬ (R (p.1, p.2 - 1) ∧ R (p.1 - 1, p.2) ∧ ¬ R (p.1 - 1, p.2 - 1) ∧ ¬ R (p.1, p.2)) := by
  have h := region_no_antidiagonal hR (p.1 - 1) (p.2 - 1)
  have e1 : p.1 - 1 + 1 = p.1 := by omega
  have e2 : p.2 - 1 + 1 = p.2 := by omega
  rw [e1, e2] at h
  exact h

/-- **At most one boundary edge leaves a point** of a region. -/
theorem bEdge_out_unique {p q q' : Point} (h : BEdge R p q) (h' : BEdge R p q') : q = q' := by
  have nd : R (p.1 - 1, p.2 - 1) → R (p.1, p.2) → ¬ R (p.1, p.2 - 1) → ¬ R (p.1 - 1, p.2) →
      False := fun h1 h2 h3 h4 => no_diag_at hR p ⟨h1, h2, h3, h4⟩
  have na : R (p.1, p.2 - 1) → R (p.1 - 1, p.2) → ¬ R (p.1 - 1, p.2 - 1) → ¬ R (p.1, p.2) →
      False := fun h1 h2 h3 h4 => no_antidiag_at hR p ⟨h1, h2, h3, h4⟩
  unfold BEdge at h h'
  rcases h with ⟨hq, a, b⟩ | ⟨hq, a, b⟩ | ⟨hq, a, b⟩ | ⟨hq, a, b⟩ <;>
    rcases h' with ⟨hq', c, d⟩ | ⟨hq', c, d⟩ | ⟨hq', c, d⟩ | ⟨hq', c, d⟩ <;>
    first
      | exact hq.trans hq'.symm
      | exact absurd a d
      | exact absurd c b
      | exact (nd c a b d).elim
      | exact (nd a c d b).elim
      | exact (na c a d b).elim
      | exact (na a c b d).elim

/-- **At most one boundary edge arrives at a point** of a region. -/
theorem bEdge_in_unique {p q q' : Point} (h : BEdge R q p) (h' : BEdge R q' p) : q = q' := by
  have nd : R (p.1 - 1, p.2 - 1) → R (p.1, p.2) → ¬ R (p.1, p.2 - 1) → ¬ R (p.1 - 1, p.2) →
      False := fun h1 h2 h3 h4 => no_diag_at hR p ⟨h1, h2, h3, h4⟩
  have na : R (p.1, p.2 - 1) → R (p.1 - 1, p.2) → ¬ R (p.1 - 1, p.2 - 1) → ¬ R (p.1, p.2) →
      False := fun h1 h2 h3 h4 => no_antidiag_at hR p ⟨h1, h2, h3, h4⟩
  rw [bEdge_in_iff] at h h'
  rcases h with ⟨hq, a, b⟩ | ⟨hq, a, b⟩ | ⟨hq, a, b⟩ | ⟨hq, a, b⟩ <;>
    rcases h' with ⟨hq', c, d⟩ | ⟨hq', c, d⟩ | ⟨hq', c, d⟩ | ⟨hq', c, d⟩ <;>
    first
      | exact hq.trans hq'.symm
      | exact absurd a d
      | exact absurd c b
      | exact (na c a b d).elim
      | exact (na a c d b).elim
      | exact (nd a c b d).elim
      | exact (nd c a d b).elim

/-- **Exactly two boundary edges meet at every boundary point of a region**: one edge leaves
the point, to a point `q₁`, one edge arrives at it, from a point `q₂ ≠ q₁`, and there are no
other boundary edges at the point. -/
theorem boundary_degree_two {p : Point} (hp : BoundaryPoint R p) :
    ∃ q₁ q₂, q₁ ≠ q₂ ∧ BEdge R p q₁ ∧ BEdge R q₂ p ∧
      ∀ q, (BEdge R p q ∨ BEdge R q p) → (q = q₁ ∨ q = q₂) := by
  obtain ⟨q₁, h1⟩ := exists_bEdge_out hp
  obtain ⟨q₂, h2⟩ := exists_bEdge_in hp
  refine ⟨q₁, q₂, ?_, h1, h2, ?_⟩
  · rintro rfl
    exact h1.asymm h2
  · rintro q (h | h)
    · exact Or.inl (bEdge_out_unique hR h h1)
    · exact Or.inr (bEdge_in_unique hR h h2)

/-- A region has a boundary point. -/
theorem exists_boundaryPoint : ∃ p, BoundaryPoint R p := by
  obtain ⟨c, hc⟩ := hR.1
  obtain ⟨r, hr, _⟩ := exists_row hR.2.1 hc
  refine ⟨(r.x0, r.y), ⟨(r.x0, r.y), hr.mem ⟨rfl, Int.le_refl _, hr.1⟩, Or.inl rfl, Or.inl rfl⟩,
    ⟨(r.x0 - 1, r.y), hr.2.2.1, ?_⟩⟩
  unfold IsCorner
  dsimp only
  omega

end region

/-- The boundary points of a finite set are finitely many. -/
theorem exists_boundary_list {S : Cell → Prop}
    (hfin : ∃ cells : List Cell, ∀ c, S c → c ∈ cells) :
    ∃ pts : List Point, ∀ p, BoundaryPoint S p → p ∈ pts := by
  obtain ⟨cells, hcells⟩ := hfin
  refine ⟨cells.flatMap (fun c => [(c.1, c.2), (c.1 + 1, c.2), (c.1, c.2 + 1), (c.1 + 1, c.2 + 1)]),
    ?_⟩
  rintro ⟨px, py⟩ ⟨⟨⟨cx, cy⟩, hc, h1, h2⟩, _⟩
  dsimp only at h1 h2
  refine List.mem_flatMap.mpr ⟨(cx, cy), hcells _ hc, ?_⟩
  dsimp only
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp

end Tiling.Topo
