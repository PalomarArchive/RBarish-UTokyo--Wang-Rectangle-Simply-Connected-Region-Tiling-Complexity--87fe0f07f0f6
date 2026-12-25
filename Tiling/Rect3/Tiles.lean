module

public import Tiling.Rect3.Region
public import Tiling.Rect.Defs
import Lean.Elab.Tactic.Omega

/-!
# Tilings by the three rectangles

A placed rectangle is a triple of a width, a height and a north-west cell. Its kind is given
by its width: `A` (width `97`, height `3`), `B` (width `98`, height `2938`) or `C` (width
`122`, height `148`). This file restates a tiling of a set of cells by the three rectangles in
the form used in the proof of soundness (`Tiles`): every rectangle has one of the three sizes
and lies inside the set, every cell of the set lies in a rectangle, and two rectangles that
share a cell are equal.

For an integer `t`, row `t` consists of the cells `(x, t)`; a rectangle covers the rows from
its top line `y` to `y + h - 1`, it begins on line `y` and ends on line `y + h`.
-/

@[expose] public section

namespace Tiling.Rect3

open Tiling

/-- A placed rectangle: width, height, and north-west cell. -/
abbrev PRect := Nat × Nat × Cell

namespace PRect

/-- The width. -/
def w (r : PRect) : Nat := r.1

/-- The height. -/
def h (r : PRect) : Nat := r.2.1

/-- The first column. -/
def x (r : PRect) : Int := r.2.2.1

/-- The top line: the rectangle begins on this line, and its first row is this row. -/
def y (r : PRect) : Int := r.2.2.2

/-- The rectangle covers the row `t`. -/
def Covers (r : PRect) (t : Int) : Prop := r.y ≤ t ∧ t < r.y + r.h

/-- The cell `c` lies in the rectangle. -/
def Mem (r : PRect) (c : Cell) : Prop := InRect r.w r.h r.2.2 c

theorem mem_iff (r : PRect) (c : Cell) :
    r.Mem c ↔ (r.x ≤ c.1 ∧ c.1 < r.x + r.w) ∧ r.Covers c.2 := by
  unfold Mem InRect Covers x y w h
  constructor
  · rintro ⟨a, b, c, d⟩; exact ⟨⟨a, b⟩, c, d⟩
  · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨a, b, c, d⟩

instance (r : PRect) (t : Int) : Decidable (r.Covers t) := by
  unfold Covers; exact inferInstance

end PRect

/-- The three kinds of rectangles. -/
inductive Kd where
  | a
  | b
  | c
  deriving DecidableEq, Repr

/-- The width of a kind. -/
def Kd.width : Kd → Nat
  | .a => 97
  | .b => 98
  | .c => 122

/-- The height of a kind. -/
def Kd.height : Kd → Nat
  | .a => 3
  | .b => 2938
  | .c => 148

/-- The kind of a placed rectangle, given by its width. -/
def kindOf (r : PRect) : Kd := if r.w = 97 then .a else if r.w = 98 then .b else .c

/-- A tiling of the set `S` by the three rectangles, in the form used in the proof of
soundness. -/
structure Tiles (S : Cell → Prop) (placed : List PRect) : Prop where
  size : ∀ r ∈ placed, r.w = (kindOf r).width ∧ r.h = (kindOf r).height
  inside : ∀ r ∈ placed, ∀ c, r.Mem c → S c
  cover : ∀ c, S c → ∃ r ∈ placed, r.Mem c
  uniq : ∀ r ∈ placed, ∀ r' ∈ placed, ∀ c, r.Mem c → r'.Mem c → r = r'

theorem eq_of_pairwise_disjoint {l : List PRect}
    (h : l.Pairwise (fun t t' => ∀ c, ¬ (InRect t.1 t.2.1 t.2.2 c ∧ InRect t'.1 t'.2.1 t'.2.2 c)))
    {r r' : PRect} (hr : r ∈ l) (hr' : r' ∈ l) {c : Cell} (h1 : r.Mem c) (h2 : r'.Mem c) :
    r = r' := by
  induction l with
  | nil => simp at hr
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hr with e1 | hr1 <;> rcases List.mem_cons.mp hr' with e2 | hr2
    · rw [e1, e2]
    · subst e1; exact absurd ⟨h1, h2⟩ (h.1 r' hr2 c)
    · subst e2; exact absurd ⟨h2, h1⟩ (h.1 r hr1 c)
    · exact ih h.2 hr1 hr2

/-- A tiling by the three rectangles gives `Tiles`. -/
theorem Tiles.of_isRectTiling {S : Cell → Prop} {placed : List PRect}
    (h : IsRectTiling threeRectangles S placed) : Tiles S placed where
  size := by
    intro r hr
    have := h.1 r hr
    simp only [threeRectangles, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at this
    unfold kindOf PRect.w PRect.h
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, Kd.width, Kd.height]
  inside := fun r hr c hc => (h.2.2 c).mpr ⟨r, hr, hc⟩
  cover := fun c hc => (h.2.2 c).mp hc
  uniq := fun _ hr _ hr' _ h1 h2 => eq_of_pairwise_disjoint h.2.1 hr hr' h1 h2

namespace Tiles

variable {S : Cell → Prop} {placed : List PRect}

theorem kind_a (T : Tiles S placed) {r : PRect} (hr : r ∈ placed) (hk : kindOf r = .a) :
    r.w = 97 ∧ r.h = 3 := by
  have := T.size r hr; rw [hk] at this; exact this

theorem kind_b (T : Tiles S placed) {r : PRect} (hr : r ∈ placed) (hk : kindOf r = .b) :
    r.w = 98 ∧ r.h = 2938 := by
  have := T.size r hr; rw [hk] at this; exact this

theorem kind_c (T : Tiles S placed) {r : PRect} (hr : r ∈ placed) (hk : kindOf r = .c) :
    r.w = 122 ∧ r.h = 148 := by
  have := T.size r hr; rw [hk] at this; exact this

/-- Two rectangles of a tiling that cover a common row are equal or side by side. -/
theorem disjoint_row (T : Tiles S placed) {r r' : PRect} (hr : r ∈ placed) (hr' : r' ∈ placed)
    {t : Int} (h1 : r.Covers t) (h2 : r'.Covers t) (hne : r ≠ r') :
    r.x + r.w ≤ r'.x ∨ r'.x + r'.w ≤ r.x := by
  rcases Int.lt_or_le (r.x + r.w) (r'.x + 1) with h | h
  · left; omega
  rcases Int.lt_or_le (r'.x + r'.w) (r.x + 1) with h' | h'
  · right; omega
  exfalso
  apply hne
  have hx : r.x ≤ r'.x ∨ r'.x ≤ r.x := Int.le_total _ _
  rcases hx with hx | hx
  · exact T.uniq r hr r' hr' (r'.x, t) ((PRect.mem_iff _ _).mpr ⟨⟨hx, by omega⟩, h1⟩)
      ((PRect.mem_iff _ _).mpr ⟨⟨Int.le_refl _, by
        have := (T.size r' hr').1
        cases hk : kindOf r' <;> rw [hk] at this <;> simp only [Kd.width] at this <;> omega⟩, h2⟩)
  · exact T.uniq r hr r' hr' (r.x, t) ((PRect.mem_iff _ _).mpr ⟨⟨Int.le_refl _, by
        have := (T.size r hr).1
        cases hk : kindOf r <;> rw [hk] at this <;> simp only [Kd.width] at this <;> omega⟩, h1⟩)
      ((PRect.mem_iff _ _).mpr ⟨⟨hx, by omega⟩, h2⟩)

theorem width_pos (T : Tiles S placed) {r : PRect} (hr : r ∈ placed) : 97 ≤ r.w := by
  have := (T.size r hr).1
  cases hk : kindOf r <;> rw [hk] at this <;> simp only [Kd.width] at this <;> omega

theorem height_pos (T : Tiles S placed) {r : PRect} (hr : r ∈ placed) : 3 ≤ r.h := by
  have := (T.size r hr).2
  cases hk : kindOf r <;> rw [hk] at this <;> simp only [Kd.height] at this <;> omega

/-- Every cell of a rectangle of the tiling lies in the set. -/
theorem cell_mem (T : Tiles S placed) {r : PRect} (hr : r ∈ placed) {x t : Int}
    (hx1 : r.x ≤ x) (hx2 : x < r.x + r.w) (ht : r.Covers t) : S (x, t) :=
  T.inside r hr (x, t) ((PRect.mem_iff _ _).mpr ⟨⟨hx1, hx2⟩, ht⟩)

/-- Every cell of the set lies in a rectangle of the tiling. -/
theorem rect_of_mem (T : Tiles S placed) {x t : Int} (h : S (x, t)) :
    ∃ r ∈ placed, (r.x ≤ x ∧ x < r.x + r.w) ∧ r.Covers t := by
  obtain ⟨r, hr, hm⟩ := T.cover (x, t) h
  exact ⟨r, hr, (PRect.mem_iff _ _).mp hm⟩

/-- A rectangle of the tiling that covers the cell `(x, t)` is the only one. -/
theorem eq_of_cover (T : Tiles S placed) {r r' : PRect} (hr : r ∈ placed) (hr' : r' ∈ placed)
    {x t : Int} (h1 : r.x ≤ x ∧ x < r.x + r.w) (h1' : r.Covers t)
    (h2 : r'.x ≤ x ∧ x < r'.x + r'.w) (h2' : r'.Covers t) : r = r' :=
  T.uniq r hr r' hr' (x, t) ((PRect.mem_iff _ _).mpr ⟨h1, h1'⟩) ((PRect.mem_iff _ _).mpr ⟨h2, h2'⟩)

end Tiles

end Tiling.Rect3
