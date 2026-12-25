module

public import Tiling.Topo.Walk
import Lean.Elab.Tactic.Omega

/-!
# A discrete Jordan curve theorem by parity

Let `W` be a closed walk of cells and think of the polygon through the centers of its cells.
For a point `q = (X, Y)` (a corner of cells) let `ray W q` be the number of steps of `W` that are
vertical, between the rows `Y - 1` and `Y`, in a column `x ≥ X`: the crossings of the polygon
with the horizontal ray from `q` to the east.

* Moving `q` one unit east changes `ray W q` by the number of steps between the two cells on
  the two sides of the unit move (`ray_east`, and `ray_range` for longer moves).
* Moving `q` one unit south changes the parity of `ray W q` by the number of steps between the
  two cells on the two sides of the unit move (`ray_south`). The proof: a closed walk crosses
  the half row `{(x, Y) : x ≥ X}` an even number of times.
* Far to the east of the walk the count is `0` (`ray_far`).

Hence the parity of `ray W q` changes exactly where a unit move crosses a step of the walk. All
four corners of a cell that is not on the walk have the same parity (`cellPar`), adjacent cells
off the walk have the same parity, and so do the cells of a path that avoids the walk. The
**Jordan property** (`cellPar_eq_zero`): if the walk lies in a finite set `S` whose complement is
connected, every cell outside `S` has parity `0`.

The same function reads walks of points the other way round (`dualPar`): for a closed walk `γ`
of points along unit edges, the parity of a cell changes exactly where one passes through an
edge of `γ`: the parities of the two cells on the two sides of a unit edge and the number of
steps of `γ` along this edge add up to an even number (`dualPar_vedge`, `dualPar_hedge`).
-/

@[expose] public section

namespace Tiling.Topo

open Tiling

/-! ## Counting with `countP` -/

theorem countP_split {α : Type} (l : List α) (p q r : α → Bool)
    (h : ∀ a ∈ l, p a = (q a || r a)) (hx : ∀ a ∈ l, ¬ (q a = true ∧ r a = true)) :
    l.countP p = l.countP q + l.countP r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      (fun b hb => hx b (List.mem_cons_of_mem _ hb))
    have ha := h a (List.mem_cons_self ..)
    have hxa := hx a (List.mem_cons_self ..)
    rw [List.countP_cons, List.countP_cons, List.countP_cons, ih', ha]
    cases hq : q a <;> cases hr : r a <;> simp_all <;> omega

/-- A test for `bne` of two decided propositions, by the four cases. -/
theorem bne_decide_eq (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R] (h1 : P → ¬Q → R)
    (h2 : ¬P → Q → R) (h3 : P → Q → ¬R) (h4 : ¬P → ¬Q → ¬R) :
    (decide P != decide Q) = decide R := by
  by_cases hP : P <;> by_cases hQ : Q
  · rw [decide_eq_true hP, decide_eq_true hQ, decide_eq_false (h3 hP hQ)]; rfl
  · rw [decide_eq_true hP, decide_eq_false hQ, decide_eq_true (h1 hP hQ)]; rfl
  · rw [decide_eq_false hP, decide_eq_true hQ, decide_eq_true (h2 hP hQ)]; rfl
  · rw [decide_eq_false hP, decide_eq_false hQ, decide_eq_false (h4 hP hQ)]; rfl

/-- Counting with two tests that agree on the entries of the list gives the same number. -/
theorem countP_congr' {α : Type} (l : List α) (p q : α → Bool) (h : ∀ a ∈ l, p a = q a) :
    l.countP p = l.countP q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.countP_cons, List.countP_cons, h a (List.mem_cons_self ..),
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- A test that fails on all entries of the list counts nothing. -/
theorem countP_eq_zero' {α : Type} (l : List α) (p : α → Bool) (h : ∀ a ∈ l, p a = false) :
    l.countP p = 0 := by
  rw [List.countP_eq_zero]
  intro a ha
  simp [h a ha]

/-! ## Rays and crossings -/

/-- The step `s` is vertical, between the rows `Y - 1` and `Y`, in a column `x` with
`X₀ ≤ x < X₁`: it crosses the horizontal segment from `(X₀, Y)` to `(X₁, Y)`. -/
def vcross (Y X₀ X₁ : Int) (s : (Int × Int) × (Int × Int)) : Bool :=
  decide (s.1.1 = s.2.1 ∧ X₀ ≤ s.1.1 ∧ s.1.1 < X₁ ∧
    ((s.1.2 + 1 = Y ∧ s.2.2 = Y) ∨ (s.1.2 = Y ∧ s.2.2 + 1 = Y)))

/-- The step `s` is vertical, between the rows `q.2 - 1` and `q.2`, in a column `≥ q.1`: it
crosses the horizontal ray from the point `q` to the east. -/
def rayStep (q : Int × Int) (s : (Int × Int) × (Int × Int)) : Bool :=
  decide (s.1.1 = s.2.1 ∧ q.1 ≤ s.1.1 ∧
    ((s.1.2 + 1 = q.2 ∧ s.2.2 = q.2) ∨ (s.1.2 = q.2 ∧ s.2.2 + 1 = q.2)))

/-- The number of steps of the list `W` that cross the horizontal ray from the point `q` to the
east. Its parity is the parity of the point `q` with respect to the closed walk `W`. -/
def ray (W : List (Int × Int)) (q : Int × Int) : Nat := (steps W).countP (rayStep q)

/-- The step `s` goes between `a` and `b`, in either direction. -/
def across (a b : Int × Int) (s : (Int × Int) × (Int × Int)) : Bool :=
  decide ((s.1 = a ∧ s.2 = b) ∨ (s.1 = b ∧ s.2 = a))

/-- The number of steps of the list `W` between `a` and `b`, in either direction. -/
def crossings (W : List (Int × Int)) (a b : Int × Int) : Nat := (steps W).countP (across a b)

/-- The number of steps between two cells does not depend on their order. -/
theorem crossings_comm (W : List (Int × Int)) (a b : Int × Int) :
    crossings W a b = crossings W b a := by
  unfold crossings
  apply countP_congr'
  intro s _
  unfold across
  apply decide_eq_decide.mpr
  constructor <;> rintro (h | h) <;> first | exact Or.inl h | exact Or.inr h

/-- A list that avoids `a` has no step from or to `a`. -/
theorem crossings_eq_zero_left {W : List (Int × Int)} {a : Int × Int} (ha : a ∉ W)
    (b : Int × Int) : crossings W a b = 0 := by
  unfold crossings
  apply countP_eq_zero'
  intro s hs
  have hm := mem_of_mem_steps hs
  unfold across
  apply decide_eq_false
  rintro (⟨h1, _⟩ | ⟨_, h2⟩)
  · exact ha (h1 ▸ hm.1)
  · exact ha (h2 ▸ hm.2)

/-- A list that avoids `b` has no step from or to `b`. -/
theorem crossings_eq_zero_right {W : List (Int × Int)} {b : Int × Int} (hb : b ∉ W)
    (a : Int × Int) : crossings W a b = 0 := by
  rw [crossings_comm]; exact crossings_eq_zero_left hb a

/-- **A long horizontal move.** Moving the point from `(X₀, Y)` to `(X₁, Y)` changes the count by
the number of steps that cross the segment between them. -/
theorem ray_range (W : List (Int × Int)) (Y X₀ X₁ : Int) (h : X₀ ≤ X₁) :
    ray W (X₀, Y) = ray W (X₁, Y) + (steps W).countP (vcross Y X₀ X₁) := by
  unfold ray
  apply countP_split
  · intro s _
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := s
    unfold rayStep vcross
    rw [← Bool.decide_or]
    apply decide_eq_decide.mpr
    dsimp only
    constructor
    · intro h1; omega
    · intro h1; omega
  · intro s _
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := s
    unfold rayStep vcross
    simp only [decide_eq_true_eq]
    omega

/-- **A unit move to the east.** Moving the point from `(X, Y)` to `(X + 1, Y)` changes the count
by the number of steps between the cells `(X, Y - 1)` and `(X, Y)`, whose common side is the
unit move. -/
theorem ray_east (W : List (Int × Int)) (X Y : Int) :
    ray W (X, Y) = ray W (X + 1, Y) + crossings W (X, Y - 1) (X, Y) := by
  unfold ray crossings
  apply countP_split
  · intro s _
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := s
    unfold rayStep across
    rw [← Bool.decide_or]
    apply decide_eq_decide.mpr
    simp only [Prod.mk.injEq]
    constructor
    · intro h1; omega
    · intro h1; omega
  · intro s _
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := s
    unfold rayStep across
    simp only [decide_eq_true_eq, Prod.mk.injEq]
    omega

/-- **A unit move to the south.** Along a closed walk, the counts at `(X, Y)` and `(X, Y + 1)`
and the number of steps between the cells `(X - 1, Y)` and `(X, Y)`, whose common side is the
unit move, add up to an even number. The reason: the steps between the half row
`{(x, Y) : x ≥ X}` and its complement are exactly the steps counted by these three numbers. -/
theorem ray_south {W : List (Int × Int)} (hW : IsClosed W) (hw : IsWalk W) (X Y : Int) :
    (ray W (X, Y) + ray W (X, Y + 1) + crossings W (X - 1, Y) (X, Y)) % 2 = 0 := by
  have heven := countP_change_closed (fun c : Int × Int => decide (c.2 = Y ∧ X ≤ c.1)) hW
  have h1 : (steps W).countP (fun s => decide (s.1.2 = Y ∧ X ≤ s.1.1) !=
      decide (s.2.2 = Y ∧ X ≤ s.2.1)) =
      (steps W).countP (fun s => rayStep (X, Y) s || rayStep (X, Y + 1) s) +
        (steps W).countP (across (X - 1, Y) (X, Y)) := by
    apply countP_split
    · intro s hs
      have adj := hw s hs
      obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := s
      unfold Adjacent at adj
      unfold rayStep across
      dsimp only at adj ⊢
      simp only [Prod.mk.injEq, ← Bool.decide_or]
      rcases adj with ⟨h0, h | h⟩ | ⟨h0, h | h⟩ <;> apply bne_decide_eq <;> intro h1 h2 <;> omega
    · intro s hs
      have adj := hw s hs
      obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := s
      unfold Adjacent at adj
      unfold rayStep across
      dsimp only at adj ⊢
      simp only [Bool.or_eq_true, decide_eq_true_eq, Prod.mk.injEq]
      omega
  have h2 : (steps W).countP (fun s => rayStep (X, Y) s || rayStep (X, Y + 1) s) =
      ray W (X, Y) + ray W (X, Y + 1) := by
    unfold ray
    apply countP_split
    · intro s _; rfl
    · intro s _
      obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := s
      unfold rayStep
      simp only [decide_eq_true_eq]
      omega
  unfold crossings
  rw [← h2, ← h1]
  exact heven

/-- **Far to the east** of a list the count is `0`. -/
theorem ray_far {W : List (Int × Int)} {X : Int} (h : ∀ c ∈ W, c.1 < X) (Y : Int) :
    ray W (X, Y) = 0 := by
  unfold ray
  apply countP_eq_zero'
  intro s hs
  have := h s.1 (mem_of_mem_steps hs).1
  unfold rayStep
  apply decide_eq_false
  dsimp only
  omega

/-! ## Parities of cells off a closed walk -/

/-- The parity of the cell `c` with respect to the closed walk `W`: the parity of the count at
its north-west corner. For a cell off the walk, all four corners have this parity. -/
def cellPar (W : List (Int × Int)) (c : Cell) : Nat := ray W c % 2

section offWalk

variable {W : List (Int × Int)} (hW : IsClosed W) (hw : IsWalk W)
include hW hw

/-- The four corners of a cell off a closed walk have the same parity. -/
theorem corners_of_not_mem {c : Cell} (hc : c ∉ W) :
    ray W (c.1 + 1, c.2) % 2 = cellPar W c ∧ ray W (c.1, c.2 + 1) % 2 = cellPar W c ∧
      ray W (c.1 + 1, c.2 + 1) % 2 = cellPar W c := by
  obtain ⟨x, y⟩ := c
  unfold cellPar
  dsimp only at hc ⊢
  have e1 := ray_east W x y
  have z1 : crossings W (x, y - 1) (x, y) = 0 := crossings_eq_zero_right hc _
  have e2 := ray_east W x (y + 1)
  have z2 : crossings W (x, y + 1 - 1) (x, y + 1) = 0 := by
    have : (x, y + 1 - 1) = (x, y) := by simp
    rw [this]; exact crossings_eq_zero_left hc _
  have e3 := ray_south hW hw x y
  have z3 : crossings W (x - 1, y) (x, y) = 0 := crossings_eq_zero_right hc _
  omega

/-- Adjacent cells off a closed walk have the same parity. -/
theorem cellPar_adjacent {c d : Cell} (hc : c ∉ W) (hd : d ∉ W) (adj : Adjacent c d) :
    cellPar W c = cellPar W d := by
  obtain ⟨x, y⟩ := c
  obtain ⟨x', y'⟩ := d
  unfold Adjacent at adj
  dsimp only at adj
  have hc' := corners_of_not_mem hW hw hc
  have hd' := corners_of_not_mem hW hw hd
  dsimp only at hc' hd'
  rcases adj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · -- `d` south of `c`
    subst h1; subst h2
    unfold cellPar at hc' ⊢; exact hc'.2.1.symm
  · -- `d` north of `c`
    subst h1; subst h2
    unfold cellPar at hd' ⊢; exact hd'.2.1
  · -- `d` east of `c`
    subst h1; subst h2
    unfold cellPar at hc' ⊢; exact hc'.1.symm
  · -- `d` west of `c`
    subst h1; subst h2
    unfold cellPar at hd' ⊢; exact hd'.1

/-- Along a path that avoids a closed walk the parity of cells is constant. -/
theorem cellPar_joined {T : Cell → Prop} (hT : ∀ c, T c → c ∉ W) {a b : Cell}
    (h : Joined T a b) (ha : a ∉ W) : cellPar W a = cellPar W b := by
  induction h with
  | refl => rfl
  | @step d e path adj mem ih =>
    have hd : d ∉ W := Joined.mem_of_mem path (fun c => c ∉ W) hT ha
    exact (ih).trans (cellPar_adjacent hW hw hd (hT e mem) adj)

/-- **The Jordan property.** If a closed walk lies in a finite set `S` whose complement is
connected, every cell outside `S` has parity `0`. -/
theorem cellPar_eq_zero (S : Cell → Prop) (hWS : ∀ c ∈ W, S c)
    (hfin : ∃ cells : List Cell, ∀ c, S c → c ∈ cells) (hcompl : Connected (fun c => ¬ S c))
    {c : Cell} (hc : ¬ S c) : cellPar W c = 0 := by
  obtain ⟨cells, hcells⟩ := hfin
  obtain ⟨M, hM⟩ := exists_bound cells
  have he : ¬ S (M, 0) := by
    intro hs
    have := hM _ (hcells _ hs)
    dsimp only at this
    omega
  have hpath := hcompl c (M, 0) hc he
  have hT : ∀ d, ¬ S d → d ∉ W := fun d hd hdW => hd (hWS d hdW)
  rw [cellPar_joined hW hw hT hpath (hT c hc)]
  unfold cellPar
  rw [ray_far (fun d hd => (hM d (hcells d (hWS d hd))).2.1)]

/-- The Jordan property, for the four corners of a cell outside `S`. -/
theorem ray_corners_eq_zero (S : Cell → Prop) (hWS : ∀ c ∈ W, S c)
    (hfin : ∃ cells : List Cell, ∀ c, S c → c ∈ cells) (hcompl : Connected (fun c => ¬ S c))
    {c : Cell} (hc : ¬ S c) :
    ray W c % 2 = 0 ∧ ray W (c.1 + 1, c.2) % 2 = 0 ∧ ray W (c.1, c.2 + 1) % 2 = 0 ∧
      ray W (c.1 + 1, c.2 + 1) % 2 = 0 := by
  have h0 := cellPar_eq_zero hW hw S hWS hfin hcompl hc
  have hcW : c ∉ W := fun h => hc (hWS c h)
  have := corners_of_not_mem hW hw hcW
  unfold cellPar at h0 this
  omega

end offWalk

/-! ## The dual reading: closed walks of points and parities of cells -/

/-- The parity of the cell `c` with respect to a list `γ` of points: the parity of the number of
steps of `γ` along vertical unit edges `(X, c.2) – (X, c.2 + 1)` with `X > c.1`, that is, of the
crossings of `γ` with the horizontal ray from the center of `c` to the east. -/
def dualPar (γ : List Point) (c : Cell) : Nat := ray γ (c.1 + 1, c.2 + 1) % 2

/-- Passing from a cell to its east neighbor changes the parity by the number of steps of `γ`
along the common side, the unit edge from `(c.1 + 1, c.2)` to `(c.1 + 1, c.2 + 1)`. -/
theorem dualPar_east (γ : List Point) (c : Cell) :
    dualPar γ c =
      (dualPar γ (c.1 + 1, c.2) + crossings γ (c.1 + 1, c.2) (c.1 + 1, c.2 + 1)) % 2 := by
  unfold dualPar
  have e := ray_east γ (c.1 + 1) (c.2 + 1)
  have : (c.1 + 1, c.2 + 1 - 1) = (c.1 + 1, c.2) := by simp
  rw [this] at e
  dsimp only
  omega

/-- Along a closed walk of points, passing from a cell to its south neighbor changes the parity
by the number of steps of `γ` along the common side, the unit edge from `(c.1, c.2 + 1)` to
`(c.1 + 1, c.2 + 1)`. -/
theorem dualPar_south {γ : List Point} (hγ : IsClosed γ) (hw : IsWalk γ) (c : Cell) :
    dualPar γ (c.1, c.2 + 1) =
      (dualPar γ c + crossings γ (c.1, c.2 + 1) (c.1 + 1, c.2 + 1)) % 2 := by
  unfold dualPar
  have e := ray_south hγ hw (c.1 + 1) (c.2 + 1)
  have : (c.1 + 1 - 1, c.2 + 1) = (c.1, c.2 + 1) := by simp
  rw [this] at e
  dsimp only
  omega

/-- Far to the east of a list of points the parity of cells is `0`. -/
theorem dualPar_far {γ : List Point} {c : Cell} (h : ∀ p ∈ γ, p.1 ≤ c.1) : dualPar γ c = 0 := by
  unfold dualPar
  rw [ray_far (fun p hp => by have := h p hp; omega)]

/-- A parity is `0` or `1`. -/
theorem dualPar_lt_two (γ : List Point) (c : Cell) : dualPar γ c < 2 :=
  Nat.mod_lt _ (by decide)

/-- If neither direction of the edge between `a` and `b` is a step of the list, the list does
not cross it. -/
theorem crossings_eq_zero_of_not_mem {W : List (Int × Int)} {a b : Int × Int}
    (h1 : (a, b) ∉ steps W) (h2 : (b, a) ∉ steps W) : crossings W a b = 0 := by
  unfold crossings
  apply countP_eq_zero'
  rintro ⟨s1, s2⟩ hs
  unfold across
  apply decide_eq_false
  dsimp only
  rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
  · rw [e1, e2] at hs; exact h1 hs
  · rw [e1, e2] at hs; exact h2 hs

/-- The two cells on the two sides of a vertical unit edge: their parities and the number of
steps of the list along the edge add up to an even number. -/
theorem dualPar_vedge (γ : List Point) (X Y : Int) :
    (dualPar γ (X - 1, Y) + dualPar γ (X, Y) + crossings γ (X, Y) (X, Y + 1)) % 2 = 0 := by
  have h := dualPar_east γ (X - 1, Y)
  dsimp only at h
  have e : X - 1 + 1 = X := by omega
  rw [e] at h
  have := dualPar_lt_two γ (X, Y)
  omega

/-- The two cells on the two sides of a horizontal unit edge: their parities and the number of
steps of a closed walk along the edge add up to an even number. -/
theorem dualPar_hedge {γ : List Point} (hγ : IsClosed γ) (hw : IsWalk γ) (X Y : Int) :
    (dualPar γ (X, Y - 1) + dualPar γ (X, Y) + crossings γ (X, Y) (X + 1, Y)) % 2 = 0 := by
  have h := dualPar_south hγ hw (X, Y - 1)
  dsimp only at h
  have e : Y - 1 + 1 = Y := by omega
  rw [e] at h
  have := dualPar_lt_two γ (X, Y - 1)
  omega

end Tiling.Topo
