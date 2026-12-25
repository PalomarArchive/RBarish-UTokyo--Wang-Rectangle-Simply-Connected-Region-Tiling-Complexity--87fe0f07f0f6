module

public import Tiling.Rect2.FreeProd
public import Tiling.Rect2.Components
import Lean.Elab.Tactic.Omega

/-!
# A bar and a second rectangle: tilings with labels

The two tiles are the *bar* `m × 1` and the *slab* `r × s`, with `m ≥ 2` and `s ≥ 2`. A slab is
the union of `r` *posts*, its columns; the *pieces* of a tiling are its bars and the posts of
its slabs.

A *point* `(x, y)` is the lower left corner of the cell `(x, y)` (the second coordinate is read
as increasing to the north). The east edge at a point `(x, y)` separates the cells `(x, y)` and
`(x, y - 1)`, and the north edge at `(x, y)` separates the cells `(x, y)` and `(x - 1, y)`. An
edge of a set `D` is an *edge of a tiling* of `D` if it does not lie inside a piece: an east
edge is an edge of the tiling unless its two cells belong to the same slab (`HEdge`), and a
north edge unless its two cells belong to the same bar (`VEdge`).

A *labeling* of a tiling assigns to every point an element of the group
`⟨H, V | H^m = V^s = 1⟩` such that the label is multiplied by `H` along every edge of the tiling
that leads to the east and by `V` along every edge of the tiling that leads to the north. A
tiling together with a labeling is a *labeled tiling* (`LTiling`). For a tiling of a region a
labeling exists and its values on the boundary are determined by the region up to a common
factor on the left; this file and the following ones use only the rules, so that their results
hold for every finite set that has a labeled tiling.

This file contains the definitions and the propagation of labels along the sides of bars and
posts.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-- The sizes of the two tiles: the bar `m × 1` and the slab `r × s`. -/
abbrev barSizes (m r s : Nat) : List (Nat × Nat) := [(m, 1), (r, s)]

/-- The point `(x, y)` is a point of `D`: a corner of a cell of `D`. -/
def IsPoint (D : Cell → Prop) (x y : Int) : Prop :=
  D (x, y) ∨ D (x - 1, y) ∨ D (x - 1, y - 1) ∨ D (x, y - 1)

/-- The point `(x, y)` is an inner point of `D`: the four cells at it belong to `D`. -/
def IsInner (D : Cell → Prop) (x y : Int) : Prop :=
  D (x, y) ∧ D (x - 1, y) ∧ D (x - 1, y - 1) ∧ D (x, y - 1)

/-- The point `(x, y)` is a boundary point of `D`: a point of `D` that is not an inner point. -/
def IsBoundaryPoint (D : Cell → Prop) (x y : Int) : Prop := IsPoint D x y ∧ ¬ IsInner D x y

/-- The east edge at the point `(x, y)` is an edge of the tiling: one of its two cells belongs
to `D`, and the two cells do not belong to the same slab. -/
def HEdge (D : Cell → Prop) (r s : Nat) (placed : List (Nat × Nat × Cell)) (x y : Int) : Prop :=
  (D (x, y) ∨ D (x, y - 1)) ∧
    ¬ ∃ q, (r, s, q) ∈ placed ∧ InRect r s q (x, y) ∧ InRect r s q (x, y - 1)

/-- The north edge at the point `(x, y)` is an edge of the tiling: one of its two cells belongs
to `D`, and the two cells do not belong to the same bar. -/
def VEdge (D : Cell → Prop) (m : Nat) (placed : List (Nat × Nat × Cell)) (x y : Int) : Prop :=
  (D (x, y) ∨ D (x - 1, y)) ∧
    ¬ ∃ q, (m, 1, q) ∈ placed ∧ InRect m 1 q (x, y) ∧ InRect m 1 q (x - 1, y)

/-- A labeled tiling of `D` by bars `m × 1` and slabs `r × s`: a tiling together with a map from
the points to the group `⟨H, V | H^m = V^s = 1⟩` that is multiplied by `H` along every edge of
the tiling to the east and by `V` along every edge of the tiling to the north. -/
structure LTiling (m r s : Nat) (D : Cell → Prop) where
  /-- The tiles. -/
  placed : List (Nat × Nat × Cell)
  /-- The labels of the points. -/
  lam : Cell → FP m s
  /-- The tiles form a tiling of `D`. -/
  tiling : IsRectTiling (barSizes m r s) D placed
  /-- The rule along the edges of the tiling that lead to the east. -/
  hrule : ∀ x y, HEdge D r s placed x y → lam (x + 1, y) = (lam (x, y)).hz 1
  /-- The rule along the edges of the tiling that lead to the north. -/
  vrule : ∀ x y, VEdge D m placed x y → lam (x, y + 1) = (lam (x, y)).vz 1

/-- The tiling has a post at `(x, y₀)`: the column `x` of a slab whose lowest row is `y₀`. -/
def HasPost (r s : Nat) (placed : List (Nat × Nat × Cell)) (x y₀ : Int) : Prop :=
  ∃ q, (r, s, q) ∈ placed ∧ q.2 = y₀ ∧ q.1 ≤ x ∧ x < q.1 + r

/-- The tiling has a pile at `(x₀, y₀)`: the bars at `(x₀, y₀ + j)` for `0 ≤ j < s`. -/
def HasPile (m s : Nat) (placed : List (Nat × Nat × Cell)) (x₀ y₀ : Int) : Prop :=
  ∀ j : Int, 0 ≤ j → j < s → (m, 1, (x₀, y₀ + j)) ∈ placed

theorem isPoint_of_inner {D : Cell → Prop} {x y : Int} (h : IsInner D x y) : IsPoint D x y :=
  Or.inl h.1

/-- A point of `D` whose height exceeds the heights of all boundary points is an inner point. -/
theorem inner_of_gt {m s : Nat} {D : Cell → Prop} {lam : Cell → FP m s} {M : Nat}
    (hM : ∀ x y, IsBoundaryPoint D x y → (lam (x, y)).len ≤ M) {x y : Int}
    (hp : IsPoint D x y) (h : M < (lam (x, y)).len) : IsInner D x y := by
  apply Classical.byContradiction
  intro hn
  have := hM x y ⟨hp, hn⟩
  omega

namespace LTiling

variable {m r s : Nat} {D : Cell → Prop} (T : LTiling m r s D)

/-- A bar and a slab of a tiling do not share a cell. -/
theorem bar_ne_slab (hs : 2 ≤ s) {q q' : Cell} (hq : (m, 1, q) ∈ T.placed)
    (hq' : (r, s, q') ∈ T.placed) {c : Cell} (hc : InRect m 1 q c) (hc' : InRect r s q' c) :
    False := by
  have e := tiling_eq_of_covers T.tiling hq hq' hc hc'
  have := congrArg (fun t => t.2.1) e
  dsimp only at this
  omega

/-- Every tile is a bar or a slab. -/
theorem bar_or_slab {t : Nat × Nat × Cell} (ht : t ∈ T.placed) :
    t = (m, 1, t.2.2) ∨ t = (r, s, t.2.2) := by
  have h := tiling_size T.tiling ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨t1, t2, t3⟩ := t
  rcases h with e | e
  · exact Or.inl (by cases e; rfl)
  · exact Or.inr (by cases e; rfl)

/-- Every cell of `D` lies in a bar or in a slab. -/
theorem cover {c : Cell} (hc : D c) :
    (∃ q, (m, 1, q) ∈ T.placed ∧ InRect m 1 q c) ∨
      (∃ q, (r, s, q) ∈ T.placed ∧ InRect r s q c) := by
  obtain ⟨t, ht, hct⟩ := tiling_cover T.tiling hc
  rcases T.bar_or_slab ht with e | e
  · exact Or.inl ⟨t.2.2, by rw [← e]; exact ht, by rw [e] at hct; exact hct⟩
  · exact Or.inr ⟨t.2.2, by rw [← e]; exact ht, by rw [e] at hct; exact hct⟩

/-! ### Edges of the tiling on the sides of the pieces -/

/-- The east edge at `(x, y)` is an edge of the tiling if the cell above it lies in a bar. -/
theorem hedge_above (hs : 2 ≤ s) {q : Cell} (hq : (m, 1, q) ∈ T.placed) {x y : Int}
    (hc : InRect m 1 q (x, y)) : HEdge D r s T.placed x y :=
  ⟨Or.inl (tiling_mem T.tiling hq hc), fun ⟨_, hq', h1, _⟩ => T.bar_ne_slab hs hq hq' hc h1⟩

/-- The east edge at `(x, y)` is an edge of the tiling if the cell below it lies in a bar. -/
theorem hedge_below (hs : 2 ≤ s) {q : Cell} (hq : (m, 1, q) ∈ T.placed) {x y : Int}
    (hc : InRect m 1 q (x, y - 1)) : HEdge D r s T.placed x y :=
  ⟨Or.inr (tiling_mem T.tiling hq hc), fun ⟨_, hq', _, h2⟩ => T.bar_ne_slab hs hq hq' hc h2⟩

/-- The north edge at `(x, y)` is an edge of the tiling if the cell to the east of it lies in a
slab. -/
theorem vedge_east (hs : 2 ≤ s) {q : Cell} (hq : (r, s, q) ∈ T.placed) {x y : Int}
    (hc : InRect r s q (x, y)) : VEdge D m T.placed x y :=
  ⟨Or.inl (tiling_mem T.tiling hq hc), fun ⟨_, hq', h1, _⟩ => T.bar_ne_slab hs hq' hq h1 hc⟩

/-- The north edge at `(x, y)` is an edge of the tiling if the cell to the west of it lies in a
slab. -/
theorem vedge_west (hs : 2 ≤ s) {q : Cell} (hq : (r, s, q) ∈ T.placed) {x y : Int}
    (hc : InRect r s q (x - 1, y)) : VEdge D m T.placed x y :=
  ⟨Or.inr (tiling_mem T.tiling hq hc), fun ⟨_, hq', _, h2⟩ => T.bar_ne_slab hs hq' hq h2 hc⟩

/-- The left side of a bar is an edge of the tiling. -/
theorem vedge_bar_left (hm : 0 < m) {x y : Int} (hq : (m, 1, (x, y)) ∈ T.placed) :
    VEdge D m T.placed x y := by
  have hc : InRect m 1 (x, y) (x, y) := by unfold InRect; dsimp only; omega
  refine ⟨Or.inl (tiling_mem T.tiling hq hc), fun ⟨q', hq', h1, h2⟩ => ?_⟩
  have e := tiling_eq_of_covers T.tiling hq hq' hc h1
  have e' : q' = (x, y) := (congrArg (fun t => t.2.2) e).symm
  rw [e'] at h2
  unfold InRect at h2
  dsimp only at h2
  omega

/-- The right side of a bar is an edge of the tiling. -/
theorem vedge_bar_right (hm : 0 < m) {x y : Int} (hq : (m, 1, (x, y)) ∈ T.placed) :
    VEdge D m T.placed (x + m) y := by
  have hc : InRect m 1 (x, y) (x + m - 1, y) := by unfold InRect; dsimp only; omega
  refine ⟨Or.inr (tiling_mem T.tiling hq hc), fun ⟨q', hq', h1, h2⟩ => ?_⟩
  have e := tiling_eq_of_covers T.tiling hq hq' hc h2
  have e' : q' = (x, y) := (congrArg (fun t => t.2.2) e).symm
  rw [e'] at h1
  unfold InRect at h1
  dsimp only at h1
  omega

/-- The bottom side of a slab consists of edges of the tiling. -/
theorem hedge_slab_bottom (hs : 0 < s) {q : Cell} (hq : (r, s, q) ∈ T.placed) {x : Int}
    (h1 : q.1 ≤ x) (h2 : x < q.1 + r) : HEdge D r s T.placed x q.2 := by
  have hc : InRect r s q (x, q.2) := by unfold InRect; dsimp only; omega
  refine ⟨Or.inl (tiling_mem T.tiling hq hc), fun ⟨q', hq', h1', h2'⟩ => ?_⟩
  have e := tiling_eq_of_covers T.tiling hq hq' hc h1'
  have e' : q' = q := (congrArg (fun t => t.2.2) e).symm
  rw [e'] at h2'
  unfold InRect at h2'
  dsimp only at h2'
  omega

/-- The top side of a slab consists of edges of the tiling. -/
theorem hedge_slab_top (hs : 0 < s) {q : Cell} (hq : (r, s, q) ∈ T.placed) {x : Int}
    (h1 : q.1 ≤ x) (h2 : x < q.1 + r) : HEdge D r s T.placed x (q.2 + s) := by
  have hc : InRect r s q (x, q.2 + s - 1) := by unfold InRect; dsimp only; omega
  refine ⟨Or.inr (tiling_mem T.tiling hq hc), fun ⟨q', hq', h1', h2'⟩ => ?_⟩
  have e := tiling_eq_of_covers T.tiling hq hq' hc h2'
  have e' : q' = q := (congrArg (fun t => t.2.2) e).symm
  rw [e'] at h1'
  unfold InRect at h1'
  dsimp only at h1'
  omega

/-- A north edge of `D` that is not an edge of the tiling lies inside a bar. -/
theorem bar_of_not_vedge {x y : Int} (h : ¬ VEdge D m T.placed x y)
    (hD : D (x, y) ∨ D (x - 1, y)) :
    ∃ q, (m, 1, q) ∈ T.placed ∧ InRect m 1 q (x, y) ∧ InRect m 1 q (x - 1, y) :=
  Classical.byContradiction fun hn => h ⟨hD, hn⟩

/-- An east edge of `D` that is not an edge of the tiling lies inside a post. -/
theorem slab_of_not_hedge {x y : Int} (h : ¬ HEdge D r s T.placed x y)
    (hD : D (x, y) ∨ D (x, y - 1)) :
    ∃ q, (r, s, q) ∈ T.placed ∧ InRect r s q (x, y) ∧ InRect r s q (x, y - 1) :=
  Classical.byContradiction fun hn => h ⟨hD, hn⟩

/-! ### Labels along runs of edges -/

/-- The labels along a horizontal run of edges of the tiling. -/
theorem lam_hrun {y x₀ x₁ : Int} (h : ∀ x, x₀ ≤ x → x < x₁ → HEdge D r s T.placed x y) :
    ∀ x, x₀ ≤ x → x ≤ x₁ → T.lam (x, y) = (T.lam (x₀, y)).hz (x - x₀) := by
  have key : ∀ k : Nat, x₀ + k ≤ x₁ → T.lam (x₀ + k, y) = (T.lam (x₀, y)).hz k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [show x₀ + ((0 : Nat) : Int) = x₀ by omega, show ((0 : Nat) : Int) = 0 by rfl, FP.hz_zero]
    | succ k ih =>
      intro hk
      have h1 := T.hrule (x₀ + k) y (h (x₀ + k) (by omega) (by omega))
      rw [ih (by omega), FP.hz_add] at h1
      rw [show x₀ + ((k + 1 : Nat) : Int) = x₀ + k + 1 by omega,
        show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega]
      exact h1
  intro x hx0 hx1
  have h2 := key (x - x₀).toNat (by omega)
  rw [show x₀ + (((x - x₀).toNat : Nat) : Int) = x by omega,
    show (((x - x₀).toNat : Nat) : Int) = x - x₀ by omega] at h2
  exact h2

/-- The labels along a vertical run of edges of the tiling. -/
theorem lam_vrun {x y₀ y₁ : Int} (h : ∀ y, y₀ ≤ y → y < y₁ → VEdge D m T.placed x y) :
    ∀ y, y₀ ≤ y → y ≤ y₁ → T.lam (x, y) = (T.lam (x, y₀)).vz (y - y₀) := by
  have key : ∀ k : Nat, y₀ + k ≤ y₁ → T.lam (x, y₀ + k) = (T.lam (x, y₀)).vz k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [show y₀ + ((0 : Nat) : Int) = y₀ by omega, show ((0 : Nat) : Int) = 0 by rfl, FP.vz_zero]
    | succ k ih =>
      intro hk
      have h1 := T.vrule x (y₀ + k) (h (y₀ + k) (by omega) (by omega))
      rw [ih (by omega), FP.vz_add] at h1
      rw [show y₀ + ((k + 1 : Nat) : Int) = y₀ + k + 1 by omega,
        show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega]
      exact h1
  intro y hy0 hy1
  have h2 := key (y - y₀).toNat (by omega)
  rw [show y₀ + (((y - y₀).toNat : Nat) : Int) = y by omega,
    show (((y - y₀).toNat : Nat) : Int) = y - y₀ by omega] at h2
  exact h2

/-! ### Labels on the sides of a bar -/

/-- The labels on the bottom side of a bar. -/
theorem lam_bar_bottom (hs : 2 ≤ s) {x₀ y₀ : Int} (hq : (m, 1, (x₀, y₀)) ∈ T.placed) (x : Int)
    (h1 : x₀ ≤ x) (h2 : x ≤ x₀ + m) : T.lam (x, y₀) = (T.lam (x₀, y₀)).hz (x - x₀) :=
  T.lam_hrun (x₁ := x₀ + m)
    (fun x' h1' h2' => T.hedge_above hs hq (by unfold InRect; dsimp only; omega)) x h1 h2

/-- The labels on the top side of a bar. -/
theorem lam_bar_top (hs : 2 ≤ s) {x₀ y₀ : Int} (hq : (m, 1, (x₀, y₀)) ∈ T.placed) (x : Int)
    (h1 : x₀ ≤ x) (h2 : x ≤ x₀ + m) :
    T.lam (x, y₀ + 1) = (T.lam (x₀, y₀ + 1)).hz (x - x₀) :=
  T.lam_hrun (x₁ := x₀ + m)
    (fun x' h1' h2' => T.hedge_below hs hq (by unfold InRect; dsimp only; omega)) x h1 h2

/-- The labels at the two ends of the left side of a bar. -/
theorem lam_bar_left (hm : 0 < m) {x₀ y₀ : Int} (hq : (m, 1, (x₀, y₀)) ∈ T.placed) :
    T.lam (x₀, y₀ + 1) = (T.lam (x₀, y₀)).vz 1 :=
  T.vrule x₀ y₀ (T.vedge_bar_left hm hq)

/-- The labels at the two ends of the right side of a bar. -/
theorem lam_bar_right (hm : 0 < m) {x₀ y₀ : Int} (hq : (m, 1, (x₀, y₀)) ∈ T.placed) :
    T.lam (x₀ + m, y₀ + 1) = (T.lam (x₀ + m, y₀)).vz 1 :=
  T.vrule (x₀ + m) y₀ (T.vedge_bar_right hm hq)

/-! ### Labels on the sides of a post -/

/-- The labels on the left side of a post. -/
theorem lam_post_left (hs : 2 ≤ s) {x y₀ : Int} (hp : HasPost r s T.placed x y₀) (y : Int)
    (h1 : y₀ ≤ y) (h2 : y ≤ y₀ + s) : T.lam (x, y) = (T.lam (x, y₀)).vz (y - y₀) := by
  obtain ⟨q, hq, e, hx1, hx2⟩ := hp
  exact T.lam_vrun (y₁ := y₀ + s)
    (fun y' h1' h2' => T.vedge_east hs hq (by unfold InRect; dsimp only; omega)) y h1 h2

/-- The labels on the right side of a post. -/
theorem lam_post_right (hs : 2 ≤ s) {x y₀ : Int} (hp : HasPost r s T.placed x y₀) (y : Int)
    (h1 : y₀ ≤ y) (h2 : y ≤ y₀ + s) : T.lam (x + 1, y) = (T.lam (x + 1, y₀)).vz (y - y₀) := by
  obtain ⟨q, hq, e, hx1, hx2⟩ := hp
  exact T.lam_vrun (y₁ := y₀ + s)
    (fun y' h1' h2' => T.vedge_west hs hq (by unfold InRect; dsimp only; omega)) y h1 h2

/-- The labels at the two ends of the bottom side of a post. -/
theorem lam_post_bottom (hs : 2 ≤ s) {x y₀ : Int} (hp : HasPost r s T.placed x y₀) :
    T.lam (x + 1, y₀) = (T.lam (x, y₀)).hz 1 := by
  obtain ⟨q, hq, e, hx1, hx2⟩ := hp
  rw [← e]
  exact T.hrule x q.2 (T.hedge_slab_bottom (by omega) hq hx1 hx2)

/-- The labels at the two ends of the top side of a post. -/
theorem lam_post_top (hs : 2 ≤ s) {x y₀ : Int} (hp : HasPost r s T.placed x y₀) :
    T.lam (x + 1, y₀ + s) = (T.lam (x, y₀ + s)).hz 1 := by
  obtain ⟨q, hq, e, hx1, hx2⟩ := hp
  rw [← e]
  exact T.hrule x (q.2 + s) (T.hedge_slab_top (by omega) hq hx1 hx2)

/-- The cells of a post belong to `D`. -/
theorem post_mem {x y₀ : Int} (hp : HasPost r s T.placed x y₀) {y : Int} (h1 : y₀ ≤ y)
    (h2 : y < y₀ + s) : D (x, y) := by
  obtain ⟨q, hq, e, hx1, hx2⟩ := hp
  exact tiling_mem T.tiling hq (by unfold Covers InRect; dsimp only; omega)

/-- The cells of a bar belong to `D`. -/
theorem bar_mem {x₀ y₀ : Int} (hq : (m, 1, (x₀, y₀)) ∈ T.placed) {x : Int} (h1 : x₀ ≤ x)
    (h2 : x < x₀ + m) : D (x, y₀) :=
  tiling_mem T.tiling hq (by unfold Covers InRect; dsimp only; omega)

/-- The labels in the box of a pile, from the label `c` of its lower left corner: the point
`(x₀ + i, y₀ + j)` has the label `c V^j H^i`. -/
theorem lam_pile (hm : 2 ≤ m) (hs : 2 ≤ s) {x₀ y₀ : Int} (hp : HasPile m s T.placed x₀ y₀)
    (x y : Int) (hx1 : x₀ ≤ x) (hx2 : x ≤ x₀ + m) (hy1 : y₀ ≤ y) (hy2 : y ≤ y₀ + s) :
    T.lam (x, y) = ((T.lam (x₀, y₀)).vz (y - y₀)).hz (x - x₀) := by
  have hleft : ∀ y', y₀ ≤ y' → y' ≤ y₀ + s → T.lam (x₀, y') = (T.lam (x₀, y₀)).vz (y' - y₀) :=
    T.lam_vrun (y₁ := y₀ + s) (fun y' h1 h2 => by
      have := hp (y' - y₀) (by omega) (by omega)
      rw [show y₀ + (y' - y₀) = y' by omega] at this
      exact T.vedge_bar_left (by omega) this)
  by_cases hy : y < y₀ + s
  · have hb := hp (y - y₀) (by omega) (by omega)
    rw [show y₀ + (y - y₀) = y by omega] at hb
    rw [T.lam_bar_bottom hs hb x hx1 hx2, hleft y hy1 hy2]
  · have hb := hp (y - 1 - y₀) (by omega) (by omega)
    rw [show y₀ + (y - 1 - y₀) = y - 1 by omega] at hb
    have h1 := T.lam_bar_top hs hb x hx1 hx2
    rw [show y - 1 + 1 = y by omega] at h1
    rw [h1, hleft y hy1 hy2]

end LTiling

end Tiling.Rect2
