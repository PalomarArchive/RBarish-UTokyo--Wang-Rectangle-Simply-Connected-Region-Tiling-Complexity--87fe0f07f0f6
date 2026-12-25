module

public import Tiling.Rect2.BarDefs
public import Tiling.Topo.Potential
public import Tiling.Topo.BoundaryWalk
import Lean.Elab.Tactic.Omega

/-!
# Labels of a tiling of a region

Every tiling of a region by bars `m × 1` and slabs `r × s` has a labeling with values in the
group `⟨H, V | H^m = V^s = 1⟩` that takes the value `1` at a given point
(`exists_ltiling`), and two labelings of tilings of the same region that agree at one boundary
point agree at all boundary points (`LTiling.boundary_agree`).

**Existence.** Every unit edge of the region gets an element of the group of permutations of
the normal forms (`Perm`, `permGroup`, acting on the right): an edge of the tiling gets the right
multiplication by `H` or by `V`, an edge inside a bar, `i` cells from its left end, gets the
right multiplication by `H^(-i) V H^i`, and an edge inside a slab, `j` cells above its bottom,
gets `V^(-j) H V^j`. This labeling is flat at every cell, because around a cell of a bar one
reads `H · H^(-(i+1)) V H^(i+1) = H^(-i) V H^i · H`, and likewise for a slab. The existence of
potentials on regions then gives a function on the points; applied to the identity element it
gives the labels.

**Uniqueness on the boundary.** Every boundary edge of `D` is an edge of every tiling, and the
boundary points are joined by walks along boundary edges; along such a walk the labels are
multiplied by `H^(±1)` or `V^(±1)` (`bmove`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-! ### Permutations -/

/-- A permutation of a type, given with its inverse. -/
structure Perm (α : Type) where
  /-- The map. -/
  f : α → α
  /-- The inverse map. -/
  g : α → α
  fg : ∀ x, f (g x) = x
  gf : ∀ x, g (f x) = x

/-- Two permutations with the same map are equal. -/
theorem Perm.ext' {α : Type} {a b : Perm α} (h : ∀ x, a.f x = b.f x) : a = b := by
  have hg : ∀ x, a.g x = b.g x := fun x => by
    have := a.gf (b.g x)
    rw [h, b.fg] at this
    exact this
  obtain ⟨af, ag, afg, agf⟩ := a
  obtain ⟨bf, bg, bfg, bgf⟩ := b
  have e1 : af = bf := funext h
  have e2 : ag = bg := funext hg
  subst e1 e2
  rfl

/-- The group of permutations, with the product `a * b` that applies `a` first. -/
def permGroup (α : Type) : Topo.Group (Perm α) where
  mul a b := ⟨fun x => b.f (a.f x), fun x => a.g (b.g x),
    fun x => by rw [a.fg, b.fg], fun x => by rw [b.gf, a.gf]⟩
  one := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  inv a := ⟨a.g, a.f, a.gf, a.fg⟩
  mul_assoc _ _ _ := Perm.ext' (fun _ => rfl)
  one_mul _ := Perm.ext' (fun _ => rfl)
  mul_one _ := Perm.ext' (fun _ => rfl)
  inv_mul a := Perm.ext' (fun x => a.fg x)
  mul_inv a := Perm.ext' (fun x => a.gf x)

theorem permGroup_mul_f {α : Type} (a b : Perm α) (x : α) :
    ((permGroup α).mul a b).f x = b.f (a.f x) := rfl

/-- The right multiplication by a power of a generator. -/
def rho {m s : Nat} (k : Bool) (a : Int) : Perm (FP m s) where
  f x := x.act k a
  g x := x.act k (-a)
  fg x := by
    show (x.act k (-a)).act k a = x
    rw [FP.act_add, show -a + a = 0 by omega, FP.act_zero]
  gf x := by
    show (x.act k a).act k (-a) = x
    rw [FP.act_add, show a + -a = 0 by omega, FP.act_zero]

/-- The right multiplication by `X^(-b) Y^a X^b`, where `Y` and `X` are the generators of the
kinds `k` and `k'`. -/
def tw {m s : Nat} (k : Bool) (a : Int) (k' : Bool) (b : Int) : Perm (FP m s) :=
  (permGroup _).mul ((permGroup _).mul (rho k' (-b)) (rho k a)) (rho k' b)

theorem tw_f {m s : Nat} (k : Bool) (a : Int) (k' : Bool) (b : Int) (x : FP m s) :
    (tw k a k' b).f x = ((x.act k' (-b)).act k a).act k' b := rfl

/-! ### The labels of the edges of a tiling -/

open Classical in
/-- The label of the horizontal unit edge from the point `p` to the east: the right
multiplication by `H`, conjugated by `V^j` if the edge lies inside a slab, `j` rows above its
bottom. -/
noncomputable def hlab {m s : Nat} (r : Nat) (placed : List (Nat × Nat × Cell)) (p : Cell) :
    Perm (FP m s) :=
  if hq : ∃ q, (r, s, q) ∈ placed ∧ InRect r s q (p.1, p.2) ∧ InRect r s q (p.1, p.2 - 1) then
    tw true 1 false (p.2 - (Classical.choose hq).2)
  else rho true 1

open Classical in
/-- The label of the vertical unit edge from the point `p` to the north: the right
multiplication by `V`, conjugated by `H^i` if the edge lies inside a bar, `i` cells from its
left end. -/
noncomputable def vlab {m s : Nat} (placed : List (Nat × Nat × Cell)) (p : Cell) :
    Perm (FP m s) :=
  if hq : ∃ q, (m, 1, q) ∈ placed ∧ InRect m 1 q (p.1, p.2) ∧ InRect m 1 q (p.1 - 1, p.2) then
    tw false 1 true (p.1 - (Classical.choose hq).1)
  else rho false 1

variable {m r s : Nat} {D : Cell → Prop} {placed : List (Nat × Nat × Cell)}

theorem hlab_of_not {x y : Int}
    (h : ¬ ∃ q, (r, s, q) ∈ placed ∧ InRect r s q (x, y) ∧ InRect r s q (x, y - 1)) :
    hlab (m := m) (s := s) r placed (x, y) = rho true 1 := by
  unfold hlab
  exact dite_eq_right h

theorem vlab_of_not {x y : Int}
    (h : ¬ ∃ q, (m, 1, q) ∈ placed ∧ InRect m 1 q (x, y) ∧ InRect m 1 q (x - 1, y)) :
    vlab (m := m) (s := s) placed (x, y) = rho false 1 := by
  unfold vlab
  exact dite_eq_right h

/-- The labels of the horizontal edges in the column of a slab. -/
theorem hlab_slab (hT : IsRectTiling (barSizes m r s) D placed) (hs : 2 ≤ s) {q : Cell}
    (hq : (r, s, q) ∈ placed) {x y : Int} (hx1 : q.1 ≤ x) (hx2 : x < q.1 + r) (hy1 : q.2 ≤ y)
    (hy2 : y ≤ q.2 + s) (g : FP m s) :
    (hlab (m := m) (s := s) r placed (x, y)).f g = ((g.vz (-(y - q.2))).hz 1).vz (y - q.2) := by
  by_cases hin : q.2 < y ∧ y < q.2 + s
  · have hex : ∃ q', (r, s, q') ∈ placed ∧ InRect r s q' (x, y) ∧ InRect r s q' (x, y - 1) :=
      ⟨q, hq, by unfold InRect; dsimp only; omega, by unfold InRect; dsimp only; omega⟩
    have hspec := Classical.choose_spec hex
    have e := tiling_eq_of_covers hT hspec.1 hq hspec.2.1
      (by unfold Covers InRect; dsimp only; omega)
    have e' : Classical.choose hex = q := congrArg (fun t => t.2.2) e
    unfold hlab
    rw [dite_eq_left hex]
    show (tw true 1 false (y - (Classical.choose hex).2)).f g = _
    rw [e', tw_f]
    rfl
  · have hno : ¬ ∃ q', (r, s, q') ∈ placed ∧ InRect r s q' (x, y) ∧ InRect r s q' (x, y - 1) := by
      rintro ⟨q', hq', h1, h2⟩
      by_cases hy : y = q.2
      · have e := tiling_eq_of_covers hT hq' hq h1 (by unfold Covers InRect; dsimp only; omega)
        have e' : q' = q := congrArg (fun t => t.2.2) e
        rw [e'] at h2
        unfold InRect at h2
        dsimp only at h2
        omega
      · have e := tiling_eq_of_covers hT hq' hq h2 (by unfold Covers InRect; dsimp only; omega)
        have e' : q' = q := congrArg (fun t => t.2.2) e
        rw [e'] at h1
        unfold InRect at h1
        dsimp only at h1
        omega
    rw [hlab_of_not hno]
    show g.act true 1 = _
    by_cases hy : y = q.2
    · rw [hy, show q.2 - q.2 = 0 by omega, show -(0 : Int) = 0 by omega, FP.vz_zero, FP.vz_zero]
      rfl
    · rw [show y - q.2 = s by omega, FP.vz_self]
      have := FP.vz_self ((g.vz (-(s : Int))).hz 1)
      rw [FP.vz_of_dvd g (show (s : Int) ∣ -(s : Int) from ⟨-1, by omega⟩)]
      rfl

/-- The labels of the vertical edges in the row of a bar. -/
theorem vlab_bar (hT : IsRectTiling (barSizes m r s) D placed) (hm : 2 ≤ m) {q : Cell}
    (hq : (m, 1, q) ∈ placed) {x : Int} (hx1 : q.1 ≤ x) (hx2 : x ≤ q.1 + m) (g : FP m s) :
    (vlab (m := m) (s := s) placed (x, q.2)).f g = ((g.hz (-(x - q.1))).vz 1).hz (x - q.1) := by
  by_cases hin : q.1 < x ∧ x < q.1 + m
  · have hex : ∃ q', (m, 1, q') ∈ placed ∧ InRect m 1 q' (x, q.2) ∧ InRect m 1 q' (x - 1, q.2) :=
      ⟨q, hq, by unfold InRect; dsimp only; omega, by unfold InRect; dsimp only; omega⟩
    have hspec := Classical.choose_spec hex
    have e := tiling_eq_of_covers hT hspec.1 hq hspec.2.1
      (by unfold Covers InRect; dsimp only; omega)
    have e' : Classical.choose hex = q := congrArg (fun t => t.2.2) e
    unfold vlab
    rw [dite_eq_left hex]
    show (tw false 1 true (x - (Classical.choose hex).1)).f g = _
    rw [e', tw_f]
    rfl
  · have hno : ¬ ∃ q', (m, 1, q') ∈ placed ∧ InRect m 1 q' (x, q.2) ∧
        InRect m 1 q' (x - 1, q.2) := by
      rintro ⟨q', hq', h1, h2⟩
      by_cases hx : x = q.1
      · have e := tiling_eq_of_covers hT hq' hq h1 (by unfold Covers InRect; dsimp only; omega)
        have e' : q' = q := congrArg (fun t => t.2.2) e
        rw [e'] at h2
        unfold InRect at h2
        dsimp only at h2
        omega
      · have e := tiling_eq_of_covers hT hq' hq h2 (by unfold Covers InRect; dsimp only; omega)
        have e' : q' = q := congrArg (fun t => t.2.2) e
        rw [e'] at h1
        unfold InRect at h1
        dsimp only at h1
        omega
    rw [vlab_of_not hno]
    show g.act false 1 = _
    by_cases hx : x = q.1
    · rw [hx, show q.1 - q.1 = 0 by omega, show -(0 : Int) = 0 by omega, FP.hz_zero, FP.hz_zero]
      rfl
    · rw [show x - q.1 = m by omega, FP.hz_self,
        FP.hz_of_dvd g (show (m : Int) ∣ -(m : Int) from ⟨-1, by omega⟩)]
      rfl

/-- A cell of a bar is not in a slab. -/
theorem not_slab_of_bar (hT : IsRectTiling (barSizes m r s) D placed) (hs : 2 ≤ s) {q : Cell}
    (hq : (m, 1, q) ∈ placed) {c : Cell} (hc : InRect m 1 q c) :
    ¬ ∃ q', (r, s, q') ∈ placed ∧ InRect r s q' c := by
  rintro ⟨q', hq', hc'⟩
  have e := tiling_eq_of_covers hT hq hq' hc hc'
  have := congrArg (fun t => t.2.1) e
  dsimp only at this
  omega

/-- The labels are flat at every cell of the set. -/
theorem flat_lab (hT : IsRectTiling (barSizes m r s) D placed) (hm : 2 ≤ m) (hs : 2 ≤ s)
    {c : Cell} (hc : D c) :
    Topo.Flat (permGroup (FP m s)) (hlab r placed) (vlab placed) c := by
  obtain ⟨t, ht, hct⟩ := tiling_cover hT hc
  have hsz := tiling_size hT ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsz
  unfold Covers InRect at hct
  rcases hsz with e | e
  · -- a cell of a bar
    have e1 : t.1 = m := congrArg Prod.fst e
    have e2 : t.2.1 = 1 := congrArg Prod.snd e
    have hq : (m, 1, t.2.2) ∈ placed := by rw [← e1, ← e2]; exact ht
    rw [e1, e2] at hct
    generalize t.2.2 = q at hq hct
    have hc2 : c.2 = q.2 := by omega
    have h1 : hlab (m := m) (s := s) r placed (c.1, c.2) = rho true 1 :=
      hlab_of_not (fun ⟨q', hq', h1, _⟩ =>
        not_slab_of_bar hT hs hq (c := (c.1, c.2)) (by unfold InRect; dsimp only; omega)
          ⟨q', hq', h1⟩)
    have h2 : hlab (m := m) (s := s) r placed (c.1, c.2 + 1) = rho true 1 :=
      hlab_of_not (fun ⟨q', hq', _, h2⟩ =>
        not_slab_of_bar hT hs hq (c := (c.1, c.2 + 1 - 1)) (by unfold InRect; dsimp only; omega)
          ⟨q', hq', h2⟩)
    apply Perm.ext'
    intro g
    rw [permGroup_mul_f, permGroup_mul_f, show c = (c.1, c.2) from rfl, h1, h2, hc2,
      vlab_bar hT hm hq (x := c.1 + 1) (by omega) (by omega),
      vlab_bar hT hm hq (x := c.1) (by omega) (by omega)]
    show ((((g.hz 1).hz (-(c.1 + 1 - q.1))).vz 1).hz (c.1 + 1 - q.1)) =
      (((g.hz (-(c.1 - q.1))).vz 1).hz (c.1 - q.1)).hz 1
    rw [FP.hz_add, FP.hz_add, show (1 : Int) + -(c.1 + 1 - q.1) = -(c.1 - q.1) by omega,
      show c.1 - q.1 + 1 = c.1 + 1 - q.1 by omega]
  · -- a cell of a slab
    have e1 : t.1 = r := congrArg Prod.fst e
    have e2 : t.2.1 = s := congrArg Prod.snd e
    have hq : (r, s, t.2.2) ∈ placed := by rw [← e1, ← e2]; exact ht
    rw [e1, e2] at hct
    generalize t.2.2 = q at hq hct
    have h1 : vlab (m := m) (s := s) placed (c.1, c.2) = rho false 1 := vlab_of_not
      (fun ⟨q', hq', h1, _⟩ => not_slab_of_bar hT hs hq' h1 ⟨q, hq, by
        unfold InRect; dsimp only; omega⟩)
    have h2 : vlab (m := m) (s := s) placed (c.1 + 1, c.2) = rho false 1 := vlab_of_not
      (fun ⟨q', hq', _, h2⟩ => not_slab_of_bar hT hs hq' h2 ⟨q, hq, by
        unfold InRect; dsimp only; omega⟩)
    apply Perm.ext'
    intro g
    rw [permGroup_mul_f, permGroup_mul_f, show c = (c.1, c.2) from rfl, h1, h2,
      hlab_slab hT hs hq (x := c.1) (y := c.2) (by omega) (by omega) (by omega) (by omega),
      hlab_slab hT hs hq (x := c.1) (y := c.2 + 1) (by omega) (by omega) (by omega) (by omega)]
    show (((g.vz (-(c.2 - q.2))).hz 1).vz (c.2 - q.2)).vz 1 =
      (((g.vz 1).vz (-(c.2 + 1 - q.2))).hz 1).vz (c.2 + 1 - q.2)
    rw [FP.vz_add, FP.vz_add, show (1 : Int) + -(c.2 + 1 - q.2) = -(c.2 - q.2) by omega,
      show c.2 - q.2 + 1 = c.2 + 1 - q.2 by omega]

/-- **Labels exist.** Every tiling of a region by bars and slabs is the tiling of a labeled
tiling whose label at a given point is `1`. -/
theorem exists_ltiling (hD : IsRegion D) (hT : IsRectTiling (barSizes m r s) D placed)
    (hm : 2 ≤ m) (hs : 2 ≤ s) (o : Cell) :
    ∃ T : LTiling m r s D, T.placed = placed ∧ T.lam o = FP.one := by
  obtain ⟨Λ, hΛ⟩ := Topo.exists_potential (permGroup (FP m s)) (hlab r placed) (vlab placed) hD
    (fun c hc => flat_lab hT hm hs hc)
  let z : FP m s := (Λ o).g FP.one
  refine ⟨⟨placed, fun p => (Λ p).f z, hT, ?_, ?_⟩, rfl, (Λ o).fg FP.one⟩
  · intro x y hh
    show (Λ (x + 1, y)).f z = ((Λ (x, y)).f z).hz 1
    have key : Λ (x + 1, y) = (permGroup (FP m s)).mul (Λ (x, y)) (hlab r placed (x, y)) := by
      rcases hh.1 with hc | hc
      · exact (hΛ (x, y) hc).1
      · have := (hΛ (x, y - 1) hc).2.2.1
        rw [show y - 1 + 1 = y by omega] at this
        exact this
    rw [key, permGroup_mul_f, hlab_of_not hh.2]
    rfl
  · intro x y hv
    show (Λ (x, y + 1)).f z = ((Λ (x, y)).f z).vz 1
    have key : Λ (x, y + 1) = (permGroup (FP m s)).mul (Λ (x, y)) (vlab placed (x, y)) := by
      rcases hv.1 with hc | hc
      · exact (hΛ (x, y) hc).2.1
      · have := (hΛ (x - 1, y) hc).2.2.2
        rw [show x - 1 + 1 = x by omega] at this
        exact this
    rw [key, permGroup_mul_f, vlab_of_not hv.2]
    rfl

/-! ### The labels on the boundary -/

/-- The boundary points of `D` in the two formulations. -/
theorem isBoundaryPoint_iff {x y : Int} : IsBoundaryPoint D x y ↔ Topo.BoundaryPoint D (x, y) := by
  rw [Topo.boundaryPoint_iff]
  unfold IsBoundaryPoint IsPoint IsInner
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rcases h1 with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · by_cases a : D (x - 1, y - 1)
      · by_cases b : D (x, y - 1)
        · by_cases c : D (x - 1, y)
          · exact Or.inr (Or.inr (Or.inr (fun d => h2 ⟨d, c, a, b⟩)))
          · exact Or.inr (Or.inr (Or.inl c))
        · exact Or.inr (Or.inl b)
      · exact Or.inl a
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun ⟨a, b, c, d⟩ => ?_⟩
    · rcases h1 with h | h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · rcases h2 with h | h | h | h
      · exact h c
      · exact h d
      · exact h b
      · exact h a

/-- The label after a step along a boundary edge from `p` to `q`. -/
def bmove {m s : Nat} (p q : Cell) (g : FP m s) : FP m s :=
  if q = (p.1 + 1, p.2) then g.hz 1
  else if q = (p.1, p.2 + 1) then g.vz 1
  else if q = (p.1 - 1, p.2) then g.hz (-1)
  else g.vz (-1)

/-- Along a boundary edge the labels of every labeled tiling change by `bmove`. -/
theorem LTiling.lam_bEdge (T : LTiling m r s D) {p q : Cell} (h : Topo.BEdge D p q) :
    T.lam q = bmove p q (T.lam p) := by
  unfold bmove
  rcases h with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
  · rw [ite_eq_left e, e]
    exact T.hrule p.1 p.2 ⟨Or.inl h1, fun ⟨q', hq', _, k2⟩ => h2 (tiling_mem T.tiling hq' k2)⟩
  · have n1 : q ≠ (p.1 + 1, p.2) := by
      rw [e]; intro h; have := congrArg Prod.fst h; dsimp only at this; omega
    rw [ite_eq_right n1, ite_eq_left e, e]
    exact T.vrule p.1 p.2 ⟨Or.inr h1, fun ⟨q', hq', k1, _⟩ => h2 (tiling_mem T.tiling hq' k1)⟩
  · have n1 : q ≠ (p.1 + 1, p.2) := by
      rw [e]; intro h; have := congrArg Prod.fst h; dsimp only at this; omega
    have n2 : q ≠ (p.1, p.2 + 1) := by
      rw [e]; intro h; have := congrArg Prod.fst h; dsimp only at this; omega
    rw [ite_eq_right n1, ite_eq_right n2, ite_eq_left e, e]
    have := T.hrule (p.1 - 1) p.2 ⟨Or.inr h1, fun ⟨q', hq', k1, _⟩ =>
      h2 (tiling_mem T.tiling hq' k1)⟩
    rw [show p.1 - 1 + 1 = p.1 by omega] at this
    rw [show ((p.1, p.2) : Cell) = p from rfl] at this
    rw [this, FP.hz_add, show (1 : Int) + -1 = 0 by omega, FP.hz_zero]
  · have n1 : q ≠ (p.1 + 1, p.2) := by
      rw [e]; intro h; have := congrArg Prod.fst h; dsimp only at this; omega
    have n2 : q ≠ (p.1, p.2 + 1) := by
      rw [e]; intro h; have := congrArg Prod.snd h; dsimp only at this; omega
    have n3 : q ≠ (p.1 - 1, p.2) := by
      rw [e]; intro h; have := congrArg Prod.fst h; dsimp only at this; omega
    rw [ite_eq_right n1, ite_eq_right n2, ite_eq_right n3, e]
    have := T.vrule p.1 (p.2 - 1) ⟨Or.inl h1, fun ⟨q', hq', _, k2⟩ =>
      h2 (tiling_mem T.tiling hq' k2)⟩
    rw [show p.2 - 1 + 1 = p.2 by omega] at this
    rw [show ((p.1, p.2) : Cell) = p from rfl] at this
    rw [this, FP.vz_add, show (1 : Int) + -1 = 0 by omega, FP.vz_zero]

/-- Along a walk of boundary edges, two labeled tilings that agree at the start agree at the
end. -/
theorem agree_along {T T' : LTiling m r s D} :
    ∀ (l : List Cell) (a b : Cell), l.head? = some a → l.getLast? = some b →
      (∀ st, st ∈ Topo.steps l → Topo.BEdge D st.1 st.2) → T.lam a = T'.lam a →
      T.lam b = T'.lam b := by
  intro l
  induction l with
  | nil => intro a b ha; simp at ha
  | cons c l ih =>
    intro a b ha hb hst hab
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    cases l with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hb
      subst hb
      exact hab
    | cons d l =>
      have hcd : Topo.BEdge D c d :=
        hst (c, d) (by rw [Topo.steps_cons_cons]; exact List.mem_cons_self)
      have hd : T.lam d = T'.lam d := by
        rw [T.lam_bEdge hcd, T'.lam_bEdge hcd, hab]
      exact ih d b rfl (by rw [List.getLast?_cons_cons] at hb; exact hb)
        (fun st hs => hst st (by rw [Topo.steps_cons_cons]; exact List.mem_cons_of_mem _ hs)) hd

/-- **The labels on the boundary are determined.** Two labeled tilings of a region that agree
at one boundary point agree at all boundary points. -/
theorem LTiling.boundary_agree (hD : IsRegion D) (T T' : LTiling m r s D) {o : Cell}
    (ho : IsBoundaryPoint D o.1 o.2) (h : T.lam o = T'.lam o) :
    ∀ x y, IsBoundaryPoint D x y → T.lam (x, y) = T'.lam (x, y) := by
  intro x y hp
  obtain ⟨l, h1, h2, h3⟩ := Topo.exists_boundary_path hD (isBoundaryPoint_iff.mp ho)
    (isBoundaryPoint_iff.mp hp)
  exact agree_along l o (x, y) h1 h2 h3 h

end Tiling.Rect2
