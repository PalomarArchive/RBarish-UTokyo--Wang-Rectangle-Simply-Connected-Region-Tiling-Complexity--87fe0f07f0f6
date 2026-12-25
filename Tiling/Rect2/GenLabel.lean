module

public import Tiling.Rect2.GenTiling
public import Tiling.Rect2.FreeProdGroup
public import Tiling.Rect2.LabelExist
import Lean.Elab.Tactic.Omega

/-!
# Labelings of tilings by rectangles

Let `D` be a region and let the tiles `w × h` of a tiling of `D` all satisfy `a ∣ w` or `b ∣ h`.
Then the tiling has a labeling with values in `⟨H, V | H^a = V^b = 1⟩` (`IsLabeling`) that takes
a given value at a given point (`exists_labeling`), and two labelings of tilings of the same
region that agree at one boundary point agree at all boundary points (`labeling_boundary_agree`):
the labels on the boundary are determined by the region. In particular every tiling of a region
by `R = m × n` and `T = r × s` is the tiling of a labeled tiling (`exists_gtiling`).

**Existence.** Every unit edge of the region gets an element of the group of permutations of
the normal forms (acting on the right). An edge of the tiling gets the right multiplication by
`H` or by `V`. Inside a tile with `a ∣ w` the vertical edges `i` cells from the left side get the
right multiplication by `H^(-i) V H^i` and the horizontal edges get `H`; inside a tile with
`a ∤ w` (and hence `b ∣ h`) the horizontal edges `j` cells above the bottom get `V^(-j) H V^j` and
the vertical edges get `V`. On the sides of a tile these formulas give `H` and `V` again, because
`H^w = 1` or `V^h = 1`. Around every cell one reads the same product along the two ways from its
lower left to its upper right corner, so the existence of potentials on regions gives a function
on the points; applied to a suitable element it gives the labels.

**Uniqueness on the boundary.** Every boundary edge of `D` is an edge of every tiling, and the
boundary points are joined by walks along boundary edges; along such a walk the labels are
multiplied by `H^(±1)` or `V^(±1)` (`bmove`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-! ### The labels of the unit edges -/

open Classical in
/-- The label of the horizontal unit edge from the point `p` to the east: the right
multiplication by `H`, conjugated by `V^j` if the edge lies inside a tile `w × h` with `a ∤ w`,
`j` rows above its bottom. -/
noncomputable def ghlab (a b : Nat) (placed : List (Nat × Nat × Cell)) (p : Cell) :
    Perm (FP a b) :=
  if hq : ∃ t, t ∈ placed ∧ Covers t (p.1, p.2) ∧ Covers t (p.1, p.2 - 1) then
    if a ∣ (Classical.choose hq).1 then rho true 1
    else tw true 1 false (p.2 - (Classical.choose hq).2.2.2)
  else rho true 1

open Classical in
/-- The label of the vertical unit edge from the point `p` to the north: the right
multiplication by `V`, conjugated by `H^i` if the edge lies inside a tile `w × h` with `a ∣ w`,
`i` columns right of its left side. -/
noncomputable def gvlab (a b : Nat) (placed : List (Nat × Nat × Cell)) (p : Cell) :
    Perm (FP a b) :=
  if hq : ∃ t, t ∈ placed ∧ Covers t (p.1, p.2) ∧ Covers t (p.1 - 1, p.2) then
    if a ∣ (Classical.choose hq).1 then tw false 1 true (p.1 - (Classical.choose hq).2.2.1)
    else rho false 1
  else rho false 1

variable {a b : Nat} {sizes : List (Nat × Nat)} {D : Cell → Prop}
  {placed : List (Nat × Nat × Cell)}

/-- The labels of the horizontal unit edges in the columns of a tile, from its bottom to its
top. -/
theorem ghlab_tile (hT : IsRectTiling sizes D placed) {t : Nat × Nat × Cell} (ht : t ∈ placed)
    (hdiv : a ∣ t.1 ∨ b ∣ t.2.1) (hpos : 0 < t.2.1) {x y : Int} (hx1 : t.2.2.1 ≤ x)
    (hx2 : x < t.2.2.1 + t.1)
    (hy1 : t.2.2.2 ≤ y) (hy2 : y ≤ t.2.2.2 + t.2.1) (g : FP a b) :
    (ghlab a b placed (x, y)).f g =
      if a ∣ t.1 then g.hz 1 else ((g.vz (-(y - t.2.2.2))).hz 1).vz (y - t.2.2.2) := by
  by_cases hin : t.2.2.2 < y ∧ y < t.2.2.2 + t.2.1
  · have hex : ∃ t', t' ∈ placed ∧ Covers t' (x, y) ∧ Covers t' (x, y - 1) :=
      ⟨t, ht, by unfold Covers InRect; dsimp only; omega,
        by unfold Covers InRect; dsimp only; omega⟩
    have hspec := Classical.choose_spec hex
    have e : Classical.choose hex = t := tiling_eq_of_covers hT hspec.1 ht hspec.2.1
      (by unfold Covers InRect; dsimp only; omega)
    unfold ghlab
    rw [dite_eq_left hex, e]
    by_cases hd : a ∣ t.1
    · rw [ite_eq_left hd, ite_eq_left hd]; rfl
    · rw [ite_eq_right hd, ite_eq_right hd, tw_f]; rfl
  · have hno : ¬ ∃ t', t' ∈ placed ∧ Covers t' (x, y) ∧ Covers t' (x, y - 1) := by
      rintro ⟨t', ht', h1, h2⟩
      by_cases hy : y = t.2.2.2
      · have e := tiling_eq_of_covers hT ht' ht h1 (by unfold Covers InRect; dsimp only; omega)
        rw [e] at h2
        unfold Covers InRect at h2
        dsimp only at h2
        omega
      · have e := tiling_eq_of_covers hT ht' ht h2 (by unfold Covers InRect; dsimp only; omega)
        rw [e] at h1
        unfold Covers InRect at h1
        dsimp only at h1
        omega
    unfold ghlab
    rw [dite_eq_right hno]
    show g.act true 1 = _
    by_cases hd : a ∣ t.1
    · rw [ite_eq_left hd]; rfl
    · rw [ite_eq_right hd]
      have hb : b ∣ t.2.1 := hdiv.resolve_left hd
      by_cases hy : y = t.2.2.2
      · rw [hy, show t.2.2.2 - t.2.2.2 = 0 by omega, show -(0 : Int) = 0 by omega, FP.vz_zero,
          FP.vz_zero]
        rfl
      · have h1 : (b : Int) ∣ y - t.2.2.2 := by
          rw [show y - t.2.2.2 = (t.2.1 : Int) by omega]
          exact Int.natCast_dvd_natCast.mpr hb
        have h2 : (b : Int) ∣ -(y - t.2.2.2) := Int.dvd_neg.mpr h1
        rw [FP.vz_of_dvd _ h1, FP.vz_of_dvd _ h2]
        rfl

/-- The labels of the vertical unit edges in the rows of a tile, from its left side to its
right side. -/
theorem gvlab_tile (hT : IsRectTiling sizes D placed) {t : Nat × Nat × Cell} (ht : t ∈ placed)
    (hpos : 0 < t.1) {x y : Int} (hx1 : t.2.2.1 ≤ x) (hx2 : x ≤ t.2.2.1 + t.1) (hy1 : t.2.2.2 ≤ y)
    (hy2 : y < t.2.2.2 + t.2.1) (g : FP a b) :
    (gvlab a b placed (x, y)).f g =
      if a ∣ t.1 then ((g.hz (-(x - t.2.2.1))).vz 1).hz (x - t.2.2.1) else g.vz 1 := by
  by_cases hin : t.2.2.1 < x ∧ x < t.2.2.1 + t.1
  · have hex : ∃ t', t' ∈ placed ∧ Covers t' (x, y) ∧ Covers t' (x - 1, y) :=
      ⟨t, ht, by unfold Covers InRect; dsimp only; omega,
        by unfold Covers InRect; dsimp only; omega⟩
    have hspec := Classical.choose_spec hex
    have e : Classical.choose hex = t := tiling_eq_of_covers hT hspec.1 ht hspec.2.1
      (by unfold Covers InRect; dsimp only; omega)
    unfold gvlab
    rw [dite_eq_left hex, e]
    by_cases hd : a ∣ t.1
    · rw [ite_eq_left hd, ite_eq_left hd, tw_f]; rfl
    · rw [ite_eq_right hd, ite_eq_right hd]; rfl
  · have hno : ¬ ∃ t', t' ∈ placed ∧ Covers t' (x, y) ∧ Covers t' (x - 1, y) := by
      rintro ⟨t', ht', h1, h2⟩
      by_cases hx : x = t.2.2.1
      · have e := tiling_eq_of_covers hT ht' ht h1 (by unfold Covers InRect; dsimp only; omega)
        rw [e] at h2
        unfold Covers InRect at h2
        dsimp only at h2
        omega
      · have e := tiling_eq_of_covers hT ht' ht h2 (by unfold Covers InRect; dsimp only; omega)
        rw [e] at h1
        unfold Covers InRect at h1
        dsimp only at h1
        omega
    unfold gvlab
    rw [dite_eq_right hno]
    show g.act false 1 = _
    by_cases hd : a ∣ t.1
    · rw [ite_eq_left hd]
      by_cases hx : x = t.2.2.1
      · rw [hx, show t.2.2.1 - t.2.2.1 = 0 by omega, show -(0 : Int) = 0 by omega, FP.hz_zero,
          FP.hz_zero]
        rfl
      · have h1 : (a : Int) ∣ x - t.2.2.1 := by
          rw [show x - t.2.2.1 = (t.1 : Int) by omega]
          exact Int.natCast_dvd_natCast.mpr hd
        have h2 : (a : Int) ∣ -(x - t.2.2.1) := Int.dvd_neg.mpr h1
        rw [FP.hz_of_dvd _ h1, FP.hz_of_dvd _ h2]
        rfl
    · rw [ite_eq_right hd]; rfl

/-- The labels are flat at every cell of the set. -/
theorem flat_glab (hT : IsRectTiling sizes D placed)
    (hdiv : ∀ z, z ∈ sizes → a ∣ z.1 ∨ b ∣ z.2) {c : Cell} (hc : D c) :
    Topo.Flat (permGroup (FP a b)) (ghlab a b placed) (gvlab a b placed) c := by
  obtain ⟨t, ht, hct⟩ := tiling_cover hT hc
  have hd := hdiv _ (tiling_size hT ht)
  unfold Covers InRect at hct
  apply Perm.ext'
  intro g
  have hw : 0 < t.1 := by omega
  have hh : 0 < t.2.1 := by omega
  rw [permGroup_mul_f, permGroup_mul_f, show c = (c.1, c.2) from rfl,
    ghlab_tile hT ht hd hh (x := c.1) (y := c.2) (by omega) (by omega) (by omega) (by omega),
    ghlab_tile hT ht hd hh (x := c.1) (y := c.2 + 1) (by omega) (by omega) (by omega) (by omega),
    gvlab_tile hT ht hw (x := c.1 + 1) (y := c.2) (by omega) (by omega) (by omega) (by omega),
    gvlab_tile hT ht hw (x := c.1) (y := c.2) (by omega) (by omega) (by omega) (by omega)]
  by_cases ha : a ∣ t.1
  · rw [ite_eq_left ha, ite_eq_left ha, ite_eq_left ha, ite_eq_left ha, FP.hz_add, FP.hz_add,
      show (1 : Int) + -(c.1 + 1 - t.2.2.1) = -(c.1 - t.2.2.1) by omega,
      show c.1 - t.2.2.1 + 1 = c.1 + 1 - t.2.2.1 by omega]
  · rw [ite_eq_right ha, ite_eq_right ha, ite_eq_right ha, ite_eq_right ha, FP.vz_add, FP.vz_add,
      show (1 : Int) + -(c.2 + 1 - t.2.2.2) = -(c.2 - t.2.2.2) by omega,
      show c.2 - t.2.2.2 + 1 = c.2 + 1 - t.2.2.2 by omega]

/-- **Labelings exist.** Let `D` be a region and let every tile `w × h` of a tiling of `D`
satisfy `a ∣ w` or `b ∣ h`. Then the tiling has a labeling in `⟨H, V | H^a = V^b = 1⟩` with a
given value `g₀` at a given point `o`. -/
theorem exists_labeling (hD : IsRegion D) (hT : IsRectTiling sizes D placed)
    (hdiv : ∀ z, z ∈ sizes → a ∣ z.1 ∨ b ∣ z.2) (o : Cell) (g₀ : FP a b) :
    ∃ lam : Cell → FP a b, IsLabeling D placed lam ∧ lam o = g₀ := by
  obtain ⟨Λ, hΛ⟩ := Topo.exists_potential (permGroup (FP a b)) (ghlab a b placed)
    (gvlab a b placed) hD (fun c hc => flat_glab hT hdiv hc)
  let z : FP a b := (Λ o).g g₀
  refine ⟨fun p => (Λ p).f z, ⟨?_, ?_⟩, (Λ o).fg g₀⟩
  · intro x y hh
    show (Λ (x + 1, y)).f z = ((Λ (x, y)).f z).hz 1
    have key : Λ (x + 1, y) = (permGroup (FP a b)).mul (Λ (x, y)) (ghlab a b placed (x, y)) := by
      rcases hh.1 with hc | hc
      · exact (hΛ (x, y) hc).1
      · have := (hΛ (x, y - 1) hc).2.2.1
        rw [show y - 1 + 1 = y by omega] at this
        exact this
    have hno : ¬ ∃ t, t ∈ placed ∧ Covers t (x, y) ∧ Covers t (x, y - 1) := hh.2
    rw [key, permGroup_mul_f]
    unfold ghlab
    rw [dite_eq_right hno]
    rfl
  · intro x y hv
    show (Λ (x, y + 1)).f z = ((Λ (x, y)).f z).vz 1
    have key : Λ (x, y + 1) = (permGroup (FP a b)).mul (Λ (x, y)) (gvlab a b placed (x, y)) := by
      rcases hv.1 with hc | hc
      · exact (hΛ (x, y) hc).2.1
      · have := (hΛ (x - 1, y) hc).2.2.2
        rw [show x - 1 + 1 = x by omega] at this
        exact this
    have hno : ¬ ∃ t, t ∈ placed ∧ Covers t (x, y) ∧ Covers t (x - 1, y) := hv.2
    rw [key, permGroup_mul_f]
    unfold gvlab
    rw [dite_eq_right hno]
    rfl

/-! ### The labels on the boundary -/

/-- Along a boundary edge the labels of every labeling of a tiling change by `bmove`. -/
theorem IsLabeling.bEdge {lam : Cell → FP a b} (hl : IsLabeling D placed lam)
    (hT : IsRectTiling sizes D placed) {p q : Cell} (h : Topo.BEdge D p q) :
    lam q = bmove p q (lam p) := by
  unfold bmove
  rcases h with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
  · rw [ite_eq_left e, e]
    exact hl.east p.1 p.2 ⟨Or.inl h1, fun ⟨t, ht, _, k2⟩ => h2 (tiling_mem hT ht k2)⟩
  · have n1 : q ≠ (p.1 + 1, p.2) := by
      rw [e]; intro h; have := congrArg Prod.fst h; dsimp only at this; omega
    rw [ite_eq_right n1, ite_eq_left e, e]
    exact hl.north p.1 p.2 ⟨Or.inr h1, fun ⟨t, ht, k1, _⟩ => h2 (tiling_mem hT ht k1)⟩
  · have n1 : q ≠ (p.1 + 1, p.2) := by
      rw [e]; intro h; have := congrArg Prod.fst h; dsimp only at this; omega
    have n2 : q ≠ (p.1, p.2 + 1) := by
      rw [e]; intro h; have := congrArg Prod.fst h; dsimp only at this; omega
    rw [ite_eq_right n1, ite_eq_right n2, ite_eq_left e, e]
    have := hl.east (p.1 - 1) p.2 ⟨Or.inr h1, fun ⟨t, ht, k1, _⟩ =>
      h2 (tiling_mem hT ht k1)⟩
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
    have := hl.north p.1 (p.2 - 1) ⟨Or.inl h1, fun ⟨t, ht, _, k2⟩ =>
      h2 (tiling_mem hT ht k2)⟩
    rw [show p.2 - 1 + 1 = p.2 by omega] at this
    rw [show ((p.1, p.2) : Cell) = p from rfl] at this
    rw [this, FP.vz_add, show (1 : Int) + -1 = 0 by omega, FP.vz_zero]

/-- Along a walk of boundary edges, two labelings that agree at the start agree at the end. -/
theorem labeling_agree_along {sizes' : List (Nat × Nat)} {placed' : List (Nat × Nat × Cell)}
    {lam lam' : Cell → FP a b} (hl : IsLabeling D placed lam) (hT : IsRectTiling sizes D placed)
    (hl' : IsLabeling D placed' lam') (hT' : IsRectTiling sizes' D placed') :
    ∀ (l : List Cell) (p q : Cell), l.head? = some p → l.getLast? = some q →
      (∀ st, st ∈ Topo.steps l → Topo.BEdge D st.1 st.2) → lam p = lam' p → lam q = lam' q := by
  intro l
  induction l with
  | nil => intro p q hp; simp at hp
  | cons c l ih =>
    intro p q hp hq hst hpq
    simp only [List.head?_cons, Option.some.injEq] at hp
    subst hp
    cases l with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hq
      subst hq
      exact hpq
    | cons d l =>
      have hcd : Topo.BEdge D c d :=
        hst (c, d) (by rw [Topo.steps_cons_cons]; exact List.mem_cons_self)
      have hd : lam d = lam' d := by
        rw [hl.bEdge hT hcd, hl'.bEdge hT' hcd, hpq]
      exact ih d q rfl (by rw [List.getLast?_cons_cons] at hq; exact hq)
        (fun st hs => hst st (by rw [Topo.steps_cons_cons]; exact List.mem_cons_of_mem _ hs)) hd

/-- **The labels on the boundary are determined by the region.** Two labelings of tilings of a
region (by any rectangles) that agree at one boundary point agree at all boundary points. -/
theorem labeling_boundary_agree (hD : IsRegion D) {sizes' : List (Nat × Nat)}
    {placed' : List (Nat × Nat × Cell)} {lam lam' : Cell → FP a b}
    (hl : IsLabeling D placed lam) (hT : IsRectTiling sizes D placed)
    (hl' : IsLabeling D placed' lam') (hT' : IsRectTiling sizes' D placed') {o : Cell}
    (ho : IsBoundaryPoint D o.1 o.2) (h : lam o = lam' o) :
    ∀ x y, IsBoundaryPoint D x y → lam (x, y) = lam' (x, y) := by
  intro x y hp
  obtain ⟨l, h1, h2, h3⟩ := Topo.exists_boundary_path hD (isBoundaryPoint_iff.mp ho)
    (isBoundaryPoint_iff.mp hp)
  exact labeling_agree_along hl hT hl' hT' l o (x, y) h1 h2 h3 h

/-! ### Labeled tilings by two rectangles -/

/-- The tiles `R = m × n` and `T = r × s` satisfy the condition of `exists_labeling` for the
first group `⟨H, V | H^m = V^s = 1⟩`. -/
theorem genSizes_div₁ (m n r s : Nat) : ∀ z, z ∈ genSizes m n r s → m ∣ z.1 ∨ s ∣ z.2 := by
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact Or.inl (Nat.dvd_refl m)
  · exact Or.inr (Nat.dvd_refl s)

/-- The tiles `R = m × n` and `T = r × s` satisfy the condition of `exists_labeling` for the
second group `⟨h, v | h^r = v^n = 1⟩`. -/
theorem genSizes_div₂ (m n r s : Nat) : ∀ z, z ∈ genSizes m n r s → r ∣ z.1 ∨ n ∣ z.2 := by
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact Or.inr (Nat.dvd_refl n)
  · exact Or.inl (Nat.dvd_refl r)

/-- **Every tiling of a region by `R` and `T` is the tiling of a labeled tiling**, with given
labels `g₁` and `g₂` in the two groups at a given point `o`. -/
theorem exists_gtiling {m n r s : Nat} (hD : IsRegion D)
    (hT : IsRectTiling (genSizes m n r s) D placed) (o : Cell) (g₁ : FP m s) (g₂ : FP r n) :
    ∃ T : GTiling m n r s D, T.placed = placed ∧ T.lam₁ o = g₁ ∧ T.lam₂ o = g₂ := by
  obtain ⟨lam₁, hl₁, ho₁⟩ := exists_labeling hD hT (genSizes_div₁ m n r s) o g₁
  obtain ⟨lam₂, hl₂, ho₂⟩ := exists_labeling hD hT (genSizes_div₂ m n r s) o g₂
  exact ⟨⟨placed, lam₁, lam₂, hT, hl₁, hl₂⟩, rfl, ho₁, ho₂⟩

/-- **A labeling in the first group extends to a labeled tiling**: the second labeling exists,
with a given value `g₂` at a given point `o`. -/
theorem exists_gtiling_of_label₁ {m n r s : Nat} (hD : IsRegion D)
    (hT : IsRectTiling (genSizes m n r s) D placed) {lam₁ : Cell → FP m s}
    (hl₁ : IsLabeling D placed lam₁) (o : Cell) (g₂ : FP r n) :
    ∃ T : GTiling m n r s D, T.placed = placed ∧ T.lam₁ = lam₁ ∧ T.lam₂ o = g₂ := by
  obtain ⟨lam₂, hl₂, ho₂⟩ := exists_labeling hD hT (genSizes_div₂ m n r s) o g₂
  exact ⟨⟨placed, lam₁, lam₂, hT, hl₁, hl₂⟩, rfl, rfl, ho₂⟩

/-- **The labels of labeled tilings on the boundary are determined by the region.** Two labeled
tilings of a region whose labels agree in both groups at one boundary point agree in both groups
at all boundary points. -/
theorem GTiling.boundary_agree {m n r s : Nat} (hD : IsRegion D) (T T' : GTiling m n r s D)
    {o : Cell} (ho : IsBoundaryPoint D o.1 o.2) (h₁ : T.lam₁ o = T'.lam₁ o)
    (h₂ : T.lam₂ o = T'.lam₂ o) :
    ∀ x y, IsBoundaryPoint D x y →
      T.lam₁ (x, y) = T'.lam₁ (x, y) ∧ T.lam₂ (x, y) = T'.lam₂ (x, y) := by
  intro x y hp
  exact ⟨labeling_boundary_agree hD T.label₁ T.tiling T'.label₁ T'.tiling ho h₁ x y hp,
    labeling_boundary_agree hD T.label₂ T.tiling T'.label₂ T'.tiling ho h₂ x y hp⟩

end Tiling.Rect2
