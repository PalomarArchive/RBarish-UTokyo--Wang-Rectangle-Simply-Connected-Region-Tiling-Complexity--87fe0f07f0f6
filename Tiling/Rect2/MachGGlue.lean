module

public import Tiling.Rect2.ProcStep
import Lean.Elab.Tactic.Omega

/-!
# Invariances of a round in normal position

Two invariances of a round in normal position (`NStep`, `NReject`) that a machine uses:

* **The base point of the second labels.** The tests of a proposed stair compare normalized
  second labels with prescribed values that are right products of the normalized second label at
  the lower edge; both sides are multiplied on the left by `g` if the second labels are
  (`propOK_mul_iff`, `nStep_mul_iff`, `nReject_mul_iff`). Boundary values at one base point give
  boundary values at any other boundary point after a left multiplication (`bvals_renorm`).
* **Vertical translations.** Translating the set, the labels, the chosen edge and the removed
  set by `T` in the vertical direction keeps the tests (`propOK_shift`, `nStep_shift_iff`,
  `nReject_shift_iff`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

variable {m n r s : Nat}

/-! ## Left multiplication of the second labels -/

theorem qz_mul (g x : FP r n) (c e : Int) : (FP.mul g x).qz c e = FP.mul g (x.qz c e) := by
  unfold FP.qz
  rw [FP.mul_hz, FP.mul_vz, FP.mul_hz]

theorem pval_mul (g B₀ : FP r n) (A : Nat → Int) (L : Nat → Nat) :
    ∀ i, pval s (FP.mul g B₀) A L i = FP.mul g (pval s B₀ A L i)
  | 0 => rfl
  | i + 1 => by rw [pval_succ, pval_succ, pval_mul g B₀ A L i, qz_mul]

theorem nlab_mul (g : FP r n) (β₂ : Cell → FP r n) (x y : Int) :
    nlab (fun p => FP.mul g (β₂ p)) x y = FP.mul g (nlab β₂ x y) := by
  unfold nlab
  rw [FP.mul_hz]

theorem nlab_pval_mul_iff (g : FP r n) (β₂ : Cell → FP r n) (A : Nat → Int) (L : Nat → Nat)
    (xl y₀ x y : Int) (i : Nat) :
    nlab (fun p => FP.mul g (β₂ p)) x y = pval s (nlab (fun p => FP.mul g (β₂ p)) xl y₀) A L i ↔
      nlab β₂ x y = pval s (nlab β₂ xl y₀) A L i := by
  rw [nlab_mul, nlab_mul, pval_mul]
  exact ⟨FP.mul_left_cancel, fun h => by rw [h]⟩

/-- The tests of a proposed stair do not change if the second labels are multiplied on the left
by a constant. -/
theorem propOK_mul_iff (g : FP r n) {D : Cell → Prop} {β₁ : Cell → FP m s} {β₂ : Cell → FP r n}
    {xt yt xl : Int} {k : Nat} {A : Nat → Int} {L : Nat → Nat} {y₀ : Int} :
    PropOK m n r s D β₁ (fun p => FP.mul g (β₂ p)) xt yt xl k A L y₀ ↔
      PropOK m n r s D β₁ β₂ xt yt xl k A L y₀ := by
  constructor
  · intro h
    exact ⟨h.pos, h.len, h.step, h.low, h.cells, h.lo, h.hi,
      fun i hi x h1 h2 h3 => ⟨(h.top i hi x h1 h2 h3).1,
        (nlab_pval_mul_iff g β₂ A L xl y₀ _ _ _).mp (h.top i hi x h1 h2 h3).2⟩,
      fun i hi x h1 h2 h3 => ⟨(h.bot i hi x h1 h2 h3).1,
        (nlab_pval_mul_iff g β₂ A L xl y₀ _ _ _).mp (h.bot i hi x h1 h2 h3).2⟩⟩
  · intro h
    exact ⟨h.pos, h.len, h.step, h.low, h.cells, h.lo, h.hi,
      fun i hi x h1 h2 h3 => ⟨(h.top i hi x h1 h2 h3).1,
        (nlab_pval_mul_iff g β₂ A L xl y₀ _ _ _).mpr (h.top i hi x h1 h2 h3).2⟩,
      fun i hi x h1 h2 h3 => ⟨(h.bot i hi x h1 h2 h3).1,
        (nlab_pval_mul_iff g β₂ A L xl y₀ _ _ _).mpr (h.bot i hi x h1 h2 h3).2⟩⟩

theorem nStep_mul_iff (g : FP r n) {D : Cell → Prop} {β₁ : Cell → FP m s} {β₂ : Cell → FP r n}
    {xt yt : Int} {X : Cell → Prop} :
    NStep m n r s D β₁ (fun p => FP.mul g (β₂ p)) xt yt X ↔ NStep m n r s D β₁ β₂ xt yt X := by
  unfold NStep
  constructor
  · rintro (⟨xl, k, A, L, y₀, hP, hX⟩ | ⟨hno, hR, hX⟩)
    · exact Or.inl ⟨xl, k, A, L, y₀, (propOK_mul_iff g).mp hP, hX⟩
    · exact Or.inr ⟨fun xl k A L y₀ hP => hno xl k A L y₀ ((propOK_mul_iff g).mpr hP), hR, hX⟩
  · rintro (⟨xl, k, A, L, y₀, hP, hX⟩ | ⟨hno, hR, hX⟩)
    · exact Or.inl ⟨xl, k, A, L, y₀, (propOK_mul_iff g).mpr hP, hX⟩
    · exact Or.inr ⟨fun xl k A L y₀ hP => hno xl k A L y₀ ((propOK_mul_iff g).mp hP), hR, hX⟩

theorem nReject_mul_iff (g : FP r n) {D : Cell → Prop} {β₁ : Cell → FP m s}
    {β₂ : Cell → FP r n} {xt yt : Int} :
    NReject m n r s D β₁ (fun p => FP.mul g (β₂ p)) xt yt ↔ NReject m n r s D β₁ β₂ xt yt := by
  unfold NReject
  constructor
  · rintro ⟨hno, hR⟩
    exact ⟨fun xl k A L y₀ hP => hno xl k A L y₀ ((propOK_mul_iff g).mpr hP), hR⟩
  · rintro ⟨hno, hR⟩
    exact ⟨fun xl k A L y₀ hP => hno xl k A L y₀ ((propOK_mul_iff g).mp hP), hR⟩

/-- Labelings are closed under left multiplication by a constant. -/
theorem isLabeling_mul {a b : Nat} {D : Cell → Prop} {placed : List (Nat × Nat × Cell)}
    {lam : Cell → FP a b} (hl : IsLabeling D placed lam) (g : FP a b) :
    IsLabeling D placed (fun p => FP.mul g (lam p)) :=
  ⟨fun x y h => by show FP.mul g _ = (FP.mul g _).hz 1; rw [hl.east x y h, FP.mul_hz],
    fun x y h => by show FP.mul g _ = (FP.mul g _).vz 1; rw [hl.north x y h, FP.mul_vz]⟩

theorem FP.eq_inv_of_mul_eq_one {a b : Nat} {g h : FP a b} (e : FP.mul g h = FP.one) :
    g = FP.inv h := by
  have := congrArg (fun x => FP.mul x (FP.inv h)) e
  rwa [FP.mul_assoc, FP.mul_inv, FP.mul_one, FP.one_mul] at this

/-- **Boundary values at another base point.** If `β` gives the boundary values of the labelings
with value `1` at `o`, then `β (o') ⁻¹ β` gives those with value `1` at the boundary point
`o'`. -/
theorem bvals_renorm {a b : Nat} {sizes : List (Nat × Nat)} {D : Cell → Prop} {o o' : Cell}
    {β : Cell → FP a b} (hb : BVals sizes D o β) (ho' : IsBoundaryPoint D o'.1 o'.2) :
    BVals sizes D o' (fun p => FP.mul (FP.inv (β o')) (β p)) := by
  intro placed lam hT hl hlo x y hp
  have hmu := hb placed (fun p => FP.mul (FP.inv (lam o)) (lam p)) hT (isLabeling_mul hl _)
    (FP.inv_mul _)
  have key : ∀ p, IsBoundaryPoint D p.1 p.2 → lam p = FP.mul (lam o) (β p) := by
    intro p hp'
    have := hmu p.1 p.2 hp'
    rw [← this, ← FP.mul_assoc, FP.mul_inv, FP.one_mul]
  have e1 : FP.mul (lam o) (β o') = FP.one := by
    rw [← key o' ho']; exact hlo
  rw [key (x, y) hp, FP.eq_inv_of_mul_eq_one e1]

/-! ## Vertical translations -/

/-- The set `D` translated by `T` in the vertical direction. -/
def shiftD (D : Cell → Prop) (T : Int) : Cell → Prop := fun c => D (c.1, c.2 - T)

/-- The labels `β` translated by `T` in the vertical direction. -/
def shiftL {a b : Nat} (β : Cell → FP a b) (T : Int) : Cell → FP a b := fun p => β (p.1, p.2 - T)

theorem shiftD_shiftD (D : Cell → Prop) (T : Int) : shiftD (shiftD D T) (-T) = D := by
  funext c
  unfold shiftD
  rw [show c.2 - -T - T = c.2 by omega]

theorem shiftL_shiftL {a b : Nat} (β : Cell → FP a b) (T : Int) :
    shiftL (shiftL β T) (-T) = β := by
  funext c
  unfold shiftL
  rw [show c.2 - -T - T = c.2 by omega]

theorem ord_add (s : Nat) (y₀ T : Int) (L : Nat → Nat) :
    ∀ i, ord s (y₀ + T) L i = ord s y₀ L i + T
  | 0 => rfl
  | i + 1 => by rw [ord_succ, ord_succ, ord_add s y₀ T L i]; omega

theorem lowElt_shift (β : Cell → FP m s) (T xt yt : Int) :
    lowElt (shiftL β T) xt (yt + T) = lowElt β xt yt := by
  unfold lowElt shiftL
  rw [show yt + T - T = yt by omega]

theorem lowR_shift (β : Cell → FP m s) (T xt yt : Int) :
    lowR (shiftL β T) xt (yt + T) = lowR β xt yt := by
  unfold lowR shiftL
  rw [show yt + T - T = yt by omega]

theorem nlab_shift (β : Cell → FP r n) (T x y : Int) :
    nlab (shiftL β T) x y = nlab β x (y - T) := rfl

/-- **The tests are invariant under vertical translations.** -/
theorem propOK_shift {D : Cell → Prop} {β₁ : Cell → FP m s} {β₂ : Cell → FP r n}
    {xt yt xl : Int} {k : Nat} {A : Nat → Int} {L : Nat → Nat} {y₀ : Int} (T : Int)
    (h : PropOK m n r s D β₁ β₂ xt yt xl k A L y₀) :
    PropOK m n r s (shiftD D T) (shiftL β₁ T) (shiftL β₂ T) xt (yt + T) xl k A L (y₀ + T) := by
  have eo := ord_add s y₀ T L
  refine ⟨h.pos, h.len, h.step, fun i hi => ?_, fun i hi x y h1 h2 h3 h4 => ?_, ?_, ?_,
    fun i hi x h1 h2 h3 => ?_, fun i hi x h1 h2 h3 => ?_⟩
  · have := h.low i hi
    unfold shiftL
    rwa [show yt + T - T = yt by omega]
  · rw [eo] at h3
    rw [eo] at h4
    show D (x, y - T)
    exact h.cells i hi x (y - T) h1 h2 (by omega) (by omega)
  · refine ⟨h.lo.1, h.lo.2.1, ?_⟩
    show ¬ D (xl, y₀ + T - 1 - T)
    rw [show y₀ + T - 1 - T = y₀ - 1 by omega]
    exact h.lo.2.2
  · refine ⟨h.hi.1, h.hi.2.1, ?_⟩
    rw [eo, h.hi.2.2]
  · have h3' : ¬ D (x, ord s y₀ L (i + 1)) := by
      intro hd; apply h3; show D (x, _ - T)
      rw [eo, show ord s y₀ L (i + 1) + T - T = ord s y₀ L (i + 1) by omega]; exact hd
    obtain ⟨t1, t2⟩ := h.top i hi x h1 h2 h3'
    rw [lowElt_shift, nlab_shift, nlab_shift, eo, show ord s y₀ L (i + 1) + T - T =
      ord s y₀ L (i + 1) by omega, show y₀ + T - T = y₀ by omega]
    refine ⟨?_, t2⟩
    show β₁ (x, ord s y₀ L (i + 1) + T - T) = _
    rw [show ord s y₀ L (i + 1) + T - T = ord s y₀ L (i + 1) by omega]
    exact t1
  · have h3' : ¬ D (x, ord s y₀ L i - 1) := by
      intro hd; apply h3; show D (x, _ - T)
      rw [eo, show ord s y₀ L i + T - 1 - T = ord s y₀ L i - 1 by omega]; exact hd
    obtain ⟨t1, t2⟩ := h.bot i hi x h1 h2 h3'
    rw [lowElt_shift, nlab_shift, nlab_shift, eo, show ord s y₀ L i + T - T =
      ord s y₀ L i by omega, show y₀ + T - T = y₀ by omega]
    refine ⟨?_, t2⟩
    show β₁ (x, ord s y₀ L i + T - T) = _
    rw [show ord s y₀ L i + T - T = ord s y₀ L i by omega]
    exact t1

theorem propOK_shift_iff {D : Cell → Prop} {β₁ : Cell → FP m s} {β₂ : Cell → FP r n}
    {xt yt xl : Int} {k : Nat} {A : Nat → Int} {L : Nat → Nat} {y₀ : Int} (T : Int) :
    PropOK m n r s (shiftD D T) (shiftL β₁ T) (shiftL β₂ T) xt (yt + T) xl k A L (y₀ + T) ↔
      PropOK m n r s D β₁ β₂ xt yt xl k A L y₀ := by
  refine ⟨fun h => ?_, propOK_shift T⟩
  have := propOK_shift (-T) h
  rwa [shiftD_shiftD, shiftL_shiftL, shiftL_shiftL, show yt + T + -T = yt by omega,
    show y₀ + T + -T = y₀ by omega] at this

theorem stairCell_shift (k : Nat) (A : Nat → Int) (L : Nat → Nat) (y₀ T : Int) (c : Cell) :
    StairCell m r s k A L (y₀ + T) c ↔ StairCell m r s k A L y₀ (c.1, c.2 - T) := by
  unfold StairCell RunCell
  simp only [ord_add]
  constructor
  · rintro ⟨i, hi, h1, h2, h3, h4⟩; exact ⟨i, hi, h1, h2, by omega, by omega⟩
  · rintro ⟨i, hi, h1, h2, h3, h4⟩; exact ⟨i, hi, h1, h2, by omega, by omega⟩

theorem inRect_shift (β₁ : Cell → FP m s) (xt yt T : Int) (c : Cell) :
    InRect m n (lowR (shiftL β₁ T) xt (yt + T), yt + T - n) c ↔
      InRect m n (lowR β₁ xt yt, yt - n) (c.1, c.2 - T) := by
  rw [lowR_shift]
  unfold InRect
  dsimp only
  omega

/-- A round in normal position, translated vertically. -/
theorem nStep_shift {D : Cell → Prop} {β₁ : Cell → FP m s} {β₂ : Cell → FP r n} {xt yt : Int}
    {X : Cell → Prop} (T : Int) (h : NStep m n r s D β₁ β₂ xt yt X) :
    NStep m n r s (shiftD D T) (shiftL β₁ T) (shiftL β₂ T) xt (yt + T) (shiftD X T) := by
  rcases h with ⟨xl, k, A, L, y₀, hP, hX⟩ | ⟨hno, hR, hX⟩
  · refine Or.inl ⟨xl, k, A, L, y₀ + T, propOK_shift T hP, fun c => ?_⟩
    rw [stairCell_shift]
    exact hX _
  · refine Or.inr ⟨fun xl k A L y₀ hP => hno xl k A L (y₀ + -T) ?_, fun c hc => ?_,
      fun c => ?_⟩
    · have := propOK_shift (-T) hP
      rwa [shiftD_shiftD, shiftL_shiftL, shiftL_shiftL, show yt + T + -T = yt by omega] at this
    · rw [inRect_shift] at hc
      exact hR _ hc
    · rw [inRect_shift]
      exact hX _

theorem nStep_shift_iff {D : Cell → Prop} {β₁ : Cell → FP m s} {β₂ : Cell → FP r n}
    {xt yt : Int} {X : Cell → Prop} (T : Int) :
    NStep m n r s (shiftD D T) (shiftL β₁ T) (shiftL β₂ T) xt (yt + T) (shiftD X T) ↔
      NStep m n r s D β₁ β₂ xt yt X := by
  refine ⟨fun h => ?_, nStep_shift T⟩
  have := nStep_shift (-T) h
  rwa [shiftD_shiftD, shiftD_shiftD, shiftL_shiftL, shiftL_shiftL,
    show yt + T + -T = yt by omega] at this

/-- A rejection in normal position, translated vertically. -/
theorem nReject_shift {D : Cell → Prop} {β₁ : Cell → FP m s} {β₂ : Cell → FP r n} {xt yt : Int}
    (T : Int) (h : NReject m n r s D β₁ β₂ xt yt) :
    NReject m n r s (shiftD D T) (shiftL β₁ T) (shiftL β₂ T) xt (yt + T) := by
  obtain ⟨hno, hR⟩ := h
  refine ⟨fun xl k A L y₀ hP => hno xl k A L (y₀ + -T) ?_, fun hall => hR fun c hc => ?_⟩
  · have := propOK_shift (-T) hP
    rwa [shiftD_shiftD, shiftL_shiftL, shiftL_shiftL, show yt + T + -T = yt by omega] at this
  · have h1 := hall (c.1, c.2 + T) (by
      rw [inRect_shift]; rwa [show (c.1, c.2 + T).2 - T = c.2 by dsimp only; omega])
    have h2 : D (c.1, c.2 + T - T) := h1
    rwa [show c.2 + T - T = c.2 by omega] at h2

theorem nReject_shift_iff {D : Cell → Prop} {β₁ : Cell → FP m s} {β₂ : Cell → FP r n}
    {xt yt : Int} (T : Int) :
    NReject m n r s (shiftD D T) (shiftL β₁ T) (shiftL β₂ T) xt (yt + T) ↔
      NReject m n r s D β₁ β₂ xt yt := by
  refine ⟨fun h => ?_, nReject_shift T⟩
  have := nReject_shift (-T) h
  rwa [shiftD_shiftD, shiftL_shiftL, shiftL_shiftL, show yt + T + -T = yt by omega] at this

end Tiling.Rect2
