module

public import Tiling.Rect2.MachGFoundA
public import Tiling.Rect2.MachGStep
import Lean.Elab.Tactic.Omega

/-!
# The meaning of the label windows in the frame of a round

In the frame `fd` of a round, the virtual point `c` is the image of the point `psiP fd L c` of
the component. With maps `T₁`, `T₂` of the labels that act on codes as the frame does (the
identity, the inversion of the vertical generator, the exchange of the generators, or both), the
labels of the walks in the frame are `T₁ (blab ...)`, `T₂ (blab ...)`, and the labels of the
virtual points are `T₁ (β₁ (psiP fd L c))`, `T₂ (g₀ β₂ (psiP fd L c))`, where `β₁`, `β₂` are labels
of the boundary points that agree with the walks (the second one after the left multiplication by
`g₀`). For these, the relations of the first ten windows satisfy the hypotheses `FoundH` and
`VisH` of the analysis of the copy of the frame (`frame_foundH`, `frame_visH`), given the value
of the second labels at the left end of the chosen edge.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Points of a frame -/

/-- The point of the component whose image in the frame `fd` is the virtual point `c`. -/
def psiP (fd L : Nat) (c : Cell) : Cell :=
  if fd = 2 then c else if fd = 0 then (c.1, (L : Int) + 1 - c.2)
  else if fd = 1 then (c.2, c.1) else ((L : Int) + 1 - c.2, c.1)

theorem psiP_zero (L : Nat) (c : Cell) : psiP 0 L c = (c.1, (L : Int) + 1 - c.2) := rfl
theorem psiP_one (L : Nat) (c : Cell) : psiP 1 L c = (c.2, c.1) := rfl
theorem psiP_two (L : Nat) (c : Cell) : psiP 2 L c = c := rfl
theorem psiP_three (L : Nat) (c : Cell) : psiP 3 L c = ((L : Int) + 1 - c.2, c.1) := rfl

theorem ptMap_psiP {fd L x₀ y₀ x y : Nat} (hd : fd < 4) :
    PtMap fd L x₀ y₀ x y ↔ psiP fd L ((x : Int), (y : Int)) = ((x₀ : Int), (y₀ : Int)) := by
  have : fd = 0 ∨ fd = 1 ∨ fd = 2 ∨ fd = 3 := by omega
  unfold PtMap
  rcases this with rfl | rfl | rfl | rfl
  · rw [psiP_zero]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h1, h2⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · omega
      · exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
      · omega
      · omega
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
  · rw [psiP_one]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1, h2⟩ | ⟨h, _⟩)
      · omega
      · omega
      · exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
      · omega
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))
  · rw [psiP_two]
    constructor
    · rintro (⟨_, h1, h2⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
      · omega
      · omega
      · omega
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      exact Or.inl ⟨rfl, by omega, by omega⟩
  · rw [psiP_three]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1, h2⟩)
      · omega
      · omega
      · omega
      · exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩))

/-- The cells of a virtual edge from the point `(x, y)` to the east are cells at the point of the
component. -/
theorem psiC_corner {fd L : Nat} (hd : fd < 4) (x y : Int) :
    Topo.IsCorner (psiP fd L (x, y)) (psiC fd L (x, y)) ∧
      Topo.IsCorner (psiP fd L (x, y)) (psiC fd L (x, y - 1)) := by
  have : fd = 0 ∨ fd = 1 ∨ fd = 2 ∨ fd = 3 := by omega
  unfold Topo.IsCorner
  rcases this with rfl | rfl | rfl | rfl
  · rw [psiP_zero, psiC_zero, psiC_zero]; dsimp only; omega
  · rw [psiP_one, psiC_one, psiC_one]; dsimp only; omega
  · rw [psiP_two, psiC_two, psiC_two]; dsimp only; omega
  · rw [psiP_three, psiC_three, psiC_three]; dsimp only; omega

/-- **The point of a horizontal exterior edge of the virtual cells is a boundary point** of the
component. -/
theorem bpoint_of_virtual {C : Cell → Prop} {fd L : Nat} (hd : fd < 4) {x y : Int}
    (h : (C (psiC fd L (x, y)) ∧ ¬ C (psiC fd L (x, y - 1))) ∨
      (C (psiC fd L (x, y - 1)) ∧ ¬ C (psiC fd L (x, y)))) :
    Topo.BoundaryPoint C (psiP fd L (x, y)) := by
  obtain ⟨k1, k2⟩ := psiC_corner (L := L) hd x y
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨⟨_, h1, k1⟩, ⟨_, h2, k2⟩⟩
  · exact ⟨⟨_, h1, k2⟩, ⟨_, h2, k1⟩⟩

/-! ## The group maps of the frames -/

theorem FP.flip_mul {m s : Nat} (k : Bool) (g : FP m s) :
    ∀ h, FP.flip k (FP.mul g h) = FP.mul (FP.flip k g) (FP.flip k h) := by
  apply FP.induction_on
  · rw [FP.mul_one, FP.flip_one, FP.mul_one]
  · intro h j e ih
    rw [FP.mul_act, FP.flip_act, ih, FP.flip_act, FP.mul_act]

theorem FP.swap_mul {m s : Nat} (g : FP m s) :
    ∀ h, FP.swap (FP.mul g h) = FP.mul (FP.swap g) (FP.swap h) := by
  apply FP.induction_on
  · rw [FP.mul_one, FP.swap_one, FP.mul_one]
  · intro h j e ih
    rw [FP.mul_act, FP.swap_act, ih, FP.swap_act, FP.mul_act]

/-! ## Reading the front relations -/

variable {m n r s : Nat} {C : Cell → Prop} {c₀ o : Cell} {t L : Nat}

theorem frof_r6_1 {t' x y : Nat} : (FRof m n r s C c₀ o t L).r6 1 t' x y ↔
    1 ≤ L ∧ t' ≤ L ∧ x ≤ L ∧ y ≤ L ∧ ∃ x' y' : Nat, bwalk C c₀ t' = ((x' : Int), (y' : Int)) ∧
      PtMap (frameD C c₀ t) L x' y' x y := by
  show Bnd L (TF m n r s C c₀ o t L) 1 t' x y ↔ _
  unfold Bnd
  rw [tf_tag1]
  rfl

theorem frof_r5_1 {t' e : Nat} : (FRof m n r s C c₀ o t L).r5 1 t' e 0 ↔
    1 ≤ L ∧ t' ≤ L ∧ e ≤ L ∧ (blab r n C o t').len = e := by
  show Bnd L (TWk r n C o) 1 t' e 0 ↔ _
  unfold Bnd TWk
  constructor
  · rintro ⟨h1, h2, h3, _, ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨h, _⟩⟩
    · omega
    · exact ⟨h1, h2, h3, h⟩
    · omega
  · rintro ⟨h1, h2, h3, h⟩; exact ⟨h1, h2, h3, by omega, Or.inr (Or.inl ⟨rfl, rfl, h⟩)⟩

/-- The virtual cells in the frame. -/
theorem frof_r6_0_iff (hbd : ∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) {x y : Nat} :
    (FRof m n r s C c₀ o t L).r6 0 x y 0 ↔ C (psiC (frameD C c₀ t) L ((x : Int), (y : Int))) := by
  constructor
  · intro h
    exact (vcset_iff hbd _).mp ⟨x, y, rfl, h⟩
  · intro h
    obtain ⟨x', y', e, h'⟩ := (vcset_iff (m := m) (n := n) (r := r) (s := s) (o := o) hbd _).mpr h
    obtain ⟨rfl, rfl⟩ := natCell_inj e
    exact h'

end Tiling.Rect2
