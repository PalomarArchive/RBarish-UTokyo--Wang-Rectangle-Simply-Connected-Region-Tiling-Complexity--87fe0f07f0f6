module

public import Tiling.Rect2.MachGCore
import Lean.Elab.Tactic.Omega

/-!
# The frames `2` and `0` of a round

In the frames `2` (the identity) and `0` (the reflection of the vertical coordinate, with the
translation by `L + 1` of the machine), the copy of the search with the tiles `m × n` and
`r × s` is a step, or a rejection, of the procedure in the normal position of the frame, with the
chosen labels `β₁`, `β₂` of the boundary points (`frame2_core`, `frame0_core`). The labels of the
virtual points are the images of `β₁` and of `β₂ (o)⁻¹ β₂` for the start point `o` of the second
walk; the left multiplication and the translation are undone by `nStep_mul_iff` and
`nStep_shift_iff`.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

section frames

variable {m n r s : Nat} {C : Cell → Prop} {c₀ : Cell} {L t xs ys : Nat}
  (hg : IsGenPair m n r s) (hR : IsRegion C)
  (hbd : ∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) (ho : Topo.BoundaryPoint C c₀)
  (hNB : ∀ γ : List Cell, γ.Nodup → (∀ p ∈ γ, Topo.BoundaryPoint C p) → γ.length ≤ L)
  (ht : IsChosenT m s true C c₀ L t) (exy : bwalk C c₀ t = ((xs : Int), (ys : Int)))
  (hL : 4 ≤ L) (hbig : 2 * (m + n + r + s) ≤ L) {β₁ : Cell → FP m s} {β₂ : Cell → FP r n}
  (hβ₁ : ∀ i, blab m s C c₀ i = β₁ (bwalk C c₀ i))
  (hβ₂' : ∀ i, blab r n C c₀ i = β₂ (bwalk C c₀ i))
  (hβ₂ : ∀ i, blab r n C ((xs : Int), (ys : Int)) i =
    FP.mul (FP.inv (β₂ ((xs : Int), (ys : Int)))) (β₂ (bwalk C ((xs : Int), (ys : Int)) i)))
include hg hR hbd ho hNB ht exy hL hbig hβ₁ hβ₂' hβ₂

/-- **The frame `2`.** -/
theorem frame2_core (hFO : FoundOK m n r s) (h2 : frameD C c₀ t = 2) :
    (¬ RoundT m n r s C c₀ t xs ys L 1 0 0 0 →
      NStep m n r s C β₁ β₂ (bwalk C c₀ (t + 1)).1 (bwalk C c₀ (t + 1)).2
        (RemX m n r s C c₀ t xs ys L)) ∧
    (RoundT m n r s C c₀ t xs ys L 1 0 0 0 →
      NReject m n r s C β₁ β₂ (bwalk C c₀ (t + 1)).1 (bwalk C c₀ (t + 1)).2) := by
  have hpar : ((frameD C c₀ t = 0 ∨ frameD C c₀ t = 2) ∧ m = m ∧ n = n ∧ r = r ∧ s = s) ∨
      ((frameD C c₀ t = 1 ∨ frameD C c₀ t = 3) ∧ m = s ∧ n = r ∧ r = n ∧ s = m) :=
    Or.inl ⟨Or.inr h2, rfl, rfl, rfl, rfl⟩
  obtain ⟨xt, X, e₀, H, hin, hout, hyt⟩ := front_copyH hg hbd ho ht exy hL hbig hpar
  obtain ⟨⟨x, y, eE, hpm⟩, yX, hpX⟩ := copy_points H
  have htE : timeE C c₀ t = t + 1 := by unfold timeE; rw [ite_eq_left (Or.inl h2)]
  rw [htE] at eE
  have hp2 : ptY (frameD C c₀ t) L xs ys = ys := by rw [h2]; rfl
  rw [hp2, h2] at hpm
  rw [h2] at hpX
  unfold PtMap at hpm hpX
  have hxt : xt = x := by omega
  have hyy : ys = y := by omega
  have hX : X = xs := by omega
  have hstep : bwalk C c₀ t = ((bwalk C c₀ (t + 1)).1 + 1, (bwalk C c₀ (t + 1)).2) := by
    rcases chosen_step ho t with ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨_, e, _⟩ | ⟨hd, _⟩
    · omega
    · omega
    · exact e
    · omega
  rw [eE, exy] at hstep
  have hxs : xs = x + 1 := by
    have := congrArg Prod.fst hstep; dsimp only at this; omega
  have hq : bwalk C c₀ (t + 1) = ((bwalk C c₀ t).1 - 1, (bwalk C c₀ t).2) := by
    rw [eE, exy]; exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  -- the second label at the left end of the chosen edge
  have hnorm : (fun g : FP r n => g) (FP.mul (FP.inv (β₂ ((xs : Int), (ys : Int))))
      (β₂ (psiP (frameD C c₀ t) L ((xt : Int), (ptY (frameD C c₀ t) L xs ys : Int))))) =
      FP.one.hz ((xt : Int) - X) := by
    show FP.mul _ (β₂ (psiP (frameD C c₀ t) L ((xt : Int), (ptY (frameD C c₀ t) L xs ys : Int))))
      = _
    rw [hp2, h2, psiP_two, show (((xt : Int), (ys : Int)) : Cell) = bwalk C c₀ (t + 1) by
      rw [eE, hxt, hyy], ← hβ₂' (t + 1)]
    show FP.mul _ (bmove (bwalk C c₀ t) (bwalk C c₀ (t + 1)) (blab r n C c₀ t)) = _
    rw [bmove_west hq, hβ₂' t, exy, FP.mul_hz, FP.inv_mul]
    congr 1
    omega
  have hc₁ : ∀ (g : FP m s) j, codeAt ((fun g : FP m s => g) g) j =
      (codeAt g j).map (cmap m s (frameD C c₀ t)) := by
    intro g j; show codeAt g j = _; rw [h2]; cases codeAt g j <;> simp [cmap_two]
  have hc₂ : ∀ (g : FP r n) j, codeAt ((fun g : FP r n => g) g) j =
      (codeAt g j).map (cmap r n (frameD C c₀ t)) := by
    intro g j; show codeAt g j = _; rw [h2]; cases codeAt g j <;> simp [cmap_two]
  have G := frame_foundH hbd hR ho hNB ht exy hL hbig (fun g : FP m s => g) (fun g : FP r n => g)
    hc₁ hc₂ (fun _ => rfl) (fun _ => rfl) hβ₁ hβ₂ H hin hout hyt hnorm
  have V := frame_visH (m := m) (n := n) (r := r) (s := s) hbd hR ho hNB exy hL
  have hcoord : (xt : Int) = (bwalk C c₀ (t + 1)).1 ∧
      ((ptY (frameD C c₀ t) L xs ys : Nat) : Int) = (bwalk C c₀ (t + 1)).2 := by
    rw [eE, hp2, hxt, hyy]; exact ⟨rfl, rfl⟩
  have hD : ∀ c, VCset (FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L) c ↔ C c := by
    intro c; rw [vcset_iff hbd c, h2, psiC_two]
  have h₁ : ∀ c, (fun g : FP m s => g) (β₁ (psiP (frameD C c₀ t) L c)) = β₁ c := by
    intro c; show β₁ _ = _; rw [h2, psiP_two]
  have h₂ : ∀ c, (fun g : FP r n => g) (FP.mul (FP.inv (β₂ ((xs : Int), (ys : Int))))
      (β₂ (psiP (frameD C c₀ t) L c))) =
      FP.mul (FP.inv (β₂ ((xs : Int), (ys : Int)))) (β₂ c) := by
    intro c; show FP.mul _ (β₂ _) = _; rw [h2, psiP_two]
  refine ⟨fun hnr => ?_, fun hr => ?_⟩
  · have hnr' := fun h => hnr ((roundRej_iff hL hpar).mpr h)
    have hS := copy_nstep H G V hFO (by omega) hnr'
    have hsub := (copy_remOK H (by omega) hin hout hyt hnr').1
    exact (nStep_mul_iff (FP.inv (β₂ ((xs : Int), (ys : Int))))).mp
      (nStep_congr hD h₁ h₂ hcoord.1 hcoord.2
        (fun c => by rw [remSet_remX hbd hL hpar hsub c, h2, psiC_two]) hS)
  · have hJ := copy_nreject H G V hFO (by omega) ((roundRej_iff hL hpar).mp hr)
    exact (nReject_mul_iff (FP.inv (β₂ ((xs : Int), (ys : Int))))).mp
      (nReject_congr hD h₁ h₂ hcoord.1 hcoord.2 hJ)

omit hβ₂' in
/-- **The frame `0`.** -/
theorem frame0_core (hFO : FoundOK m n r s) (h0 : frameD C c₀ t = 0) :
    (¬ RoundT m n r s C c₀ t xs ys L 1 0 0 0 →
      NStep m n r s (rfD C) (rfL β₁) (rfL β₂) (bwalk C c₀ t).1 (-(bwalk C c₀ t).2)
        (rfD (RemX m n r s C c₀ t xs ys L))) ∧
    (RoundT m n r s C c₀ t xs ys L 1 0 0 0 →
      NReject m n r s (rfD C) (rfL β₁) (rfL β₂) (bwalk C c₀ t).1 (-(bwalk C c₀ t).2)) := by
  have hpar : ((frameD C c₀ t = 0 ∨ frameD C c₀ t = 2) ∧ m = m ∧ n = n ∧ r = r ∧ s = s) ∨
      ((frameD C c₀ t = 1 ∨ frameD C c₀ t = 3) ∧ m = s ∧ n = r ∧ r = n ∧ s = m) :=
    Or.inl ⟨Or.inl h0, rfl, rfl, rfl, rfl⟩
  obtain ⟨xt, X, e₀, H, hin, hout, hyt⟩ := front_copyH hg hbd ho ht exy hL hbig hpar
  obtain ⟨⟨x, y, eE, hpm⟩, yX, hpX⟩ := copy_points H
  have htE : timeE C c₀ t = t := by unfold timeE; rw [ite_eq_right (by omega)]
  rw [htE, exy] at eE
  obtain ⟨rfl, rfl⟩ := natCell_inj eE
  have hys : ys ≤ L := (bwalk_coords_of hbd ho t).elim fun a h => by
    obtain ⟨b, e, _, _, _, h4⟩ := h
    rw [exy] at e
    obtain ⟨rfl, rfl⟩ := natCell_inj e
    exact h4
  have hp0 : ptY (frameD C c₀ t) L xs ys = L + 1 - ys := by rw [h0]; rfl
  rw [h0] at hpm hpX
  unfold PtMap at hpm hpX
  have hxt : xt = xs := by omega
  have hX : X = xs := by omega
  -- the second label at the left end of the chosen edge
  have hnorm : FP.flip false (FP.mul (FP.inv (β₂ ((xs : Int), (ys : Int))))
      (β₂ (psiP (frameD C c₀ t) L ((xt : Int), (ptY (frameD C c₀ t) L xs ys : Int))))) =
      FP.one.hz ((xt : Int) - X) := by
    rw [hp0, h0, psiP_zero, hxt, hX,
      show (((xs : Int), (L : Int) + 1 - ((L + 1 - ys : Nat) : Int)) : Cell) =
        ((xs : Int), (ys : Int)) from Prod.ext rfl (by dsimp only; omega),
      FP.inv_mul, FP.flip_one, Int.sub_self, FP.hz_zero]
  have G := frame_foundH hbd hR ho hNB ht exy hL hbig (FP.flip false) (FP.flip false)
    (fun g j => by rw [h0]; exact codeAt_flip g j) (fun g j => by rw [h0]; exact codeAt_flip g j)
    (FP.len_flip false) (FP.len_flip false) hβ₁ hβ₂ H hin hout hyt hnorm
  have V := frame_visH (m := m) (n := n) (r := r) (s := s) hbd hR ho hNB exy hL
  have hcell : ∀ c : Cell, ((c.1, (L : Int) - c.2) : Cell) =
      (c.1, -(c.2 - ((L : Int) + 1)) - 1) := fun c => Prod.ext rfl (by dsimp only; omega)
  have hpt : ∀ c : Cell, ((c.1, (L : Int) + 1 - c.2) : Cell) =
      (c.1, -(c.2 - ((L : Int) + 1))) := fun c => Prod.ext rfl (by dsimp only; omega)
  have hD : ∀ c, VCset (FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L) c ↔
      shiftD (rfD C) ((L : Int) + 1) c := by
    intro c
    rw [vcset_iff hbd c, h0, psiC_zero, hcell]
    rfl
  have h₁ : ∀ c, FP.flip false (β₁ (psiP (frameD C c₀ t) L c)) =
      shiftL (rfL β₁) ((L : Int) + 1) c := by
    intro c; rw [h0, psiP_zero, hpt]; rfl
  have h₂ : ∀ c, FP.flip false (FP.mul (FP.inv (β₂ ((xs : Int), (ys : Int))))
      (β₂ (psiP (frameD C c₀ t) L c))) =
      FP.mul (FP.flip false (FP.inv (β₂ ((xs : Int), (ys : Int)))))
        (shiftL (rfL β₂) ((L : Int) + 1) c) := by
    intro c; rw [FP.flip_mul, h0, psiP_zero, hpt]; rfl
  have hx : (xt : Int) = ((xs : Int), (ys : Int)).1 := by rw [hxt]
  have hy : ((ptY (frameD C c₀ t) L xs ys : Nat) : Int) =
      -((xs : Int), (ys : Int)).2 + ((L : Int) + 1) := by
    rw [hp0]; dsimp only; omega
  rw [exy]
  refine ⟨fun hnr => ?_, fun hr => ?_⟩
  · have hnr' := fun h => hnr ((roundRej_iff hL hpar).mpr h)
    have hS := copy_nstep H G V hFO (by omega) hnr'
    have hsub := (copy_remOK H (by omega) hin hout hyt hnr').1
    exact (nStep_shift_iff ((L : Int) + 1)).mp
      ((nStep_mul_iff (FP.flip false (FP.inv (β₂ ((xs : Int), (ys : Int)))))).mp
        (nStep_congr hD h₁ h₂ hx hy (fun c => by
          rw [remSet_remX hbd hL hpar hsub c, h0, psiC_zero, hcell]; rfl) hS))
  · have hJ := copy_nreject H G V hFO (by omega) ((roundRej_iff hL hpar).mp hr)
    exact (nReject_shift_iff ((L : Int) + 1)).mp
      ((nReject_mul_iff (FP.flip false (FP.inv (β₂ ((xs : Int), (ys : Int)))))).mp
        (nReject_congr hD h₁ h₂ hx hy hJ))

end frames

end Tiling.Rect2
