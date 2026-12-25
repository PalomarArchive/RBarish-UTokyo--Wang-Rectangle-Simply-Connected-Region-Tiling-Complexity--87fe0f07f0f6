module

public import Tiling.Rect2.MachGCoreB
import Lean.Elab.Tactic.Omega

/-!
# The frames `1` and `3` of a round, and the core fact on the frames

In the frames `1` (the exchange of the coordinates) and `3` (the exchange followed by the
reflection of the vertical coordinate and the translation by `L + 1`), the copy of the search
with the tiles `s × r` and `n × m` is a step, or a rejection, of the procedure in the normal
position of the frame (`frame1_core`, `frame3_core`).

With the four frames, the completeness of the search (`FoundOK`) gives the core fact on the
frames (`frameCore_of_found`), hence the decision of the general case in polynomial time
(`genInP_of_found`).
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
include hg hR hbd ho hNB ht exy hL hbig hβ₁ hβ₂

/-- **The frame `1`.** -/
theorem frame1_core (hFO : FoundOK s r n m) (h1 : frameD C c₀ t = 1) :
    (¬ RoundT m n r s C c₀ t xs ys L 1 0 0 0 →
      NStep s r n m (trD C) (trL β₁) (trL β₂) (bwalk C c₀ t).2 (bwalk C c₀ t).1
        (trD (RemX m n r s C c₀ t xs ys L))) ∧
    (RoundT m n r s C c₀ t xs ys L 1 0 0 0 →
      NReject s r n m (trD C) (trL β₁) (trL β₂) (bwalk C c₀ t).2 (bwalk C c₀ t).1) := by
  have hpar : ((frameD C c₀ t = 0 ∨ frameD C c₀ t = 2) ∧ s = m ∧ r = n ∧ n = r ∧ m = s) ∨
      ((frameD C c₀ t = 1 ∨ frameD C c₀ t = 3) ∧ s = s ∧ r = r ∧ n = n ∧ m = m) :=
    Or.inr ⟨Or.inl h1, rfl, rfl, rfl, rfl⟩
  obtain ⟨xt, X, e₀, H, hin, hout, hyt⟩ := front_copyH hg hbd ho ht exy hL hbig hpar
  obtain ⟨⟨x, y, eE, hpm⟩, yX, hpX⟩ := copy_points H
  have htE : timeE C c₀ t = t := by unfold timeE; rw [ite_eq_right (by omega)]
  rw [htE, exy] at eE
  obtain ⟨rfl, rfl⟩ := natCell_inj eE
  have hp1 : ptY (frameD C c₀ t) L xs ys = xs := by rw [h1]; rfl
  rw [hp1, h1] at hpm
  rw [h1] at hpX
  unfold PtMap at hpm hpX
  have hxt : xt = ys := by omega
  have hX : X = ys := by omega
  -- the second label at the left end of the chosen edge
  have hnorm : FP.swap (FP.mul (FP.inv (β₂ ((xs : Int), (ys : Int))))
      (β₂ (psiP (frameD C c₀ t) L ((xt : Int), (ptY (frameD C c₀ t) L xs ys : Int))))) =
      FP.one.hz ((xt : Int) - X) := by
    rw [hp1, h1, psiP_one, hxt, hX]
    show FP.swap (FP.mul _ (β₂ ((xs : Int), (ys : Int)))) = _
    rw [FP.inv_mul, FP.swap_one, Int.sub_self, FP.hz_zero]
  have G := frame_foundH hbd hR ho hNB ht exy hL hbig FP.swap FP.swap
    (fun g j => by rw [h1]; exact codeAt_swap g j) (fun g j => by rw [h1]; exact codeAt_swap g j)
    FP.len_swap FP.len_swap hβ₁ hβ₂ H hin hout hyt hnorm
  have V := frame_visH (m := m) (n := n) (r := r) (s := s) hbd hR ho hNB exy hL
  have hD : ∀ c, VCset (FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L) c ↔ trD C c := by
    intro c; rw [vcset_iff hbd c, h1, psiC_one]; rfl
  have h₁ : ∀ c, FP.swap (β₁ (psiP (frameD C c₀ t) L c)) = trL β₁ c := by
    intro c; rw [h1, psiP_one]; rfl
  have h₂ : ∀ c, FP.swap (FP.mul (FP.inv (β₂ ((xs : Int), (ys : Int))))
      (β₂ (psiP (frameD C c₀ t) L c))) =
      FP.mul (FP.swap (FP.inv (β₂ ((xs : Int), (ys : Int))))) (trL β₂ c) := by
    intro c; rw [FP.swap_mul, h1, psiP_one]; rfl
  have hx : (xt : Int) = ((xs : Int), (ys : Int)).2 := by rw [hxt]
  have hy : ((ptY (frameD C c₀ t) L xs ys : Nat) : Int) = ((xs : Int), (ys : Int)).1 := by
    rw [hp1]
  rw [exy]
  refine ⟨fun hnr => ?_, fun hr => ?_⟩
  · have hnr' := fun h => hnr ((roundRej_iff hL hpar).mpr h)
    have hS := copy_nstep H G V hFO (by omega) hnr'
    have hsub := (copy_remOK H (by omega) hin hout hyt hnr').1
    exact (nStep_mul_iff (FP.swap (FP.inv (β₂ ((xs : Int), (ys : Int)))))).mp
      (nStep_congr hD h₁ h₂ hx hy (fun c => by
        rw [remSet_remX hbd hL hpar hsub c, h1, psiC_one]; rfl) hS)
  · have hJ := copy_nreject H G V hFO (by omega) ((roundRej_iff hL hpar).mp hr)
    exact (nReject_mul_iff (FP.swap (FP.inv (β₂ ((xs : Int), (ys : Int)))))).mp
      (nReject_congr hD h₁ h₂ hx hy hJ)

include hβ₂' in
/-- **The frame `3`.** -/
theorem frame3_core (hFO : FoundOK s r n m) (h3 : frameD C c₀ t = 3) :
    (¬ RoundT m n r s C c₀ t xs ys L 1 0 0 0 →
      NStep s r n m (rfD (trD C)) (rfL (trL β₁)) (rfL (trL β₂)) (bwalk C c₀ (t + 1)).2
        (-(bwalk C c₀ (t + 1)).1) (rfD (trD (RemX m n r s C c₀ t xs ys L)))) ∧
    (RoundT m n r s C c₀ t xs ys L 1 0 0 0 →
      NReject s r n m (rfD (trD C)) (rfL (trL β₁)) (rfL (trL β₂)) (bwalk C c₀ (t + 1)).2
        (-(bwalk C c₀ (t + 1)).1)) := by
  have hpar : ((frameD C c₀ t = 0 ∨ frameD C c₀ t = 2) ∧ s = m ∧ r = n ∧ n = r ∧ m = s) ∨
      ((frameD C c₀ t = 1 ∨ frameD C c₀ t = 3) ∧ s = s ∧ r = r ∧ n = n ∧ m = m) :=
    Or.inr ⟨Or.inr h3, rfl, rfl, rfl, rfl⟩
  obtain ⟨xt, X, e₀, H, hin, hout, hyt⟩ := front_copyH hg hbd ho ht exy hL hbig hpar
  obtain ⟨⟨x, y, eE, hpm⟩, yX, hpX⟩ := copy_points H
  have htE : timeE C c₀ t = t + 1 := by unfold timeE; rw [ite_eq_left (Or.inr h3)]
  rw [htE] at eE
  have hstep : bwalk C c₀ t = ((bwalk C c₀ (t + 1)).1, (bwalk C c₀ (t + 1)).2 + 1) := by
    rcases chosen_step ho t with ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨_, e, _⟩
    · omega
    · omega
    · omega
    · exact e
  have hq : bwalk C c₀ (t + 1) = ((bwalk C c₀ t).1, (bwalk C c₀ t).2 - 1) := by
    rw [hstep]; exact Prod.ext rfl (by dsimp only; omega)
  rw [eE, exy] at hstep
  have hxs : xs = x := by have := congrArg Prod.fst hstep; dsimp only at this; omega
  have hys : ys = y + 1 := by have := congrArg Prod.snd hstep; dsimp only at this; omega
  have hxL : xs ≤ L := (bwalk_coords_of hbd ho t).elim fun a h => by
    obtain ⟨b, e, _, h2, _, _⟩ := h
    rw [exy] at e
    obtain ⟨rfl, rfl⟩ := natCell_inj e
    exact h2
  have hp3 : ptY (frameD C c₀ t) L xs ys = L + 1 - xs := by rw [h3]; rfl
  rw [hp3, h3] at hpm
  rw [h3] at hpX
  unfold PtMap at hpm hpX
  have hxt : xt = y := by omega
  have hX : X = ys := by omega
  -- the second label at the left end of the chosen edge
  have hnorm : (fun g : FP r n => FP.flip false (FP.swap g))
      (FP.mul (FP.inv (β₂ ((xs : Int), (ys : Int))))
        (β₂ (psiP (frameD C c₀ t) L ((xt : Int), (ptY (frameD C c₀ t) L xs ys : Int))))) =
      FP.one.hz ((xt : Int) - X) := by
    have hc : ((((L : Int) + 1 - ((L + 1 - xs : Nat) : Int)), (xt : Int)) : Cell) =
        bwalk C c₀ (t + 1) := by
      rw [eE]
      exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    show FP.flip false (FP.swap (FP.mul _ (β₂ (psiP (frameD C c₀ t) L
      ((xt : Int), (ptY (frameD C c₀ t) L xs ys : Int)))))) = _
    rw [hp3, h3, psiP_three, hc, ← hβ₂' (t + 1)]
    show FP.flip false (FP.swap (FP.mul _
      (bmove (bwalk C c₀ t) (bwalk C c₀ (t + 1)) (blab r n C c₀ t)))) = _
    rw [bmove_south hq, hβ₂' t, exy, FP.mul_vz, FP.inv_mul, FP.swap_vz, FP.swap_one,
      FP.flip_hz_V, FP.flip_one, show (xt : Int) - X = -1 by omega]
  have G := frame_foundH hbd hR ho hNB ht exy hL hbig (fun g : FP m s => FP.flip false (FP.swap g))
    (fun g : FP r n => FP.flip false (FP.swap g))
    (fun g j => by rw [h3]; exact codeAt_flip_swap g j)
    (fun g j => by rw [h3]; exact codeAt_flip_swap g j)
    (fun g => by show (FP.flip false (FP.swap g)).len = _; rw [FP.len_flip, FP.len_swap])
    (fun g => by show (FP.flip false (FP.swap g)).len = _; rw [FP.len_flip, FP.len_swap])
    hβ₁ hβ₂ H hin hout hyt hnorm
  have V := frame_visH (m := m) (n := n) (r := r) (s := s) hbd hR ho hNB exy hL
  have hcell : ∀ c : Cell, (((L : Int) - c.2, c.1) : Cell) =
      (-(c.2 - ((L : Int) + 1)) - 1, c.1) := fun c => Prod.ext (by dsimp only; omega) rfl
  have hpt : ∀ c : Cell, (((L : Int) + 1 - c.2, c.1) : Cell) =
      (-(c.2 - ((L : Int) + 1)), c.1) := fun c => Prod.ext (by dsimp only; omega) rfl
  have hD : ∀ c, VCset (FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L) c ↔
      shiftD (rfD (trD C)) ((L : Int) + 1) c := by
    intro c
    rw [vcset_iff hbd c, h3, psiC_three, hcell]
    rfl
  have h₁ : ∀ c, (fun g : FP m s => FP.flip false (FP.swap g)) (β₁ (psiP (frameD C c₀ t) L c)) =
      shiftL (rfL (trL β₁)) ((L : Int) + 1) c := by
    intro c; show FP.flip false (FP.swap _) = _; rw [h3, psiP_three, hpt]; rfl
  have h₂ : ∀ c, (fun g : FP r n => FP.flip false (FP.swap g))
      (FP.mul (FP.inv (β₂ ((xs : Int), (ys : Int)))) (β₂ (psiP (frameD C c₀ t) L c))) =
      FP.mul (FP.flip false (FP.swap (FP.inv (β₂ ((xs : Int), (ys : Int))))))
        (shiftL (rfL (trL β₂)) ((L : Int) + 1) c) := by
    intro c
    show FP.flip false (FP.swap _) = _
    rw [FP.swap_mul, FP.flip_mul, h3, psiP_three, hpt]
    rfl
  have hx : (xt : Int) = (bwalk C c₀ (t + 1)).2 := by rw [eE, hxt]
  have hy : ((ptY (frameD C c₀ t) L xs ys : Nat) : Int) =
      -(bwalk C c₀ (t + 1)).1 + ((L : Int) + 1) := by
    rw [hp3, eE]; dsimp only; omega
  refine ⟨fun hnr => ?_, fun hr => ?_⟩
  · have hnr' := fun h => hnr ((roundRej_iff hL hpar).mpr h)
    have hS := copy_nstep H G V hFO (by omega) hnr'
    have hsub := (copy_remOK H (by omega) hin hout hyt hnr').1
    exact (nStep_shift_iff ((L : Int) + 1)).mp
      ((nStep_mul_iff (FP.flip false (FP.swap (FP.inv (β₂ ((xs : Int), (ys : Int))))))).mp
        (nStep_congr hD h₁ h₂ hx hy (fun c => by
          rw [remSet_remX hbd hL hpar hsub c, h3, psiC_three, hcell]; rfl) hS))
  · have hJ := copy_nreject H G V hFO (by omega) ((roundRej_iff hL hpar).mp hr)
    exact (nReject_shift_iff ((L : Int) + 1)).mp
      ((nReject_mul_iff (FP.flip false (FP.swap (FP.inv (β₂ ((xs : Int), (ys : Int))))))).mp
        (nReject_congr hD h₁ h₂ hx hy hJ))

end frames

/-- **The core fact on the frames from the completeness of the search.** -/
theorem frameCore_of_found (hfound : ∀ m n r s, IsGenPair m n r s → FoundOK m n r s) :
    ∀ m n r s, IsGenPair m n r s → FrameCore m n r s := by
  intro m n r s hg C c₀ L t xs ys hR htile hbd hc₀ hN ht exy hL hbig
  have ho : Topo.BoundaryPoint C c₀ :=
    isBoundaryPoint_iff.mp ⟨Or.inl hc₀.1, fun hin => hc₀.below hin.2.2.2⟩
  have hNB : ∀ γ : List Cell, γ.Nodup → (∀ p ∈ γ, Topo.BoundaryPoint C p) → γ.length ≤ L :=
    fun γ hγ hp => hN γ hγ (fun p hpγ => (isBoundaryPoint_iff.mpr (hp p hpγ)).1)
  have hoB : Topo.BoundaryPoint C ((xs : Int), (ys : Int)) := by
    rw [← exy]; exact (bwalk_bEdge ho t).1
  obtain ⟨hβ₁, hβ₂', hβ₂⟩ := tiled_labels (m := m) (n := n) (r := r) (s := s) hR htile ho hNB hoB
  have hgB : IsGenPair s r n m := ⟨hg.2.2.2.1, hg.2.2.1, hg.2.1, hg.1,
    Nat.Coprime.symm hg.2.2.2.2.2, Nat.Coprime.symm hg.2.2.2.2.1⟩
  have hFA := hfound m n r s hg
  have hFB := hfound s r n m hgB
  have hd : frameD C c₀ t < 4 := stepDir_lt _ _
  have : frameD C c₀ t = 0 ∨ frameD C c₀ t = 1 ∨ frameD C c₀ t = 2 ∨ frameD C c₀ t = 3 := by
    omega
  rcases this with h0 | h1 | h2 | h3
  · obtain ⟨hS, hJ⟩ := frame0_core hg hR hbd ho hNB ht exy hL hbig hβ₁ hβ₂ hFA h0
    exact ⟨fun hnr => ⟨fun _ => hS hnr, fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega)⟩,
      fun hr => ⟨fun _ => hJ hr, fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩⟩
  · obtain ⟨hS, hJ⟩ := frame1_core hg hR hbd ho hNB ht exy hL hbig hβ₁ hβ₂ hFB h1
    exact ⟨fun hnr => ⟨fun h => absurd h (by omega), fun _ => hS hnr,
        fun h => absurd h (by omega), fun h => absurd h (by omega)⟩,
      fun hr => ⟨fun h => absurd h (by omega), fun _ => hJ hr, fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩⟩
  · obtain ⟨hS, hJ⟩ := frame2_core hg hR hbd ho hNB ht exy hL hbig hβ₁ hβ₂' hβ₂ hFA h2
    exact ⟨fun hnr => ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun _ => hS hnr, fun h => absurd h (by omega)⟩,
      fun hr => ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ => hJ hr,
        fun h => absurd h (by omega)⟩⟩
  · obtain ⟨hS, hJ⟩ := frame3_core hg hR hbd ho hNB ht exy hL hbig hβ₁ hβ₂' hβ₂ hFB h3
    exact ⟨fun hnr => ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => hS hnr⟩,
      fun hr => ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => hJ hr⟩⟩

/-- **The general case in polynomial time, from the completeness of the search.** -/
theorem genInP_of_found (hfound : ∀ m n r s, IsGenPair m n r s → FoundOK m n r s) : GenInP :=
  genInP_of_frameCore (frameCore_of_found hfound)

end Tiling.Rect2
