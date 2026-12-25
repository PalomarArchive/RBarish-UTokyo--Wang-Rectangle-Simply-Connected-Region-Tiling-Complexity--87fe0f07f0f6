module

public import Tiling.Rect2.MachGProposal
import Lean.Elab.Tactic.Omega

/-!
# The completeness of the search of a copy

A proposal that passes its tests in the frame of a copy of the search makes the search find a
lower edge (`foundOK_holds`). The lower edge `(xl, y₀)` of the proposal is visited by the second
walk at some time `t₀ ≤ L`; the code list of the label at `t₀` shows the runs of the proposal
from the top down; no left end `A i` of a run is bad (`pass_not_bad`): it is low, its run fits
below `L` and lies in the virtual cells, and the labels at the points of its bottom and top with a
missing neighbor cell are the prescribed ones, so the tests of the windows pass. Hence the left
ends are reachable from the top down (`pass_reach`), and `t₀` is a found lower edge.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

variable {mm nn rr ss : Nat} {F : FR} {vk : Nat → Nat → Option Nat} {yt L xt X e₀ tE : Nat}
  {lab₁ : Nat → FP mm ss} {lab₂ : Nat → FP rr nn} {β₁ : Cell → FP mm ss} {β₂ : Cell → FP rr nn}
  {xl : Nat} {k : Nat} {A : Nat → Int} {Ls : Nat → Nat} {y₀ : Nat}

/-- **No left end of a run of a proposal that passes its tests is bad.** -/
theorem pass_not_bad (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂)
    (P : PropOK mm nn rr ss (VCset F) β₁ β₂ (xt : Int) (yt : Int) (xl : Int) k A Ls (y₀ : Int))
    {t₀ : Nat} (ht₀ : t₀ ≤ L) (hlab : lab₂ t₀ = β₂ ((xl : Int), (y₀ : Int))) {i : Nat}
    (hi : i < k) : ¬ BadT mm nn rr ss F vk yt L 0 t₀ (passPos rr A (X : Int) k i) (A i).toNat := by
  have hR := pass_runs H G P hlab (k - 1 - i) (by omega)
  rw [show k - 1 - (k - 1 - i) = i by omega] at hR
  have hT := pass_topP H G P hlab hi
  have hj := RunsC.pos_lt H ht₀ hR
  obtain ⟨hA1, hAW, hy1, hylt, hyL⟩ := pass_run_bd H P hi
  have hAn : ((A i).toNat : Int) = A i := Int.toNat_of_nonneg (by omega)
  have hWc : ((mm * rr : Nat) : Int) = (mm : Int) * (rr : Int) := Int.natCast_mul mm rr
  rw [bad_iff H ht₀ (by omega) (by omega) hR hT]
  -- the low element
  obtain ⟨ℓ₀, _, hlo⟩ := H.lo
  obtain ⟨_, hlast, _, _, _⟩ := loT_lowElt H G hlo
  have hlow : DvdN mm ((A i).toNat + e₀) xt := by
    have := P.low i hi
    rw [hlast] at this
    unfold DvdN
    rwa [Int.natCast_add, hAn, show A i + (e₀ : Int) - (xt : Int) = A i - (xt : Int) + e₀ by
      omega]
  unfold BadCore
  rintro (h | h | ⟨x, _, hx1, hx2, hcase⟩)
  · exact h hlow
  · omega
  · have hx1' : A i ≤ (x : Int) := by omega
    have hx2' : (x : Int) < A i + (mm : Int) * (rr : Int) := by omega
    rcases hcase with ⟨y, _, hy1', hy2', hnot⟩ | ⟨hyB, hnot, hfail⟩ | ⟨hnot, hfail⟩
    · -- the cells of the run
      apply hnot
      apply vcset_natCast_iff.mp
      exact P.cells i hi x y hx1' hx2' (by rw [ord_natCast]; omega)
        (by rw [ord_natCast]; omega)
    · -- the bottom of the run
      have hout : ¬ VCset F ((x : Int), ord ss (y₀ : Int) Ls i - 1) := by
        rw [ord_natCast, show ((ordN ss y₀ Ls i : Nat) : Int) - 1 =
          ((ordN ss y₀ Ls i - 1 : Nat) : Int) by omega]
        exact fun hv => hnot (vcset_natCast_iff.mp hv)
      obtain ⟨hb1, hb2⟩ := pass_lab_bot G P hi hx1' hx2' hout
      rw [ord_natCast] at hb1 hb2
      rcases hfail with hg1 | ⟨t₂, _, h62, hfail⟩
      · exact g1T_not_of_lab H G hlow (by rw [hb1, hAn]) hg1
      · obtain ⟨ht₂L, _, _, hl2⟩ := G.vis₂ _ _ _ h62
        obtain ⟨hpre, hlen, hne⟩ := pass_pre H G P hlab hi
        exact g2BotFail_not_of_lab H G ht₂L hlen hne (by rw [hl2, hb2, hpre, hAn]) hfail
    · -- the top of the run
      have hout : ¬ VCset F ((x : Int), ord ss (y₀ : Int) Ls (i + 1)) := by
        rw [ord_natCast]
        exact fun hv => hnot (vcset_natCast_iff.mp hv)
      by_cases hlast : i + 1 = k
      · obtain ⟨ht1, ht2⟩ := pass_lab_top_last G P hlast hx1' hx2' hout
        rw [ord_natCast] at ht1 ht2
        rcases hfail with hg1 | ⟨t₂, _, h62, hfail⟩
        · exact g1T_not_of_lab H G hlow (by rw [ht1, hAn]) hg1
        · obtain ⟨ht₂L, _, _, hl2⟩ := G.vis₂ _ _ _ h62
          have hj1 : passPos rr A (X : Int) k i ≤ 1 := by
            unfold passPos
            have := chFirst_le rr A (X : Int) k
            rw [show k - 1 - i = 0 by omega]
            omega
          exact g2TopFail_not_first H G ht₂L hj1 (by rw [hl2, ht2]) hfail
      · obtain ⟨ht1, ht2⟩ := pass_lab_top G P (by omega) hx1' hx2' hout
        rw [ord_natCast] at ht1 ht2
        rcases hfail with hg1 | ⟨t₂, _, h62, hfail⟩
        · exact g1T_not_of_lab H G hlow (by rw [ht1, hAn]) hg1
        · obtain ⟨ht₂L, _, _, hl2⟩ := G.vis₂ _ _ _ h62
          obtain ⟨hpre, hlen, hne⟩ := pass_pre H G P hlab (i := i + 1) (by omega)
          have hpos : passPos rr A (X : Int) k i - 1 = passPos rr A (X : Int) k (i + 1) + 1 := by
            unfold passPos; omega
          have hA1' := (pass_run_bd H P (i := i + 1) (by omega)).1
          have hAn' : ((A (i + 1)).toNat : Int) = A (i + 1) := Int.toNat_of_nonneg (by omega)
          have hgap := pass_code_gap H G P hlab (i := i) (by omega)
          refine g2TopFail_not_later H G ht₂L (A' := (A (i + 1)).toNat) (by unfold passPos; omega)
            (by rw [hpos]; exact hlen) (by rw [hpos]; exact hne) hgap ?_
            (by rw [hl2, ht2, hpos, hpre, hAn']) hfail
          rw [hAn, hAn']
          exact dvd_rexp_sub_arg (by have := H.rr_pos; omega) _

/-- **The left ends of the runs of a proposal are reachable**, from the top down. -/
theorem pass_reach (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂)
    (P : PropOK mm nn rr ss (VCset F) β₁ β₂ (xt : Int) (yt : Int) (xl : Int) k A Ls (y₀ : Int))
    {t₀ : Nat} (ht₀ : t₀ ≤ L) (hlab : lab₂ t₀ = β₂ ((xl : Int), (y₀ : Int))) :
    ∀ d, d < k → ReT mm nn rr ss F vk yt L 0 t₀ (passPos rr A (X : Int) k (k - 1 - d))
      (A (k - 1 - d)).toNat := by
  have hWc : ((mm * rr : Nat) : Int) = (mm : Int) * (rr : Int) := Int.natCast_mul mm rr
  have hrr := H.rr_pos
  intro d
  induction d with
  | zero =>
    intro hk
    have hR := pass_runs H G P hlab 0 hk
    rw [Nat.sub_zero] at hR
    have hj := RunsC.pos_lt H ht₀ hR
    obtain ⟨hA1, hAW, _, _, hyL⟩ := pass_run_bd H P (i := k - 1) (by omega)
    have hAn : ((A (k - 1)).toNat : Int) = A (k - 1) := Int.toNat_of_nonneg (by omega)
    have hbad := pass_not_bad H G P ht₀ hlab (i := k - 1) (by omega)
    have hhi := P.hi
    rw [Nat.sub_zero]
    apply LFP.closed (monoR_reach _ _ _ _ _ _ L) (Nat.zero_le _) ht₀ (by omega) (by omega)
    refine ⟨rfl, Or.inl ⟨?_, ⟨ordN ss y₀ Ls (k - 1), by omega,
      ⟨Nat.zero_le _, ht₀, by omega, by omega, rfl, hR⟩⟩, xt, by have := H.xt_le; omega, yt,
      by have := H.yt_le; omega, (H.k1 _ _).mpr ⟨rfl, rfl⟩, by omega, by omega, X,
      by have := H.X_le; omega, (H.k2 _).mpr rfl, ?_, fun h => hbad h.2.2.2.2⟩⟩
    · unfold passPos
      have := chFirst_le rr A (X : Int) k
      rw [show k - 1 - (k - 1) = 0 by omega]
      omega
    · unfold passPos
      rw [show k - 1 - (k - 1) = 0 by omega, Nat.mul_zero, Nat.add_zero]
      by_cases h0 : chFirst rr A (X : Int) k = 0
      · left
        refine ⟨h0, ?_⟩
        unfold chFirst at h0
        split at h0
        · unfold DvdN; rw [hAn]; assumption
        · omega
      · right
        have h1 : chFirst rr A (X : Int) k = 1 := by have := chFirst_le rr A (X : Int) k; omega
        have hc0 := pass_code_first H G P hlab h1
        have hc0L := (H.vk_bd _ _ _ ht₀ hc0).2
        refine ⟨h1, rexp rr (A (k - 1) - X), by omega,
          (H.c4 _ _ _).mpr ⟨ht₀, Nat.zero_le _, hc0L, hc0⟩, rexp_lt_of_period_pos (by omega) _, ?_⟩
        unfold DvdN
        have := dvd_rexp_sub_arg (p := rr) (by omega) (A (k - 1) - X)
        have := Int.dvd_neg.mpr this
        rw [Int.natCast_add, hAn]
        rwa [show -((rexp rr (A (k - 1) - X) : Int) - (A (k - 1) - X)) =
          A (k - 1) - ((X : Int) + (rexp rr (A (k - 1) - X) : Int)) by omega] at this
  | succ d ih =>
    intro hk
    have hprev := ih (by omega)
    have hR := pass_runs H G P hlab (d + 1) hk
    have hj := RunsC.pos_lt H ht₀ hR
    obtain ⟨hA1, hAW, _, _, hyL⟩ := pass_run_bd H P (i := k - 1 - (d + 1)) (by omega)
    obtain ⟨hA1', hAW', _, _, _⟩ := pass_run_bd H P (i := k - 1 - d) (by omega)
    have hAn : ((A (k - 1 - (d + 1))).toNat : Int) = A (k - 1 - (d + 1)) :=
      Int.toNat_of_nonneg (by omega)
    have hAn' : ((A (k - 1 - d)).toNat : Int) = A (k - 1 - d) := Int.toNat_of_nonneg (by omega)
    have hbad := pass_not_bad H G P ht₀ hlab (i := k - 1 - (d + 1)) (by omega)
    have hgap := pass_code_gap H G P hlab (i := k - 1 - (d + 1)) (by omega)
    rw [show k - 1 - (d + 1) + 1 = k - 1 - d by omega] at hgap
    have hgL := (H.vk_bd _ _ _ ht₀ hgap).2
    have hstep := P.step (k - 1 - (d + 1)) (by omega)
    rw [show k - 1 - (d + 1) + 1 = k - 1 - d by omega] at hstep
    have hpos : passPos rr A (X : Int) k (k - 1 - (d + 1)) - 2 =
        passPos rr A (X : Int) k (k - 1 - d) := by
      unfold passPos; omega
    have hprevL := LFP.bound hprev
    apply LFP.closed (monoR_reach _ _ _ _ _ _ L) (Nat.zero_le _) ht₀ (by omega) (by omega)
    refine ⟨rfl, Or.inr ⟨?_, (A (k - 1 - d)).toNat, by omega, ?_,
      rexp rr (A (k - 1 - (d + 1)) - A (k - 1 - d)), by omega,
      (H.c4 _ _ _).mpr ⟨ht₀, by omega, hgL, hgap⟩, rexp_lt_of_period_pos (by omega) _,
      ⟨ordN ss y₀ Ls (k - 1 - (d + 1)), by omega,
        ⟨Nat.zero_le _, ht₀, by omega, by omega, rfl, hR⟩⟩, ?_, ?_, by omega, by omega,
      fun h => hbad h.2.2.2.2⟩⟩
    · unfold passPos; omega
    · rw [hpos]
      exact ⟨Nat.zero_le _, ht₀, by omega, by omega, hprev⟩
    · unfold DvdN
      have := dvd_rexp_sub_arg (p := rr) (by omega) (A (k - 1 - (d + 1)) - A (k - 1 - d))
      have := Int.dvd_neg.mpr this
      rw [Int.natCast_add, hAn, hAn']
      rwa [show -((rexp rr (A (k - 1 - (d + 1)) - A (k - 1 - d)) : Int) -
          (A (k - 1 - (d + 1)) - A (k - 1 - d))) =
        A (k - 1 - (d + 1)) - (A (k - 1 - d) +
          (rexp rr (A (k - 1 - (d + 1)) - A (k - 1 - d)) : Int)) by omega] at this
    · intro he
      have : ((A (k - 1 - (d + 1))).toNat : Int) = ((A (k - 1 - d)).toNat : Int) := by rw [he]
      omega

/-- **The completeness of the search of a copy**, for all virtual tiles. -/
theorem foundOK_all (mm nn rr ss : Nat) : FoundOK mm nn rr ss := by
  intro F vk yt L xt X e₀ tE lab₁ lab₂ β₁ β₂ H G xl k A Ls y₀ P
  have hss := H.ss_pos
  have hL0 := (P.len 0 P.pos).1
  have hord : y₀ < ord ss y₀ Ls 1 := by
    show y₀ < y₀ + (ss : Int) * (Ls 0 : Int)
    have := Int.mul_pos (show (0 : Int) < ss by omega) (show (0 : Int) < Ls 0 by omega)
    omega
  obtain ⟨xn, yn, hxy, h6⟩ := P.cells 0 P.pos xl y₀ P.lo.1 P.lo.2.1 (Int.le_refl _) hord
  have e1 : xl = (xn : Int) := congrArg Prod.fst hxy
  have e2 : y₀ = (yn : Int) := congrArg Prod.snd hxy
  subst e1 e2
  have hb := H.vc_bd xn yn h6
  have hbelow : ¬ F.r6 0 xn (yn - 1) 0 := by
    intro h
    apply P.lo.2.2
    rw [show (yn : Int) - 1 = ((yn - 1 : Nat) : Int) by omega]
    exact vcset_natCast_iff.mpr h
  obtain ⟨t₀, ht₀, h62⟩ := G.low_vis xn yn h6 hb.2.2.1 hbelow
  obtain ⟨_, _, _, hlab⟩ := G.vis₂ _ _ _ h62
  have hre := pass_reach H G P ht₀ hlab (k - 1) (by have := P.pos; omega)
  rw [show k - 1 - (k - 1) = 0 by omega] at hre
  have hR := pass_runs H G P hlab (k - 1) (by have := P.pos; omega)
  rw [show k - 1 - (k - 1) = 0 by omega] at hR
  obtain ⟨hA1, _, _, _, _⟩ := pass_run_bd H P (i := 0) P.pos
  have hAn : ((A 0).toNat : Int) = A 0 := Int.toNat_of_nonneg (by omega)
  have hWc : ((mm * rr : Nat) : Int) = (mm : Int) * (rr : Int) := Int.natCast_mul mm rr
  have hlo := P.lo
  refine ⟨t₀, ht₀, (found_iff H ht₀).mpr ⟨xn, yn, h62, h6, hb.2.2.1, hbelow, _, _, hR, hre,
    by omega, by omega⟩⟩

/-- **The completeness of the search of a copy** for the virtual tiles of a general pair. -/
theorem foundOK_holds (m n r s : Nat) (_hg : IsGenPair m n r s) : FoundOK m n r s :=
  foundOK_all m n r s

end Tiling.Rect2
