module

public import Tiling.Rect2.MachGPathL
import Lean.Elab.Tactic.Omega

/-!
# The prescribed values along the chosen path

A reachable left end passes the local tests of its run: at the points of its bottom and top with
a missing virtual cell, no visit of the first or the second walk fails its test
(`pass_of_reach`). Along the chosen path of a found lower edge, with the label `w` of the second
walk at the lower edge, the prescribed values of the stair of the path are the prefixes of `w`
up to the code of each run followed by `h^(-A i)` (`pval_path`), and the prescribed value at the
top of the stair is `h^(-X)` (`pval_top`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

variable {mm nn rr ss : Nat} {F : FR} {vk : Nat → Nat → Option Nat} {yt L xt X e₀ tE : Nat}
  {lab₁ : Nat → FP mm ss} {lab₂ : Nat → FP rr nn} {β₁ : Cell → FP mm ss} {β₂ : Cell → FP rr nn}

/-- **The local tests passed by a reachable left end**: at a point of the bottom (top) of its run
with no virtual cell below (above), no visit of a walk fails its test. -/
theorem pass_of_reach (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) {ℓ₀ : Nat} (hℓ₀ : ℓ₀ ≤ L)
    (hlo : LoT mm nn F L 0 e₀ ℓ₀ 0) {t₀ j A yB yT : Nat}
    (h : ReT mm nn rr ss F vk yt L 0 t₀ j A) (hB : RunsC (vk t₀) rr nn ss yt j yB)
    (hT : TopP rr nn ss (vk t₀) yt j yT) {x : Nat} (hx1 : A ≤ x) (hx2 : x < A + mm * rr) :
    (1 ≤ yB → ¬ F.r6 0 x (yB - 1) 0 →
      (∀ t₁, t₁ ≤ L → F.r6 1 t₁ x yB → ¬ G1TestFail mm F.r2 F.r6 F.r8 L t₁ x tE xt e₀ ℓ₀) ∧
      (∀ t₂, t₂ ≤ L → F.r6 2 t₂ x yB → ¬ G2BotFail rr F.r5 F.r6 F.r7 L t₂ t₀ j A x)) ∧
    (¬ F.r6 0 x yT 0 →
      (∀ t₁, t₁ ≤ L → F.r6 1 t₁ x yT → ¬ G1TestFail mm F.r2 F.r6 F.r8 L t₁ x tE xt e₀ ℓ₀) ∧
      (∀ t₂, t₂ ≤ L → F.r6 2 t₂ x yT → ¬ G2TopFail rr F.r5 F.r6 F.r7 L t₂ t₀ j A x X)) := by
  obtain ⟨ht, hj, hA, _, hbad, _⟩ := reach_inv H h
  rw [bad_iff H ht hj hA hB hT] at hbad
  have hW := (reach_good H h hB hT).2.1
  have hyB : yB ≤ L := by have := hB.le_yt; have := H.yt_le; omega
  have hyT : yT ≤ L := by
    rcases hT with ⟨_, rfl⟩ | ⟨_, h'⟩
    · exact H.yt_le
    · have := h'.le_yt; have := H.yt_le; omega
  have g1 : ∀ y t₁, y ≤ L → t₁ ≤ L → F.r6 1 t₁ x y →
      G1TestFail mm F.r2 F.r6 F.r8 L t₁ x tE xt e₀ ℓ₀ → Bnd L (G1T mm nn F L) 0 x y 0 :=
    fun y t₁ hy ht₁ h6 hf => ⟨by omega, by omega, hy, by omega, rfl, rfl, t₁, by omega, h6, tE,
      by have := G.tE_le; omega, (G.tE_iff _).mpr rfl, xt, by have := H.xt_le; omega, yt,
      by have := H.yt_le; omega, (H.k1 _ _).mpr ⟨rfl, rfl⟩, e₀, by have := H.e₀_le; omega,
      ℓ₀, by omega, ⟨by omega, by have := H.e₀_le; omega, hℓ₀, by omega, hlo⟩, hf⟩
  refine ⟨fun h1 h0 => ⟨fun t₁ ht₁ h6 hf => ?_, fun t₂ ht₂ h6 hf => ?_⟩,
    fun h0 => ⟨fun t₁ ht₁ h6 hf => ?_, fun t₂ ht₂ h6 hf => ?_⟩⟩
  · exact hbad (Or.inr (Or.inr ⟨x, by omega, hx1, hx2,
      Or.inr (Or.inl ⟨h1, h0, Or.inl (g1 yB t₁ hyB ht₁ h6 hf)⟩)⟩))
  · exact hbad (Or.inr (Or.inr ⟨x, by omega, hx1, hx2,
      Or.inr (Or.inl ⟨h1, h0, Or.inr ⟨t₂, by omega, h6, hf⟩⟩)⟩))
  · exact hbad (Or.inr (Or.inr ⟨x, by omega, hx1, hx2,
      Or.inr (Or.inr ⟨h0, Or.inl (g1 yT t₁ hyT ht₁ h6 hf)⟩)⟩))
  · exact hbad (Or.inr (Or.inr ⟨x, by omega, hx1, hx2,
      Or.inr (Or.inr ⟨h0, Or.inr ⟨t₂, by omega, h6, hf⟩⟩)⟩))

/-- The code at the position of a run is the power of `V` of the run. -/
theorem runsC_syl {v : Nat → Option Nat} {rr nn ss yt j y y' : Nat} (hns : Nat.Coprime nn ss)
    (h : RunsC v rr nn ss yt j y) (hT : TopP rr nn ss v yt j y') :
    ∃ cd, v j = some cd ∧ rr < cd ∧ RunLy rr nn ss cd y y' := by
  rcases hT with ⟨hj, rfl⟩ | ⟨hj, hp⟩
  · obtain ⟨cd, h1, h2, h3, _⟩ := h.first hj
    exact ⟨cd, h1, h2, h3⟩
  · obtain ⟨y'', c1, cd, hp', _, _, h2, h2', h3⟩ := h.prev hj
    have e := RunsC.unique hns hp hp'
    subst e
    exact ⟨cd, h2, h2', h3⟩

/-- The power of `V` of a run of `Ls` layers. -/
theorem runLy_dvd {rr nn ss cd y : Nat} {Ls : Nat} (hss : 1 ≤ ss) (hcd : rr < cd)
    (h : RunLy rr nn ss cd y (y + ss * Ls)) :
    (nn : Int) ∣ ((cd : Int) - rr) + (ss : Int) * (Ls : Int) := by
  obtain ⟨L', _, _, ⟨q, _, hq⟩, e⟩ := h
  have hL : L' = Ls := Nat.eq_of_mul_eq_mul_left hss (by omega)
  subst hL
  refine ⟨(q : Int), ?_⟩
  have e1 : ((ss * L' + (cd - rr) : Nat) : Int) = ((q * nn : Nat) : Int) := by rw [hq]
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_sub (by omega)] at e1
  rw [Int.mul_comm (nn : Int) (q : Int)]
  omega

section path

variable (H : CopyH mm nn rr ss F vk yt L xt X e₀)
  (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) {t₀ xl yl jb Ab : Nat}
  (D : ChosenD mm nn rr ss F vk yt L t₀ xl yl jb Ab) {A' Ls : Nat → Nat}
  (hP : ∀ i, i < jb / 2 + 1 → PaT mm nn rr ss F vk yt L 0 (jb - 2 * i) (A' i) 0)
  (hB : ∀ i, i < jb / 2 + 1 → RunsC (vk t₀) rr nn ss yt (jb - 2 * i) (ordN ss yl Ls i))
  (hT : ∀ i, i < jb / 2 + 1 →
    TopP rr nn ss (vk t₀) yt (jb - 2 * i) (ordN ss yl Ls (i + 1)))
include H G D hP hB hT

omit hB hT in
/-- The code of the power of `h` between two consecutive runs of the chosen path. -/
theorem path_codes {i : Nat} (hi : i + 1 < jb / 2 + 1) :
    ∃ c1, codeAt (lab₂ t₀) (jb - 2 * (i + 1) + 1) = some c1 ∧ c1 < rr ∧
      DvdN rr (A' i) (A' (i + 1) + c1) := by
  obtain ⟨Ab', c1, hPb, e1, hc1, hd, _⟩ := path_step H D (hP (i + 1) hi) (by omega)
  rw [show jb - 2 * (i + 1) + 2 = jb - 2 * i by omega] at hPb
  have e := path_fun H D hPb (hP i (by omega))
  subst e
  rw [G.vk_eq] at e1
  exact ⟨c1, e1, hc1, hd⟩

omit D hP in
/-- The code of the power of `v` of a run of the chosen path. -/
theorem path_vcode {i : Nat} (hi : i < jb / 2 + 1) :
    ∃ cd, codeAt (lab₂ t₀) (jb - 2 * i) = some cd ∧ rr < cd ∧
      (nn : Int) ∣ ((cd : Int) - rr) + (ss : Int) * (Ls i : Int) := by
  obtain ⟨cd, e, hcd, hR⟩ := runsC_syl H.copns (hB i hi) (hT i hi)
  rw [G.vk_eq] at e
  exact ⟨cd, e, hcd, runLy_dvd H.ss_pos hcd hR⟩

/-- **The prescribed values along the chosen path.** -/
theorem pval_path (hbase : lab₂ t₀ = ((lab₂ t₀).pre (jb + 1)).hz ((xl : Int) - A' 0))
    (hβ : β₂ ((xl : Int), (yl : Int)) = lab₂ t₀) :
    ∀ i, i < jb / 2 + 1 → pval ss (nlab β₂ xl yl) (fun i => (A' i : Int)) Ls i =
      ((lab₂ t₀).pre (jb - 2 * i + 1)).hz (-(A' i : Int))
  | 0, _ => by
    show (β₂ ((xl : Int), (yl : Int))).hz (-(xl : Int)) = _
    rw [hβ]
    conv => lhs; rw [hbase]
    rw [FP.hz_add, show jb - 2 * 0 + 1 = jb + 1 by omega]
    congr 1
    omega
  | i + 1, hi => by
    rw [pval_succ, pval_path hbase hβ i (by omega)]
    obtain ⟨cd, ecd, hcd, hdv⟩ := path_vcode H G hB hT (i := i) (by omega)
    obtain ⟨c1, ec1, hc1, hd1⟩ := path_codes H G D hP (i := i) hi
    have hpv := pre_succ_v ecd hcd
    have hph := pre_succ_h ec1 hc1
    rw [show jb - 2 * (i + 1) + 1 + 1 = jb - 2 * i by omega] at hph
    unfold FP.qz
    rw [FP.hz_add, show -(A' i : Int) + (A' i : Int) = 0 by omega, FP.hz_zero, hpv, FP.vz_add,
      FP.vz_of_dvd _ hdv, hph, FP.hz_add]
    apply FP.hz_congr
    unfold DvdN at hd1
    rw [Int.natCast_add] at hd1
    have := Int.dvd_neg.mpr hd1
    rwa [show -((A' i : Int) - ((A' (i + 1) : Int) + c1)) =
      (c1 : Int) + -(A' i : Int) - -(A' (i + 1) : Int) by omega] at this

/-- **The prescribed value at the top of the stair of the chosen path** is `h^(-X)`. -/
theorem pval_top (hbase : lab₂ t₀ = ((lab₂ t₀).pre (jb + 1)).hz ((xl : Int) - A' 0))
    (hβ : β₂ ((xl : Int), (yl : Int)) = lab₂ t₀) :
    pval ss (nlab β₂ xl yl) (fun i => (A' i : Int)) Ls (jb / 2 + 1) =
      (FP.one : FP rr nn).hz (-(X : Int)) := by
  rw [pval_succ, pval_path H G D hP hB hT hbase hβ (jb / 2) (by omega)]
  obtain ⟨cd, ecd, hcd, hdv⟩ := path_vcode H G hB hT (i := jb / 2) (by omega)
  have hpv := pre_succ_v ecd hcd
  unfold FP.qz
  rw [FP.hz_add, show -(A' (jb / 2) : Int) + (A' (jb / 2) : Int) = 0 by omega, FP.hz_zero, hpv,
    FP.vz_add, FP.vz_of_dvd _ hdv]
  -- the color of the first run
  have hRe := (path_le H D (hP (jb / 2) (by omega))).2.2
  obtain ⟨_, _, _, _, _, hc⟩ := reach_inv H hRe
  rcases hc with ⟨_, _, _, ⟨hj0, hd⟩ | ⟨hj1, c0, e0, hc0, hd⟩⟩ | ⟨hj2, _⟩
  · rw [hj0, FP.pre_zero]
    apply FP.hz_congr
    unfold DvdN at hd
    have := Int.dvd_neg.mpr hd
    rwa [show -((A' (jb / 2) : Int) - X) = -(A' (jb / 2) : Int) - -(X : Int) by omega] at this
  · rw [G.vk_eq] at e0
    rw [hj1, show (1 : Nat) = 0 + 1 from rfl, pre_succ_h e0 hc0, FP.pre_zero, FP.hz_add]
    apply FP.hz_congr
    unfold DvdN at hd
    rw [Int.natCast_add] at hd
    have := Int.dvd_neg.mpr hd
    rwa [show -((A' (jb / 2) : Int) - ((X : Int) + c0)) =
      (c0 : Int) + -(A' (jb / 2) : Int) - -(X : Int) by omega] at this
  · omega

end path

end Tiling.Rect2
