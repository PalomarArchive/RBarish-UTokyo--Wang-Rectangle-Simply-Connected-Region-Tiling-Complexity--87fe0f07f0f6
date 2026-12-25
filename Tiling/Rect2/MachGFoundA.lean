module

public import Tiling.Rect2.MachGPathM
import Lean.Elab.Tactic.Omega

/-!
# A copy of the search is a round in normal position

Under the hypotheses `CopyH` and `FoundH` on a copy of the search, and if the points of the
horizontal exterior edges of the virtual cells are visited by both walks (`VisH`):

* if a lower edge is found, the stair of the chosen path is a proposal that passes all the
  tests (`PropOK`) with the virtual cells and the labels of the virtual points, its cells are the
  removed virtual cells, and the copy does not reject (`copy_found`);
* with the completeness of the search (`FoundOK`), the removed virtual cells of a copy that does
  not reject are a step of the procedure in normal position (`copy_nstep`), and a copy that
  rejects is a rejection of the procedure in normal position (`copy_nreject`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

variable {mm nn rr ss : Nat} {F : FR} {vk : Nat → Nat → Option Nat} {yt L xt X e₀ tE : Nat}
  {lab₁ : Nat → FP mm ss} {lab₂ : Nat → FP rr nn} {β₁ : Cell → FP mm ss} {β₂ : Cell → FP rr nn}

section labels

variable (H : CopyH mm nn rr ss F vk yt L xt X e₀)
  (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) (V : VisH F L)
  {t₀ xl yl jb Ab : Nat} (D : ChosenD mm nn rr ss F vk yt L t₀ xl yl jb Ab) {A' Ls : Nat → Nat}
  (hP : ∀ i, i < jb / 2 + 1 → PaT mm nn rr ss F vk yt L 0 (jb - 2 * i) (A' i) 0)
  (hB : ∀ i, i < jb / 2 + 1 → RunsC (vk t₀) rr nn ss yt (jb - 2 * i) (ordN ss yl Ls i))
  (hT : ∀ i, i < jb / 2 + 1 →
    TopP rr nn ss (vk t₀) yt (jb - 2 * i) (ordN ss yl Ls (i + 1)))
  {ℓ₀ : Nat} (hℓ₀ : ℓ₀ ≤ L) (hlo : LoT mm nn F L 0 e₀ ℓ₀ 0)
  (hℓg : ℓ₀ ≤ (β₁ ((xt : Int), (yt : Int))).len)
  (hs : FP.strip true (β₁ ((xt : Int), (yt : Int))) = (β₁ ((xt : Int), (yt : Int))).pre ℓ₀)
  (hbase : lab₂ t₀ = ((lab₂ t₀).pre (jb + 1)).hz ((xl : Int) - A' 0))
  (hβ : β₂ ((xl : Int), (yl : Int)) = lab₂ t₀)

include H G D hP hB hT hℓg hs in
/-- The first label at a point of a run of the chosen path with a visit that passes the test. -/
theorem path_lab₁ {i : Nat} (hi : i < jb / 2 + 1) {x y t₁ : Nat} (ht₁ : t₁ ≤ L)
    (h6 : F.r6 1 t₁ x y) (hpass : ¬ G1TestFail mm F.r2 F.r6 F.r8 L t₁ x tE xt e₀ ℓ₀) :
    β₁ ((x : Int), (y : Int)) = (lowElt β₁ (xt : Int) (yt : Int)).hz ((x : Int) - A' i) := by
  have e1 := lab₁_of_pass H G hℓg hs ht₁ hpass
  rw [(G.vis₁ _ _ _ h6).2.2.2] at e1
  rw [e1, lowElt, hs]
  apply FP.hz_congr
  have hRe := (path_le H D (hP i hi)).2.2
  have hd := (reach_good H hRe (hB i hi) (hT i hi)).1
  unfold DvdN at hd
  rw [Int.natCast_add] at hd
  rwa [show (x : Int) + e₀ - xt - ((x : Int) - A' i) = (A' i : Int) + e₀ - xt by omega]

include H G V D hP hB hT hℓ₀ hlo hℓg hs hbase hβ in
/-- **The labels at the bottom of a run of the chosen path.** -/
theorem path_bot_lab {i : Nat} (hi : i < jb / 2 + 1) (x : Int) (hx1 : (A' i : Int) ≤ x)
    (hx2 : x < (A' i : Int) + mm * rr) (hnot : ¬ VCset F (x, (ordN ss yl Ls i : Int) - 1)) :
    β₁ (x, (ordN ss yl Ls i : Int)) = (lowElt β₁ (xt : Int) (yt : Int)).hz (x - A' i) ∧
    nlab β₂ x (ordN ss yl Ls i : Int) =
      pval ss (nlab β₂ xl yl) (fun i => (A' i : Int)) Ls i := by
  have ht₀ : t₀ ≤ L := ((pchosen_iff H).mp D.chosen).1
  obtain ⟨xn, hxn⟩ : ∃ xn : Nat, x = (xn : Int) := ⟨x.toNat, by omega⟩
  subst hxn
  have hRe := (path_le H D (hP i hi)).2.2
  have hg := reach_good H hRe (hB i hi) (hT i hi)
  obtain ⟨cd, ecd, hcd, hRL⟩ := runsC_syl H.copns (hB i hi) (hT i hi)
  have hlt := runLy_lt H.ss_pos hRL
  have hW : (mm : Int) * rr = ((mm * rr : Nat) : Int) := (Int.natCast_mul _ _).symm
  have hcell : F.r6 0 xn (ordN ss yl Ls i) 0 :=
    hg.2.2 xn _ (by omega) (by omega) (Nat.le_refl _) hlt
  have hy1 : 1 ≤ ordN ss yl Ls i := (H.vc_bd _ _ hcell).2.2.1
  have hbelow : ¬ F.r6 0 xn (ordN ss yl Ls i - 1) 0 := fun h =>
    hnot ⟨xn, ordN ss yl Ls i - 1, Prod.ext rfl (by dsimp only; omega), h⟩
  obtain ⟨⟨t₁, ht₁, h61⟩, ⟨t₂, ht₂, h62⟩⟩ := V xn _ hy1 (Or.inl ⟨hcell, hbelow⟩)
  obtain ⟨p1, p2⟩ := (pass_of_reach H G hℓ₀ hlo hRe (hB i hi) (hT i hi) (x := xn)
    (by omega) (by omega)).1 hy1 hbelow
  refine ⟨path_lab₁ H G D hP hB hT hℓg hs hi ht₁ h61 (p1 t₁ ht₁ h61), ?_⟩
  obtain ⟨cd', ecd', hcd', _⟩ := path_vcode H G hB hT (i := i) hi
  have e2 := lab₂_of_bot H G ht₂ ht₀ ecd' hcd' (p2 t₂ ht₂ h62)
  rw [(G.vis₂ _ _ _ h62).2.2.2] at e2
  rw [show nlab β₂ (xn : Int) (ordN ss yl Ls i : Int) =
    (β₂ ((xn : Int), (ordN ss yl Ls i : Int))).hz (-(xn : Int)) from rfl]
  rw [e2, FP.hz_add, pval_path H G D hP hB hT hbase hβ i hi]
  congr 1
  omega

include H G V D hP hB hT hℓ₀ hlo hℓg hs hbase hβ in
/-- **The labels at the top of a run of the chosen path.** -/
theorem path_top_lab {i : Nat} (hi : i < jb / 2 + 1) (x : Int) (hx1 : (A' i : Int) ≤ x)
    (hx2 : x < (A' i : Int) + mm * rr) (hnot : ¬ VCset F (x, (ordN ss yl Ls (i + 1) : Int))) :
    β₁ (x, (ordN ss yl Ls (i + 1) : Int)) = (lowElt β₁ (xt : Int) (yt : Int)).hz (x - A' i) ∧
    nlab β₂ x (ordN ss yl Ls (i + 1) : Int) =
      pval ss (nlab β₂ xl yl) (fun i => (A' i : Int)) Ls (i + 1) := by
  have ht₀ : t₀ ≤ L := ((pchosen_iff H).mp D.chosen).1
  obtain ⟨xn, hxn⟩ : ∃ xn : Nat, x = (xn : Int) := ⟨x.toNat, by omega⟩
  subst hxn
  have hRe := (path_le H D (hP i hi)).2.2
  have hg := reach_good H hRe (hB i hi) (hT i hi)
  obtain ⟨cd, ecd, hcd, hRL⟩ := runsC_syl H.copns (hB i hi) (hT i hi)
  have hlt := runLy_lt H.ss_pos hRL
  have hW : (mm : Int) * rr = ((mm * rr : Nat) : Int) := (Int.natCast_mul _ _).symm
  have hcell : F.r6 0 xn (ordN ss yl Ls (i + 1) - 1) 0 :=
    hg.2.2 xn _ (by omega) (by omega) (by omega) (by omega)
  have hy1 : 1 ≤ ordN ss yl Ls (i + 1) := by
    have := (H.vc_bd _ _ hcell).2.2.1; omega
  have habove : ¬ F.r6 0 xn (ordN ss yl Ls (i + 1)) 0 := fun h =>
    hnot ⟨xn, ordN ss yl Ls (i + 1), rfl, h⟩
  obtain ⟨⟨t₁, ht₁, h61⟩, ⟨t₂, ht₂, h62⟩⟩ := V xn _ hy1 (Or.inr ⟨hcell, habove⟩)
  obtain ⟨p1, p2⟩ := (pass_of_reach H G hℓ₀ hlo hRe (hB i hi) (hT i hi) (x := xn)
    (by omega) (by omega)).2 habove
  refine ⟨path_lab₁ H G D hP hB hT hℓg hs hi ht₁ h61 (p1 t₁ ht₁ h61), ?_⟩
  rw [show nlab β₂ (xn : Int) (ordN ss yl Ls (i + 1) : Int) =
    (β₂ ((xn : Int), (ordN ss yl Ls (i + 1) : Int))).hz (-(xn : Int)) from rfl]
  by_cases hk : i + 1 < jb / 2 + 1
  · -- a run below another run
    obtain ⟨cd', ecd', hcd', _⟩ := path_vcode H G hB hT (i := i + 1) hk
    obtain ⟨c1, ec1, hc1, hd1⟩ := path_codes H G D hP (i := i) hk
    rw [show jb - 2 * (i + 1) = jb - 2 * i - 2 by omega] at ecd'
    rw [show jb - 2 * (i + 1) + 1 = jb - 2 * i - 1 by omega] at ec1
    have e2 := lab₂_of_top H G ht₂ ht₀ (by omega) ecd' hcd' ec1 (p2 t₂ ht₂ h62)
    rw [(G.vis₂ _ _ _ h62).2.2.2] at e2
    rw [e2, FP.hz_add, pval_path H G D hP hB hT hbase hβ (i + 1) hk,
      show jb - 2 * (i + 1) + 1 = jb - 2 * i - 1 by omega]
    apply FP.hz_congr
    unfold DvdN at hd1
    rw [Int.natCast_add] at hd1
    rwa [show (xn : Int) + c1 - A' i + -(xn : Int) - -(A' (i + 1) : Int) =
      -((A' i : Int) - ((A' (i + 1) : Int) + c1)) by omega, Int.dvd_neg]
  · -- the first run
    have hi' : i = jb / 2 := by omega
    subst hi'
    have e2 := lab₂_of_top0 H G ht₂ (by omega) (p2 t₂ ht₂ h62)
    rw [(G.vis₂ _ _ _ h62).2.2.2] at e2
    rw [e2, FP.hz_add, pval_top H G D hP hB hT hbase hβ]
    congr 1
    omega

end labels

/-- **A found lower edge.** If a lower edge is found, the copy does not reject, and the stair of
the chosen path is a proposal that passes all the tests, whose cells are the removed virtual
cells. -/
theorem copy_found (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) (V : VisH F L) (hL : 1 ≤ L)
    (hf : ∃ t₀, t₀ ≤ L ∧ FoundT mm nn rr ss F vk yt L t₀) :
    ¬ RemT mm nn rr ss F vk yt L 1 0 0 0 ∧
    ∃ xl k A Ls y₀, PropOK mm nn rr ss (VCset F) β₁ β₂ (xt : Int) (yt : Int) xl k A Ls y₀ ∧
      ∀ c, RemSet mm nn rr ss F vk yt L c ↔ StairCell mm rr ss k A Ls y₀ c := by
  obtain ⟨t, ht, hft⟩ := hf
  obtain ⟨t₀, hch⟩ := exists_pchosen H ht hft
  obtain ⟨xl, yl, jb, Ab, D⟩ := exists_chosenD H hch
  obtain ⟨A', Ls, hP, hB, hT, hLs, hord⟩ := stair_extract H D
  have ht₀ : t₀ ≤ L := ((pchosen_iff H).mp hch).1
  have hfound : Bnd L (DoT mm nn rr ss F vk yt L) 1 L 0 0 :=
    (doT1_iff hL).mpr ⟨t₀, ht₀, ((pchosen_iff H).mp hch).2.1⟩
  have hnr : ¬ RemT mm nn rr ss F vk yt L 1 0 0 0 := by
    rintro (⟨h, _⟩ | ⟨_, _, _, _, hn, _⟩)
    · omega
    · exact hn hfound
  refine ⟨hnr, ?_⟩
  obtain ⟨ℓ₀, hℓ₀, hlo, hℓg, hle, hs⟩ := low_facts H G
  have hW : 0 < mm * rr := Nat.mul_pos H.mm_pos H.rr_pos
  have hWi : (mm : Int) * rr = ((mm * rr : Nat) : Int) := (Int.natCast_mul _ _).symm
  -- the removed cells are the cells of the stair
  have hrem : ∀ x y : Nat, RemT mm nn rr ss F vk yt L 0 x y 0 ↔
      ∃ i, i < jb / 2 + 1 ∧ A' i ≤ x ∧ x < A' i + mm * rr ∧ ordN ss yl Ls i ≤ y ∧
        y < ordN ss yl Ls (i + 1) := by
    intro x y
    rw [← remStair_iff H D hP hB hT x y]
    unfold RemT RemR RemRect
    constructor
    · rintro (⟨_, _, h | ⟨h, _⟩⟩ | ⟨h, _⟩)
      · exact h
      · exact absurd hfound h
      · omega
    · intro h; exact Or.inl ⟨rfl, rfl, Or.inl h⟩
  have hX : ∀ c, RemSet mm nn rr ss F vk yt L c ↔
      StairCell mm rr ss (jb / 2 + 1) (fun i => (A' i : Int)) Ls (yl : Int) c := by
    intro c
    unfold RemSet StairCell RunCell
    simp only [ord_natCast]
    constructor
    · rintro ⟨x, y, rfl, hr⟩
      obtain ⟨i, hi, h1, h2, h3, h4⟩ := (hrem x y).mp hr
      exact ⟨i, hi, by omega, by rw [hWi]; omega, by omega, by omega⟩
    · rintro ⟨i, hi, h1, h2, h3, h4⟩
      rw [hWi] at h2
      refine ⟨c.1.toNat, c.2.toNat, Prod.ext (by dsimp only; omega) (by dsimp only; omega),
        (hrem _ _).mpr ⟨i, hi, by omega, by omega, by omega, by omega⟩⟩
  -- the left end of the lowest run
  have hA0 : A' 0 ≤ xl ∧ xl < A' 0 + mm * rr := by
    obtain ⟨_, _, _, _, t₁, hc1, _, hb | ⟨Ab1, _, hP1, _⟩⟩ := path_inv H (hP 0 (by omega))
    · obtain rfl := pchosen_unique H hc1 D.chosen
      obtain ⟨x1, y1, p1, _, l1, l2⟩ := hb
      obtain ⟨rfl, rfl⟩ := H.p2_fun _ _ _ _ _ p1 D.pt
      exact ⟨l1, l2⟩
    · have := (path_le H D hP1).1; omega
  -- the label at the lower edge
  have hβ : β₂ ((xl : Int), (yl : Int)) = lab₂ t₀ := (G.vis₂ _ _ _ D.pt).2.2.2.symm
  have hbase : lab₂ t₀ = ((lab₂ t₀).pre (jb + 1)).hz ((xl : Int) - A' 0) := by
    have hRe := (path_le H D (hP 0 (by omega))).2.2
    have hB0 := hB 0 (by omega)
    have hT0 := hT 0 (by omega)
    rw [show jb - 2 * 0 = jb by omega] at hRe hB0 hT0
    obtain ⟨p1, p2⟩ := (pass_of_reach H G hℓ₀ hlo hRe hB0 hT0 (x := xl) hA0.1 hA0.2).1
      D.yl_pos D.below
    obtain ⟨cd, ecd, hcd, _⟩ := path_vcode H G hB hT (i := 0) (by omega)
    rw [show jb - 2 * 0 = jb by omega] at ecd
    exact lab₂_of_bot H G ht₀ ht₀ ecd hcd (p2 t₀ ht₀ D.pt)
  refine ⟨(xl : Int), jb / 2 + 1, fun i => (A' i : Int), Ls, (yl : Int), ⟨by omega, hLs,
    fun i hi => ?_, fun i hi => ?_, fun i hi x y h1 h2 h3 h4 => ?_, ⟨by omega, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, fun i hi x h1 h2 h3 => ?_, fun i hi x h1 h2 h3 => ?_⟩, hX⟩
  · -- consecutive left ends
    obtain ⟨Ab', _, hPb, _, _, _, hne, hl1, hl2⟩ := path_step H D (hP (i + 1) hi) (by omega)
    rw [show jb - 2 * (i + 1) + 2 = jb - 2 * i by omega] at hPb
    obtain rfl := path_fun H D hPb (hP i (by omega))
    refine ⟨fun h => hne (by omega), ?_, ?_⟩
    · rw [hWi]; omega
    · rw [hWi]; omega
  · -- low left ends
    have hRe := (path_le H D (hP i hi)).2.2
    have hd := (reach_good H hRe (hB i hi) (hT i hi)).1
    unfold DvdN at hd
    rw [Int.natCast_add] at hd
    rw [hle]
    rwa [show (A' i : Int) - xt + e₀ = (A' i : Int) + e₀ - xt by omega]
  · -- the runs lie in the virtual cells
    have hRe := (path_le H D (hP i hi)).2.2
    have hg := (reach_good H hRe (hB i hi) (hT i hi)).2.2
    rw [ord_natCast] at h3 h4
    rw [hWi] at h2
    exact ⟨x.toNat, y.toNat, Prod.ext (by dsimp only; omega) (by dsimp only; omega),
      hg _ _ (by omega) (by omega) (by omega) (by omega)⟩
  · rw [hWi]; omega
  · -- no virtual cell below the lower edge
    rintro ⟨x, y, e, hv⟩
    obtain ⟨e1, e2⟩ := natCell_eq e
    dsimp only at e1 e2
    have ex : x = xl := by omega
    have ey : y = yl - 1 := by
      have := D.yl_pos
      omega
    subst ex ey
    exact D.below hv
  · -- the chosen edge on the top of the first run
    have := path_top H D (hP (jb / 2) (by omega)) (by omega)
    rw [show jb / 2 + 1 - 1 = jb / 2 by omega]
    omega
  · have := path_top H D (hP (jb / 2) (by omega)) (by omega)
    rw [show jb / 2 + 1 - 1 = jb / 2 by omega, hWi]
    omega
  · rw [ord_natCast, hord]
  · -- the labels at the tops
    rw [ord_natCast] at h3 ⊢
    exact path_top_lab H G V D hP hB hT hℓ₀ hlo hℓg hs hbase hβ hi x h1 h2 h3
  · -- the labels at the bottoms
    rw [ord_natCast] at h3 ⊢
    exact path_bot_lab H G V D hP hB hT hℓ₀ hlo hℓg hs hbase hβ hi x h1 h2 h3

/-- **A copy that does not reject is a step in normal position**, given the completeness of the
search. -/
theorem copy_nstep (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) (V : VisH F L)
    (hFO : FoundOK mm nn rr ss) (hL : 1 ≤ L) (hnr : ¬ RemT mm nn rr ss F vk yt L 1 0 0 0) :
    NStep mm nn rr ss (VCset F) β₁ β₂ (xt : Int) (yt : Int) (RemSet mm nn rr ss F vk yt L) := by
  by_cases hf : ∃ t₀, t₀ ≤ L ∧ FoundT mm nn rr ss F vk yt L t₀
  · obtain ⟨_, xl, k, A, Ls, y₀, hP, hX⟩ := copy_found H G V hL hf
    exact Or.inl ⟨xl, k, A, Ls, y₀, hP, hX⟩
  · obtain ⟨_, hrej, hX⟩ := copy_notFound H G hL hf
    refine Or.inr ⟨fun xl k A Ls y₀ hP => hf (hFO F vk yt L xt X e₀ tE lab₁ lab₂ β₁ β₂ H G
      xl k A Ls y₀ hP), ?_, hX hnr⟩
    exact Classical.byContradiction fun h => hnr (hrej.mpr h)

/-- **A copy that rejects is a rejection in normal position**, given the completeness of the
search. -/
theorem copy_nreject (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) (V : VisH F L)
    (hFO : FoundOK mm nn rr ss) (hL : 1 ≤ L) (hr : RemT mm nn rr ss F vk yt L 1 0 0 0) :
    NReject mm nn rr ss (VCset F) β₁ β₂ (xt : Int) (yt : Int) := by
  by_cases hf : ∃ t₀, t₀ ≤ L ∧ FoundT mm nn rr ss F vk yt L t₀
  · exact absurd hr (copy_found H G V hL hf).1
  · obtain ⟨_, hrej, _⟩ := copy_notFound H G hL hf
    exact ⟨fun xl k A Ls y₀ hP => hf (hFO F vk yt L xt X e₀ tE lab₁ lab₂ β₁ β₂ H G
      xl k A Ls y₀ hP), hrej.mp hr⟩

end Tiling.Rect2
