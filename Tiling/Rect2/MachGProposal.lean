module

public import Tiling.Rect2.MachGWindowTests
import Lean.Elab.Tactic.Omega

/-!
# A proposal that passes its tests, read in the codes of the label at its lower edge

Let a proposal with `k` runs (left ends `A i`, numbers of layers `Ls i`, from the lower edge at
`(xl, y₀)` up to the chosen edge at `(xt, yt)`) pass its tests in the frame of a copy of the
search, for the virtual cells `VCset F` and the labels `β₁`, `β₂` of the virtual points, where
`β₂ (xt, yt) = h^(xt - X)`. Then:

* the runs lie in `[1, L)²` (`pass_run_bd`);
* the prescribed normalized label at the top of the stair is `h^(-X)` (`pass_pval_top`), hence the
  prescribed value below the run `i` is `Ch (k - i) h^(-A i)` (`pass_pval`), and the second labels
  at the bottoms and tops of the runs, where a neighbor cell is missing, are `Ch d` followed by a
  power of `h` (`pass_lab_bot`, `pass_lab_top`, `pass_lab_top_last`); in particular the second
  label at the lower edge is `Ch k h^(xl - A 0)` (`pass_lab_low`);
* every run adds two syllables (`pass_chRuns`): `0 < Ls i < nn` with `gcd(nn, ss) = 1`, and
  consecutive left ends are congruent modulo `mm` (both are low), different, and closer than
  `mm rr`, with `gcd(mm, rr) = 1`;
* hence the code list of the label at the lower edge shows the runs from the top down at the
  positions `passPos i` (`pass_runs`, `pass_topP`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Arithmetic -/

/-- The remainder is below a positive period. -/
theorem rexp_lt_of_period_pos {p : Nat} (hp : 0 < p) (x : Int) : rexp p x < p := by
  have h1 := rexp_cast hp x
  have h2 := Int.emod_lt_of_pos x (b := (p : Int)) (by omega)
  omega

/-- The remainder of a number that is not a multiple of the period is positive. -/
theorem rexp_pos_of_ndvd {p : Nat} (hp : 0 < p) {x : Int} (h : ¬ (p : Int) ∣ x) :
    0 < rexp p x := by
  have := rexp_eq_zero_iff hp x
  omega

/-- The remainder of `x` differs from `x` by a multiple. -/
theorem dvd_rexp_sub_arg {p : Nat} (hp : 0 < p) (x : Int) : (p : Int) ∣ (rexp p x : Int) - x := by
  rw [rexp_cast hp x, Int.emod_def]
  exact ⟨-(x / (p : Int)), by rw [Int.mul_neg]; omega⟩

/-! ## Virtual cells -/

variable {mm nn rr ss : Nat} {F : FR} {vk : Nat → Nat → Option Nat} {yt L xt X e₀ tE : Nat}
  {lab₁ : Nat → FP mm ss} {lab₂ : Nat → FP rr nn} {β₁ : Cell → FP mm ss} {β₂ : Cell → FP rr nn}

/-- The virtual cells with natural coordinates are the cells of the window of the frame. -/
theorem vcset_natCast_iff {x y : Nat} : VCset F ((x : Int), (y : Int)) ↔ F.r6 0 x y 0 := by
  constructor
  · rintro ⟨a, b, h, h6⟩
    obtain ⟨rfl, rfl⟩ := natCell_inj h
    exact h6
  · intro h
    exact ⟨x, y, rfl, h⟩

/-- The virtual cells lie in `[1, L)²`. -/
theorem vcset_cell_bounds (H : CopyH mm nn rr ss F vk yt L xt X e₀) {c : Cell} (h : VCset F c) :
    1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L := by
  obtain ⟨a, b, rfl, h6⟩ := h
  have := H.vc_bd a b h6
  dsimp only
  omega

/-! ## The labels of a proposal -/

/-- A label is its normalized label followed by `h^x`. -/
theorem lab_eq_nlab_hz (β₂ : Cell → FP rr nn) (x y : Int) : β₂ (x, y) = (nlab β₂ x y).hz x := by
  unfold nlab
  rw [FP.hz_add, show -x + x = 0 by omega, FP.hz_zero]

/-- The normalized second label at the left end of the chosen edge is `h^(-X)`. -/
theorem nlab_at_chosen (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) :
    nlab β₂ (xt : Int) (yt : Int) = (FP.one : FP rr nn).hz (-(X : Int)) := by
  unfold nlab
  rw [G.norm, FP.hz_add]
  congr 1
  omega

section proposal

variable {xl : Nat} {k : Nat} {A : Nat → Int} {Ls : Nat → Nat} {y₀ : Nat}

/-- **The bounds of the runs** of a proposal in the frame. -/
theorem pass_run_bd (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (P : PropOK mm nn rr ss (VCset F) β₁ β₂ (xt : Int) (yt : Int) (xl : Int) k A Ls (y₀ : Int))
    {i : Nat} (hi : i < k) :
    1 ≤ A i ∧ A i + (mm : Int) * (rr : Int) ≤ L ∧ 1 ≤ ordN ss y₀ Ls i ∧
      ordN ss y₀ Ls i < ordN ss y₀ Ls (i + 1) ∧ ordN ss y₀ Ls (i + 1) ≤ L := by
  have hW : (1 : Int) ≤ (mm : Int) * (rr : Int) := by
    have := Int.mul_le_mul (show (1 : Int) ≤ mm by have := H.mm_pos; omega)
      (show (1 : Int) ≤ rr by have := H.rr_pos; omega) (by omega) (by omega)
    omega
  have hL := (P.len i hi).1
  have hss := H.ss_pos
  have hlt : ordN ss y₀ Ls i < ordN ss y₀ Ls (i + 1) := by
    show ordN ss y₀ Ls i < ordN ss y₀ Ls i + ss * Ls i
    have := Nat.mul_pos (show 0 < ss by omega) hL
    omega
  have c1 := vcset_cell_bounds H (P.cells i hi (A i) (ord ss (y₀ : Int) Ls i) (Int.le_refl _)
    (by omega) (Int.le_refl _) (by rw [ord_natCast, ord_natCast]; omega))
  have c2 := vcset_cell_bounds H (P.cells i hi (A i + (mm : Int) * (rr : Int) - 1)
    (ord ss (y₀ : Int) Ls (i + 1) - 1) (by omega) (by omega)
    (by rw [ord_natCast, ord_natCast]; omega) (by omega))
  rw [ord_natCast] at c1 c2
  dsimp only at c1 c2
  omega

/-- **The prescribed normalized label at the top of the stair** is `h^(-X)`. -/
theorem pass_pval_top (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂)
    (P : PropOK mm nn rr ss (VCset F) β₁ β₂ (xt : Int) (yt : Int) (xl : Int) k A Ls (y₀ : Int)) :
    pval ss (nlab β₂ (xl : Int) (y₀ : Int)) A Ls k = (FP.one : FP rr nn).hz (-(X : Int)) := by
  have hk := P.pos
  have hout : ¬ VCset F ((xt : Int), ord ss (y₀ : Int) Ls (k - 1 + 1)) := by
    rw [show k - 1 + 1 = k by omega, P.hi.2.2]
    exact fun hv => G.edge_out (vcset_natCast_iff.mp hv)
  have h := (P.top (k - 1) (by omega) (xt : Int) P.hi.1 P.hi.2.1 hout).2
  rw [show k - 1 + 1 = k by omega, P.hi.2.2, nlab_at_chosen G] at h
  exact h.symm

/-- **The prescribed value below the run `i`.** -/
theorem pass_pval (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂)
    (P : PropOK mm nn rr ss (VCset F) β₁ β₂ (xt : Int) (yt : Int) (xl : Int) k A Ls (y₀ : Int))
    {i : Nat} (hi : i < k) :
    pval ss (nlab β₂ (xl : Int) (y₀ : Int)) A Ls i =
      (ch ss A Ls (X : Int) k (k - i) : FP rr nn).hz (-(A i)) := by
  have h := pval_chain ss _ A Ls (X : Int) k (pass_pval_top G P) (k - i) (by omega)
  rw [show k - (k - i) = i by omega] at h
  rw [h, chainE_eq ss A Ls (X : Int) k (k - i) (by omega), show k - (k - i) = i by omega]

/-- **The labels at the bottom of a run** where the cell below is missing. -/
theorem pass_lab_bot (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂)
    (P : PropOK mm nn rr ss (VCset F) β₁ β₂ (xt : Int) (yt : Int) (xl : Int) k A Ls (y₀ : Int))
    {i : Nat} (hi : i < k) {x : Int} (h1 : A i ≤ x) (h2 : x < A i + (mm : Int) * (rr : Int))
    (hout : ¬ VCset F (x, ord ss (y₀ : Int) Ls i - 1)) :
    β₁ (x, ord ss (y₀ : Int) Ls i) = (lowElt β₁ (xt : Int) (yt : Int)).hz (x - A i) ∧
      β₂ (x, ord ss (y₀ : Int) Ls i) =
        (ch ss A Ls (X : Int) k (k - i) : FP rr nn).hz (x - A i) := by
  obtain ⟨hb1, hb2⟩ := P.bot i hi x h1 h2 hout
  refine ⟨hb1, ?_⟩
  rw [lab_eq_nlab_hz β₂, hb2, pass_pval G P hi, FP.hz_add]
  congr 1
  omega

/-- **The labels at the top of a run below another run** where the cell above is missing. -/
theorem pass_lab_top (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂)
    (P : PropOK mm nn rr ss (VCset F) β₁ β₂ (xt : Int) (yt : Int) (xl : Int) k A Ls (y₀ : Int))
    {i : Nat} (hi : i + 1 < k) {x : Int} (h1 : A i ≤ x) (h2 : x < A i + (mm : Int) * (rr : Int))
    (hout : ¬ VCset F (x, ord ss (y₀ : Int) Ls (i + 1))) :
    β₁ (x, ord ss (y₀ : Int) Ls (i + 1)) = (lowElt β₁ (xt : Int) (yt : Int)).hz (x - A i) ∧
      β₂ (x, ord ss (y₀ : Int) Ls (i + 1)) =
        (ch ss A Ls (X : Int) k (k - (i + 1)) : FP rr nn).hz (x - A (i + 1)) := by
  obtain ⟨ht1, ht2⟩ := P.top i (by omega) x h1 h2 hout
  refine ⟨ht1, ?_⟩
  rw [lab_eq_nlab_hz β₂, ht2, pass_pval G P hi, FP.hz_add]
  congr 1
  omega

/-- **The labels at the top of the last run** where the cell above is missing. -/
theorem pass_lab_top_last (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂)
    (P : PropOK mm nn rr ss (VCset F) β₁ β₂ (xt : Int) (yt : Int) (xl : Int) k A Ls (y₀ : Int))
    {i : Nat} (hi : i + 1 = k) {x : Int} (h1 : A i ≤ x)
    (h2 : x < A i + (mm : Int) * (rr : Int)) (hout : ¬ VCset F (x, ord ss (y₀ : Int) Ls (i + 1))) :
    β₁ (x, ord ss (y₀ : Int) Ls (i + 1)) = (lowElt β₁ (xt : Int) (yt : Int)).hz (x - A i) ∧
      β₂ (x, ord ss (y₀ : Int) Ls (i + 1)) = (FP.one : FP rr nn).hz (x - X) := by
  obtain ⟨ht1, ht2⟩ := P.top i (by omega) x h1 h2 hout
  refine ⟨ht1, ?_⟩
  rw [lab_eq_nlab_hz β₂, ht2, hi, pass_pval_top G P, FP.hz_add]
  congr 1
  omega

/-- **The label at the lower edge.** -/
theorem pass_lab_low (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂)
    (P : PropOK mm nn rr ss (VCset F) β₁ β₂ (xt : Int) (yt : Int) (xl : Int) k A Ls (y₀ : Int)) :
    β₂ ((xl : Int), (y₀ : Int)) = (ch ss A Ls (X : Int) k k : FP rr nn).hz ((xl : Int) - A 0) := by
  have h := (pass_lab_bot G P (i := 0) P.pos P.lo.1 P.lo.2.1 P.lo.2.2).2
  rw [Nat.sub_zero] at h
  exact h

/-- **Every run adds two syllables** to the prescribed labels. -/
theorem pass_chRuns (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (P : PropOK mm nn rr ss (VCset F) β₁ β₂ (xt : Int) (yt : Int) (xl : Int) k A Ls (y₀ : Int)) :
    ChRuns rr nn ss A Ls k := by
  refine ⟨by have := H.rr_pos; omega, by have := H.nn_pos; omega, fun j hj hd => ?_,
    fun j hj hd => ?_⟩
  · have h' := dvd_of_coprime_mul (Nat.Coprime.symm H.copns) hd
    obtain ⟨hl1, hl2⟩ := P.len j hj
    have := Int.le_of_dvd (by omega) h'
    omega
  · have h1 := P.low j (by omega)
    have h2 := P.low (j + 1) hj
    have hm : (mm : Int) ∣ A j - A (j + 1) := by
      have := Int.dvd_sub h1 h2
      rwa [show A j - (xt : Int) + (FP.lastExp true (β₁ ((xt : Int), (yt : Int))) : Int) -
        (A (j + 1) - (xt : Int) + (FP.lastExp true (β₁ ((xt : Int), (yt : Int))) : Int)) =
          A j - A (j + 1) by omega] at this
    obtain ⟨u, hu⟩ := hm
    obtain ⟨v, hv⟩ := dvd_of_coprime_mul H.cop (x := u) (by rw [← hu]; exact hd)
    obtain ⟨hne, hl1, hl2⟩ := P.step j hj
    have e : A j - A (j + 1) = ((mm * rr : Nat) : Int) * v := by
      rw [hu, hv, Int.natCast_mul, Int.mul_assoc]
    rw [Int.natCast_mul] at e
    exact not_dvd_of_abs_lt (p := mm * rr) (d := A j - A (j + 1)) (by omega)
      (by rw [Int.natCast_mul]; omega) (by rw [Int.natCast_mul]; omega)
      ⟨v, by rw [Int.natCast_mul]; exact e⟩


/-! ## The runs in the codes of the label at the lower edge -/

/-- The position of the code of the run `i` in the code list of the label at the lower edge. -/
def passPos (rr : Nat) (A : Nat → Int) (X : Int) (k i : Nat) : Nat :=
  chFirst rr A X k + 2 * (k - 1 - i)

/-- The label at the lower edge as a prescribed label. -/
theorem pass_lab₂ (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂)
    (P : PropOK mm nn rr ss (VCset F) β₁ β₂ (xt : Int) (yt : Int) (xl : Int) k A Ls (y₀ : Int))
    {t₀ : Nat} (hlab : lab₂ t₀ = β₂ ((xl : Int), (y₀ : Int))) :
    lab₂ t₀ = (ch ss A Ls (X : Int) k k : FP rr nn).hz ((xl : Int) - A 0) := by
  rw [hlab, pass_lab_low G P]

/-- **The code of the run `i`** in the label at the lower edge. -/
theorem pass_code_run (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂)
    (P : PropOK mm nn rr ss (VCset F) β₁ β₂ (xt : Int) (yt : Int) (xl : Int) k A Ls (y₀ : Int))
    {t₀ : Nat} (hlab : lab₂ t₀ = β₂ ((xl : Int), (y₀ : Int))) {i : Nat} (hi : i < k) :
    vk t₀ (passPos rr A (X : Int) k i) = some (rr + rexp nn (-((ss : Int) * (Ls i : Int)))) := by
  rw [G.vk_eq, pass_lab₂ G P hlab]
  exact codeAt_chz_run_syl (pass_chRuns H P) _ hi

/-- **The code of the power of `h` between the runs `i + 1` and `i`.** -/
theorem pass_code_gap (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂)
    (P : PropOK mm nn rr ss (VCset F) β₁ β₂ (xt : Int) (yt : Int) (xl : Int) k A Ls (y₀ : Int))
    {t₀ : Nat} (hlab : lab₂ t₀ = β₂ ((xl : Int), (y₀ : Int))) {i : Nat} (hi : i + 1 < k) :
    vk t₀ (passPos rr A (X : Int) k i - 1) = some (rexp rr (A i - A (i + 1))) := by
  rw [G.vk_eq, pass_lab₂ G P hlab]
  exact codeAt_chz_gap_syl (pass_chRuns H P) _ hi

/-- **The first code**, if the first syllable is a power of `h`. -/
theorem pass_code_first (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂)
    (P : PropOK mm nn rr ss (VCset F) β₁ β₂ (xt : Int) (yt : Int) (xl : Int) k A Ls (y₀ : Int))
    {t₀ : Nat} (hlab : lab₂ t₀ = β₂ ((xl : Int), (y₀ : Int))) (hj : chFirst rr A (X : Int) k = 1) :
    vk t₀ 0 = some (rexp rr (A (k - 1) - X)) := by
  rw [G.vk_eq, pass_lab₂ G P hlab]
  exact codeAt_chz_first_syl (pass_chRuns H P) _ P.pos hj

/-- **The prefixes of the label at the lower edge.** -/
theorem pass_pre (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂)
    (P : PropOK mm nn rr ss (VCset F) β₁ β₂ (xt : Int) (yt : Int) (xl : Int) k A Ls (y₀ : Int))
    {t₀ : Nat} (hlab : lab₂ t₀ = β₂ ((xl : Int), (y₀ : Int))) {i : Nat} (hi : i < k) :
    (lab₂ t₀).pre (passPos rr A (X : Int) k i + 1) = ch ss A Ls (X : Int) k (k - i) ∧
      passPos rr A (X : Int) k i + 1 ≤ (lab₂ t₀).len ∧
      ¬ ((lab₂ t₀).pre (passPos rr A (X : Int) k i + 1)).ends true := by
  have hc := pass_chRuns H P
  rw [pass_lab₂ G P hlab]
  have he := pre_chz_eq hc ((xl : Int) - A 0) hi (X := (X : Int))
  have hl := len_chz_ge hc ((xl : Int) - A 0) P.pos (X := (X : Int))
  refine ⟨he, ?_, ?_⟩
  · unfold passPos; omega
  · unfold passPos
    rw [he, show k - i = (k - 1 - i) + 1 by omega]
    exact ch_not_endsH hc (by omega)

/-- **The runs read from the codes of the label at the lower edge**, from the top down. -/
theorem pass_runs (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂)
    (P : PropOK mm nn rr ss (VCset F) β₁ β₂ (xt : Int) (yt : Int) (xl : Int) k A Ls (y₀ : Int))
    {t₀ : Nat} (hlab : lab₂ t₀ = β₂ ((xl : Int), (y₀ : Int))) :
    ∀ d, d < k → RunsC (vk t₀) rr nn ss yt (passPos rr A (X : Int) k (k - 1 - d))
      (ordN ss y₀ Ls (k - 1 - d)) := by
  have hc := pass_chRuns H P
  have hnn := H.nn_pos
  have hrr := H.rr_pos
  have hyt : ordN ss y₀ Ls k = yt := by
    have := P.hi.2.2
    rw [ord_natCast] at this
    omega
  have hcd : ∀ i, i < k → rr < rr + rexp nn (-((ss : Int) * (Ls i : Int))) := fun i hi => by
    have := rexp_pos_of_ndvd (p := nn) (by omega) (x := -((ss : Int) * (Ls i : Int)))
      (fun h => hc.hL i hi (by have := Int.dvd_neg.mpr h; rwa [Int.neg_neg] at this))
    omega
  have hrun : ∀ i, i < k → RunLy rr nn ss (rr + rexp nn (-((ss : Int) * (Ls i : Int))))
      (ordN ss y₀ Ls i) (ordN ss y₀ Ls (i + 1)) := fun i hi =>
    runLy_of_layers (by omega) (P.len i hi).1 (P.len i hi).2 _
  intro d
  induction d with
  | zero =>
    intro hk
    have hR := hrun (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega, hyt] at hR
    have hcode := pass_code_run H G P hlab (i := k - 1) (by omega)
    unfold passPos at hcode ⊢
    rw [Nat.sub_zero, show k - 1 - (k - 1) = 0 by omega, Nat.mul_zero, Nat.add_zero] at *
    have hj := chFirst_le rr A (X : Int) k
    by_cases h0 : chFirst rr A (X : Int) k = 0
    · rw [h0] at hcode ⊢
      exact RunsC.base0 _ _ hcode (hcd _ (by omega)) hR
    · have h1 : chFirst rr A (X : Int) k = 1 := by omega
      rw [h1] at hcode ⊢
      exact RunsC.base1 _ _ _ (pass_code_first H G P hlab h1) (rexp_lt_of_period_pos (by omega) _)
        hcode (hcd _ (by omega)) hR
  | succ d ih =>
    intro hk
    have hprev := ih (by omega)
    have hR := hrun (k - 1 - (d + 1)) (by omega)
    rw [show k - 1 - (d + 1) + 1 = k - 1 - d by omega] at hR
    have hcode := pass_code_run H G P hlab (i := k - 1 - (d + 1)) (by omega)
    have hgap := pass_code_gap H G P hlab (i := k - 1 - (d + 1)) (by omega)
    unfold passPos at hcode hgap hprev ⊢
    rw [show k - 1 - (k - 1 - (d + 1)) = d + 1 by omega] at hcode hgap ⊢
    rw [show k - 1 - (k - 1 - d) = d by omega] at hprev
    rw [show chFirst rr A (X : Int) k + 2 * (d + 1) - 1 =
      chFirst rr A (X : Int) k + 2 * d + 1 by omega]
      at hgap
    rw [show chFirst rr A (X : Int) k + 2 * (d + 1) = chFirst rr A (X : Int) k + 2 * d + 2 by omega]
      at hcode ⊢
    exact RunsC.step _ _ _ _ _ hprev hgap (rexp_lt_of_period_pos (by omega) _) hcode
      (hcd _ (by omega)) hR

/-- **The top of the run `i`** in the code list of the label at the lower edge. -/
theorem pass_topP (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂)
    (P : PropOK mm nn rr ss (VCset F) β₁ β₂ (xt : Int) (yt : Int) (xl : Int) k A Ls (y₀ : Int))
    {t₀ : Nat} (hlab : lab₂ t₀ = β₂ ((xl : Int), (y₀ : Int))) {i : Nat} (hi : i < k) :
    TopP rr nn ss (vk t₀) yt (passPos rr A (X : Int) k i) (ordN ss y₀ Ls (i + 1)) := by
  by_cases hlast : i + 1 = k
  · left
    refine ⟨?_, ?_⟩
    · unfold passPos
      have := chFirst_le rr A (X : Int) k
      rw [show k - 1 - i = 0 by omega]
      omega
    · rw [hlast]
      have := P.hi.2.2
      rw [ord_natCast] at this
      omega
  · right
    have h := pass_runs H G P hlab (k - 1 - (i + 1)) (by omega)
    rw [show k - 1 - (k - 1 - (i + 1)) = i + 1 by omega] at h
    refine ⟨?_, ?_⟩
    · unfold passPos; omega
    · unfold passPos at h ⊢
      rw [show chFirst rr A (X : Int) k + 2 * (k - 1 - i) - 2 =
        chFirst rr A (X : Int) k + 2 * (k - 1 - (i + 1)) by omega]
      exact h

end proposal

end Tiling.Rect2
