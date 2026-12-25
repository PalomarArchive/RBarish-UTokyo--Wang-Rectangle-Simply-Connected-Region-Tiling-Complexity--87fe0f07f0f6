module

public import Tiling.Rect2.MachGFound
public import Tiling.Rect2.MachGStairCodes
import Lean.Elab.Tactic.Omega

/-!
# The local tests of a copy of the search pass at the labels of a proposal

Under the hypotheses `CopyH` and `FoundH` (the windows of the frame show the codes and lengths
of the virtual labels `lab₁ t`, `lab₂ t` of the two walks, and every visit of a virtual point
carries the label `β₁`, `β₂` of the point), the tests that the windows of the search apply to
the labels at a point are the comparisons of the label with a prefix followed by a power of the
horizontal generator:

* the window of the low element shows the last exponent `e₀` of `H` in the first label `g` at the
  chosen edge, and the low element `lowElt` is the prefix of `g` without this syllable
  (`loT_lowElt`);
* at a point whose first label is the low element followed by `H^(x - A)`, for a low left end
  `A`, the test of the first labels does not fail (`g1T_not_of_lab`);
* at a point whose second label is a prefix of the label at the time `t₀` followed by a power of
  `h`, the window of prefixes shows no mismatch below the prefix, and the length and the last
  code of the label fit the power (`r7_len_of_pre_hz`); hence the tests of the second labels at
  the bottom of a run (`g2BotFail_not_of_lab`), at the top of the first run
  (`g2TopFail_not_first`) and at the top of a later run (`g2TopFail_not_later`) do not fail.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Codes and prefixes -/

/-- An element has a code at every position below its length. -/
theorem exists_codeAt_of_lt_len {p q : Nat} {g : FP p q} {j : Nat} (h : j < g.len) :
    ∃ c, codeAt g j = some c := by
  have : j < g.word.reverse.length := by rw [List.length_reverse]; exact h
  unfold codeAt
  rw [List.getElem?_eq_getElem this]
  exact ⟨_, rfl⟩

/-- Two code lists that agree with codes at all positions up to `j` show no mismatch. -/
theorem not_misC_of_codes {u u' : Nat → Option Nat} {j : Nat}
    (h : ∀ i, i ≤ j → ∃ c, u i = some c ∧ u' i = some c) : ¬ MisC u u' j := by
  rintro ⟨i, hi, hn⟩
  exact hn (h i hi)

/-- The sum of two multiples is a multiple. -/
theorem int_dvd_of_eq_add {q a b c : Int} (ha : q ∣ a) (hb : q ∣ b) (h : c = a + b) : q ∣ c :=
  h ▸ Int.dvd_add ha hb

variable {mm nn rr ss : Nat} {F : FR} {vk : Nat → Nat → Option Nat} {yt L xt X e₀ tE : Nat}
  {lab₁ : Nat → FP mm ss} {lab₂ : Nat → FP rr nn} {β₁ : Cell → FP mm ss} {β₂ : Cell → FP rr nn}

/-! ## Reading the windows of the lengths -/

/-- The window of the lengths of the first labels shows a length other than `v`. -/
theorem lenNe_lab₁_iff (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) {t v : Nat}
    (ht : t ≤ L) : LenNe F.r2 L t v ↔ (lab₁ t).len ≠ v := by
  unfold LenNe
  constructor
  · rintro ⟨e', _, h, hne⟩ heq
    obtain ⟨_, _, h'⟩ := (G.len₁ t e').mp h
    exact hne (h'.symm.trans heq)
  · intro hne
    have := G.len₁_le t ht
    exact ⟨(lab₁ t).len, by omega, (G.len₁ _ _).mpr ⟨ht, this, rfl⟩, hne⟩

/-- The window of the lengths of the second labels shows a length other than `v`. -/
theorem lenNe_lab₂_iff (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) {t v : Nat}
    (ht : t ≤ L) : LenNe F.r5 L t v ↔ (lab₂ t).len ≠ v := by
  unfold LenNe
  constructor
  · rintro ⟨e', _, h, hne⟩ heq
    obtain ⟨_, _, h'⟩ := (G.len₂ t e').mp h
    exact hne (h'.symm.trans heq)
  · intro hne
    have := G.len₂_le t ht
    exact ⟨(lab₂ t).len, by omega, (G.len₂ _ _).mpr ⟨ht, this, rfl⟩, hne⟩

/-! ## The first labels -/

/-- **The low element read by the window of the low element**: every pair `(e, ℓ)` of the window
consists of the last exponent `e₀` of `H` in the first label at the chosen edge and the length of
the prefix that is the low element. -/
theorem loT_lowElt (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) {e ℓ : Nat}
    (h : LoT mm nn F L 0 e ℓ 0) :
    e = e₀ ∧ FP.lastExp true (β₁ ((xt : Int), (yt : Int))) = e₀ ∧
      lowElt β₁ (xt : Int) (yt : Int) = (β₁ ((xt : Int), (yt : Int))).pre ℓ ∧
      ℓ ≤ (β₁ ((xt : Int), (yt : Int))).len ∧
      ¬ ((β₁ ((xt : Int), (yt : Int))).pre ℓ).ends true := by
  have he := H.lo_fun e ℓ h
  subst he
  obtain ⟨_, _, _, hg⟩ := G.vis₁ _ _ _ G.tE_pt
  unfold LoT LowR LowER at h
  rcases h with ⟨_, _, tE', _, h9, gl, _, h2, hc⟩ | ⟨h, _⟩
  · rw [G.tE_iff] at h9
    subst h9
    obtain ⟨_, _, hgl⟩ := (G.len₁ _ _).mp h2
    rw [hg] at hgl
    subst hgl
    have key := lowE_strip_pre (p := mm) (g := β₁ ((xt : Int), (yt : Int))) (e := e) (ℓ := ℓ) (by
      rcases hc with ⟨h1, h6, h7, h8⟩ | ⟨h1, h2, h3 | ⟨c, _, h6, h7⟩⟩
      · left
        obtain ⟨_, _, _, h⟩ := (G.c3 _ _ _).mp h6
        rw [hg] at h
        exact ⟨h1, h, h7, h8⟩
      · exact Or.inr ⟨h1, h2, Or.inl h3⟩
      · obtain ⟨_, _, _, h⟩ := (G.c3 _ _ _).mp h6
        rw [hg] at h
        exact Or.inr ⟨h1, h2, Or.inr ⟨c, h, h7⟩⟩)
    exact ⟨rfl, key.1, key.2.1, key.2.2⟩
  · omega

/-- **The test of the first labels does not fail** at a point whose first label is the low
element followed by `H^(x - A)`, for a low left end `A`. -/
theorem g1T_not_of_lab (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) {x y A : Nat}
    (hlow : DvdN mm (A + e₀) xt)
    (hβ : β₁ ((x : Int), (y : Int)) = (lowElt β₁ (xt : Int) (yt : Int)).hz ((x : Int) - A)) :
    ¬ Bnd L (G1T mm nn F L) 0 x y 0 := by
  rintro ⟨_, _, _, _, hG⟩
  unfold G1T G1R at hG
  obtain ⟨_, _, t₁, _, h1, tE', _, h9, xt', _, yt', _, h91, e, _, ℓ, _, hlo, hfail⟩ := hG
  rw [G.tE_iff] at h9
  subst h9
  obtain ⟨e1, e2⟩ := (H.k1 _ _).mp h91
  subst xt' yt'
  obtain ⟨he, _, hlowE, hℓ, hne⟩ := loT_lowElt H G hlo.2.2.2.2
  subst he
  obtain ⟨ht₁, _, _, hlab⟩ := G.vis₁ _ _ _ h1
  obtain ⟨_, _, _, hgE⟩ := G.vis₁ _ _ _ G.tE_pt
  rw [hlowE, ← hlab] at hβ
  obtain ⟨hpre, hcase⟩ := (eq_pre_hz_iff hℓ hne (by have := H.mm_pos; omega) _).mp hβ
  have hlow' : (mm : Int) ∣ ((A + e : Nat) : Int) - (xt : Int) := hlow
  unfold G1TestFail at hfail
  rcases hfail with ⟨hℓ1, h8⟩ | ⟨hA, hB⟩
  · obtain ⟨_, _, _, hmis⟩ := (G.mis₁ _ _ _).mp h8
    refine not_misC_of_codes (fun i hi => ?_) hmis
    obtain ⟨c, hc⟩ := exists_codeAt_of_lt_len (g := β₁ ((xt : Int), (yt : Int))) (j := i) (by omega)
    refine ⟨c, ?_, ?_⟩
    · rw [hpre i (by omega), hc]
    · rw [hgE, hc]
  · rcases hcase with ⟨hl, hz⟩ | ⟨hl, c, hc, hcm, hz⟩
    · rcases hA with hA | hA
      · exact (lenNe_lab₁_iff G ht₁).mp hA hl
      · exact hA (int_dvd_of_eq_add hz hlow' (by omega))
    · rcases hB with hB | ⟨c', _, h6, hc'⟩
      · exact (lenNe_lab₁_iff G ht₁).mp hB hl
      · obtain ⟨_, _, _, h6'⟩ := (G.c3 _ _ _).mp h6
        rw [hc] at h6'
        cases h6'
        rcases hc' with hc' | hc'
        · omega
        · exact hc' (int_dvd_of_eq_add hz hlow' (by omega))

/-! ## The second labels -/

/-- **A second label that is a prefix of the label at `t₀` followed by `h^z`**: the window of
prefixes shows no mismatch below the prefix, and the length and the last code fit `z`. -/
theorem r7_len_of_pre_hz (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) (hrr : 0 < rr)
    {t₂ t₀ ℓ : Nat} (z : Int) (hℓ : ℓ ≤ (lab₂ t₀).len) (hne : ¬ ((lab₂ t₀).pre ℓ).ends true)
    (heq : lab₂ t₂ = ((lab₂ t₀).pre ℓ).hz z) :
    (∀ j, j < ℓ → ¬ F.r7 0 t₂ t₀ j) ∧
      (((lab₂ t₂).len = ℓ ∧ (rr : Int) ∣ z) ∨
        ((lab₂ t₂).len = ℓ + 1 ∧ ∃ c, vk t₂ ℓ = some c ∧ c < rr ∧ (rr : Int) ∣ z - c)) := by
  obtain ⟨hpre, hcase⟩ := (eq_pre_hz_iff hℓ hne hrr z).mp heq
  refine ⟨fun j hj h7 => ?_, ?_⟩
  · obtain ⟨_, _, _, hmis⟩ := (G.mis₂ _ _ _).mp h7
    refine not_misC_of_codes (fun i hi => ?_) hmis
    obtain ⟨c, hc⟩ := exists_codeAt_of_lt_len (g := lab₂ t₀) (j := i) (by omega)
    refine ⟨c, ?_, ?_⟩
    · rw [G.vk_eq, hpre i (by omega), hc]
    · rw [G.vk_eq, hc]
  · rcases hcase with h | ⟨hl, c, hc, hcr, hz⟩
    · exact Or.inl h
    · exact Or.inr ⟨hl, c, by rw [G.vk_eq]; exact hc, hcr, hz⟩

/-- **The test of the second labels at the bottom of a run does not fail.** -/
theorem g2BotFail_not_of_lab (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) {t₂ t₀ j A x : Nat}
    (ht₂ : t₂ ≤ L) (hj : j + 1 ≤ (lab₂ t₀).len) (hne : ¬ ((lab₂ t₀).pre (j + 1)).ends true)
    (heq : lab₂ t₂ = ((lab₂ t₀).pre (j + 1)).hz ((x : Int) - A)) :
    ¬ G2BotFail rr F.r5 F.r6 F.r7 L t₂ t₀ j A x := by
  obtain ⟨hmis, hcase⟩ := r7_len_of_pre_hz G (by have := H.rr_pos; omega) _ hj hne heq
  unfold G2BotFail
  rintro (h7 | ⟨hA, hB⟩)
  · exact hmis j (by omega) h7
  · rcases hcase with ⟨hl, hz⟩ | ⟨hl, c, hc, hcr, hz⟩
    · rcases hA with hA | hA
      · exact (lenNe_lab₂_iff G ht₂).mp hA hl
      · exact hA (show (rr : Int) ∣ (x : Int) - (A : Int) from hz)
    · rcases hB with hB | ⟨c', _, h6, hc'⟩
      · exact (lenNe_lab₂_iff G ht₂).mp hB hl
      · obtain ⟨_, _, _, h6'⟩ := (H.c4 _ _ _).mp h6
        rw [hc] at h6'
        cases h6'
        rcases hc' with hc' | hc'
        · omega
        · exact hc' (int_dvd_of_eq_add hz (Int.dvd_zero _) (by omega))

/-- **The test of the second labels at the top of the first run does not fail.** -/
theorem g2TopFail_not_first (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) {t₂ t₀ j A x : Nat}
    (ht₂ : t₂ ≤ L) (hj : j ≤ 1) (heq : lab₂ t₂ = (FP.one : FP rr nn).hz ((x : Int) - X)) :
    ¬ G2TopFail rr F.r5 F.r6 F.r7 L t₂ t₀ j A x X := by
  have heq' : lab₂ t₂ = ((lab₂ t₀).pre 0).hz ((x : Int) - X) := by rw [FP.pre_zero]; exact heq
  obtain ⟨_, hcase⟩ := r7_len_of_pre_hz G (by have := H.rr_pos; omega) _ (Nat.zero_le _)
    (by rw [FP.pre_zero]; exact FP.not_ends_one true) heq'
  unfold G2TopFail
  rintro (⟨_, hA, hB⟩ | ⟨hj2, _⟩)
  · rcases hcase with ⟨hl, hz⟩ | ⟨hl, c, hc, hcr, hz⟩
    · rcases hA with hA | hA
      · exact (lenNe_lab₂_iff G ht₂).mp hA hl
      · exact hA (show (rr : Int) ∣ (x : Int) - (X : Int) from hz)
    · rcases hB with hB | ⟨c', _, h6, hc'⟩
      · exact (lenNe_lab₂_iff G ht₂).mp hB hl
      · obtain ⟨_, _, _, h6'⟩ := (H.c4 _ _ _).mp h6
        rw [hc] at h6'
        cases h6'
        rcases hc' with hc' | hc'
        · omega
        · exact hc' (int_dvd_of_eq_add hz (Int.dvd_zero _) (by omega))
  · omega

/-- **The test of the second labels at the top of a later run does not fail.** The label at
the top is the prefix of `j - 1` syllables of the label at `t₀` followed by `h^(x - A')`, and the
code `e₁` at the position `j - 1` is congruent to `A - A'` modulo `rr`. -/
theorem g2TopFail_not_later (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) {t₂ t₀ j A A' x e₁ : Nat}
    (ht₂ : t₂ ≤ L) (hj : 2 ≤ j) (hjl : j - 1 ≤ (lab₂ t₀).len)
    (hne : ¬ ((lab₂ t₀).pre (j - 1)).ends true) (he₁ : vk t₀ (j - 1) = some e₁)
    (hmod : (rr : Int) ∣ (e₁ : Int) - ((A : Int) - (A' : Int)))
    (heq : lab₂ t₂ = ((lab₂ t₀).pre (j - 1)).hz ((x : Int) - A')) :
    ¬ G2TopFail rr F.r5 F.r6 F.r7 L t₂ t₀ j A x X := by
  obtain ⟨hmis, hcase⟩ := r7_len_of_pre_hz G (by have := H.rr_pos; omega) _ hjl hne heq
  unfold G2TopFail
  rintro (⟨hj1, _⟩ | ⟨_, e₁', _, h6, hrest⟩)
  · omega
  · obtain ⟨_, _, _, h6'⟩ := (H.c4 _ _ _).mp h6
    rw [he₁] at h6'
    cases h6'
    rcases hrest with h7 | ⟨hA, hB⟩
    · exact hmis (j - 2) (by omega) h7
    · rcases hcase with ⟨hl, hz⟩ | ⟨hl, c, hc, hcr, hz⟩
      · rcases hA with hA | hA
        · exact (lenNe_lab₂_iff G ht₂).mp hA hl
        · exact hA (int_dvd_of_eq_add hz hmod (by omega))
      · rcases hB with hB | ⟨c', _, h6, hc'⟩
        · exact (lenNe_lab₂_iff G ht₂).mp hB (by omega)
        · obtain ⟨_, _, _, h6'⟩ := (H.c4 _ _ _).mp h6
          rw [show j - 1 = j - 1 from rfl, hc] at h6'
          cases h6'
          rcases hc' with hc' | hc'
          · omega
          · exact hc' (int_dvd_of_eq_add hz hmod (by omega))

end Tiling.Rect2
