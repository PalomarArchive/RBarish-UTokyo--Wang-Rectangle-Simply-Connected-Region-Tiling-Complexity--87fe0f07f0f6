module

public import Tiling.Rect2.MachGFound
import Lean.Elab.Tactic.Omega

/-!
# The low element, the tests of the first labels, and a search that finds nothing

Under the hypotheses `CopyH` and `FoundH` on a copy of the search:

* the exponent `e₀` of the window of the low element is the last exponent of the label
  `g = β₁ (xt, yt)` at the left end of the chosen edge, and the low element (the shortest element
  of the coset `g⟨H⟩`) is the prefix of `g` with the length of the window (`low_facts`);
* a visit of the first walk that passes the test of the first labels carries the low element
  followed by `H^(x + e₀ - xt)` (`lab₁_of_pass`);
* if no lower edge is found, the round rejects exactly if the virtual `R` at the chosen edge
  (with the left side `lowR β₁ xt yt = xt - e₀`) does not lie inside the virtual cells, and
  otherwise it removes the cells of this `R` (`copy_notFound`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-- **The visits of the horizontal exterior edges**: their points are visited by both walks. -/
def VisH (F : FR) (L : Nat) : Prop :=
  ∀ x y, 1 ≤ y → ((F.r6 0 x y 0 ∧ ¬ F.r6 0 x (y - 1) 0) ∨ (F.r6 0 x (y - 1) 0 ∧ ¬ F.r6 0 x y 0)) →
    (∃ t, t ≤ L ∧ F.r6 1 t x y) ∧ (∃ t, t ≤ L ∧ F.r6 2 t x y)

/-- The code of the last syllable. -/
theorem codeAt_last {p q : Nat} {g : FP p q} {x : Bool × Nat} {w : List (Bool × Nat)}
    (h : g.word = x :: w) : codeAt g (g.len - 1) = some (sylCode p x) := by
  unfold codeAt FP.len
  rw [h, List.reverse_cons, List.length_cons, Nat.add_sub_cancel,
    List.getElem?_append_right (by rw [List.length_reverse]; exact Nat.le_refl _),
    List.length_reverse, Nat.sub_self]
  rfl

/-- A syllable with a code below `p` is a power of `H` with this exponent. -/
theorem syl_of_code_lt {p q : Nat} {x : Bool × Nat} (hx : x.2 < per p q x.1)
    (h : sylCode p x < p) : x = (true, sylCode p x) := by
  obtain ⟨k, e⟩ := x
  cases k with
  | true => rfl
  | false => unfold sylCode at h; simp at h; omega

/-- A syllable with a code above `p` is a power of `V`. -/
theorem syl_of_code_gt {p q : Nat} {x : Bool × Nat} (hx : x.2 < per p q x.1)
    (h : p < sylCode p x) : x.1 = false := by
  obtain ⟨k, e⟩ := x
  cases k with
  | true => unfold sylCode at h; simp only [per] at hx; simp at h; omega
  | false => rfl

/-- An element whose code at the position `j` is above `p` (a power of `V`): its prefix of
`j + 1` syllables does not end with a power of `H`. -/
theorem not_ends_pre_of_code {p q : Nat} {g : FP p q} {j c : Nat} (h : codeAt g j = some c)
    (hc : p < c) : ¬ (g.pre (j + 1)).ends true := by
  obtain ⟨x, hx, _, _, hlt, hw⟩ := FP.pre_succ g (codeAt_lt h)
  have e : codeAt g j = some (sylCode p x) := by unfold codeAt; rw [hx]; rfl
  rw [h] at e
  cases e
  have hk := syl_of_code_gt hlt hc
  obtain ⟨k, b⟩ := x
  dsimp only at hk
  subst hk
  exact (ends_false_of_word hw).2

variable {mm nn rr ss : Nat} {F : FR} {vk : Nat → Nat → Option Nat} {yt L xt X e₀ tE : Nat}
  {lab₁ : Nat → FP mm ss} {lab₂ : Nat → FP rr nn} {β₁ : Cell → FP mm ss} {β₂ : Cell → FP rr nn}

/-- The label at the left end of the chosen edge is the label of the first walk at `tE`. -/
theorem lab₁_tE (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) :
    lab₁ tE = β₁ ((xt : Int), (yt : Int)) := (G.vis₁ _ _ _ G.tE_pt).2.2.2

/-- **The low element.** The exponent `e₀` of the window of the low element is the last exponent
of the label at the left end of the chosen edge, and the low element is a prefix of this
label. -/
theorem low_facts (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) :
    ∃ ℓ₀, ℓ₀ ≤ L ∧ LoT mm nn F L 0 e₀ ℓ₀ 0 ∧ ℓ₀ ≤ (β₁ ((xt : Int), (yt : Int))).len ∧
      FP.lastExp true (β₁ ((xt : Int), (yt : Int))) = e₀ ∧
      FP.strip true (β₁ ((xt : Int), (yt : Int))) = (β₁ ((xt : Int), (yt : Int))).pre ℓ₀ := by
  obtain ⟨ℓ₀, hℓ₀, hlo⟩ := H.lo
  refine ⟨ℓ₀, hℓ₀, hlo, ?_⟩
  rcases hlo with ⟨_, _, tE', _, h9, gl, _, h2, hc⟩ | ⟨h, _⟩
  · rw [G.tE_iff] at h9
    subst h9
    obtain ⟨_, _, hgl⟩ := (G.len₁ _ _).mp h2
    rw [lab₁_tE G] at hgl
    have hc3 : ∀ j c, F.r6 3 tE' j c → codeAt (β₁ ((xt : Int), (yt : Int))) j = some c :=
      fun j c h => by
        have := ((G.c3 _ _ _).mp h).2.2.2
        rwa [lab₁_tE G] at this
    generalize β₁ ((xt : Int), (yt : Int)) = g at hgl hc3 ⊢
    subst hgl
    rcases hc with ⟨h1, h6, h7, h8⟩ | ⟨rfl, rfl, h0 | ⟨c, _, h6, h7⟩⟩
    · -- the last syllable is a power of `H`
      have hcode := hc3 _ _ h6
      cases hw : g.word with
      | nil => unfold FP.len at h1; rw [hw] at h1; simp at h1
      | cons x w =>
        rw [codeAt_last hw, Option.some.injEq] at hcode
        have hx := red_mem g.red x (by rw [hw]; exact List.mem_cons_self)
        have ex := syl_of_code_lt hx.2 (by omega)
        rw [hcode] at ex
        subst ex
        refine ⟨by omega, ?_, ?_⟩
        · unfold FP.lastExp; rw [hw]; rfl
        · apply FP.ext'
          show FP.stripW true g.word = g.word.drop (g.len - ℓ₀)
          rw [show g.len - ℓ₀ = 1 by omega, hw]
          rfl
    · -- no syllable
      refine ⟨by omega, ?_, ?_⟩
      · unfold FP.lastExp
        have : g.word = [] := by unfold FP.len at h0; exact List.eq_nil_of_length_eq_zero h0
        rw [this]
      · rw [FP.pre_of_le g (Nat.le_refl _)]
        apply FP.strip_of_not_ends
        intro ⟨e, he⟩
        unfold FP.last at he
        unfold FP.len at h0
        rw [List.eq_nil_of_length_eq_zero h0] at he
        cases he
    · -- the last syllable is a power of `V`
      have hcode := hc3 _ _ h6
      cases hw : g.word with
      | nil =>
        unfold FP.len at hcode
        rw [hw] at hcode
        unfold codeAt at hcode
        rw [hw] at hcode
        cases hcode
      | cons x w =>
        rw [codeAt_last hw, Option.some.injEq] at hcode
        have hx := red_mem g.red x (by rw [hw]; exact List.mem_cons_self)
        have hk := syl_of_code_gt hx.2 (by omega)
        refine ⟨Nat.le_refl _, ?_, ?_⟩
        · unfold FP.lastExp; rw [hw]; simp [hk]
        · rw [FP.pre_of_le g (Nat.le_refl _)]
          apply FP.strip_of_not_ends
          intro ⟨e, he⟩
          unfold FP.last at he
          rw [hw] at he
          simp only [List.head?_cons, Option.some.injEq] at he
          rw [he] at hk
          cases hk
  · omega

/-- The length test of the window `2` at a time `t ≤ L`. -/
theorem lenNe₁_iff (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) {t v : Nat}
    (ht : t ≤ L) : LenNe F.r2 L t v ↔ (lab₁ t).len ≠ v := by
  unfold LenNe
  constructor
  · rintro ⟨e', _, h, hne⟩
    rw [((G.len₁ _ _).mp h).2.2]
    exact hne
  · intro h
    exact ⟨(lab₁ t).len, by have := G.len₁_le t ht; omega,
      (G.len₁ _ _).mpr ⟨ht, G.len₁_le t ht, rfl⟩, h⟩

/-- The length test of the window `5` at a time `t ≤ L`. -/
theorem lenNe₂_iff (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) {t v : Nat}
    (ht : t ≤ L) : LenNe F.r5 L t v ↔ (lab₂ t).len ≠ v := by
  unfold LenNe
  constructor
  · rintro ⟨e', _, h, hne⟩
    rw [((G.len₂ _ _).mp h).2.2]
    exact hne
  · intro h
    exact ⟨(lab₂ t).len, by have := G.len₂_le t ht; omega,
      (G.len₂ _ _).mpr ⟨ht, G.len₂_le t ht, rfl⟩, h⟩

/-- Codes that agree up to the position `j`. -/
theorem codes_of_not_misC {u u' : Nat → Option Nat} {j : Nat} (h : ¬ MisC u u' j) :
    ∀ i, i ≤ j → u i = u' i := by
  intro i hi
  apply Classical.byContradiction
  intro hne
  exact h ⟨i, hi, fun ⟨c, h1, h2⟩ => hne (h1.trans h2.symm)⟩

/-- **A visit of the first walk that passes the test of the first labels** carries the low
element followed by `H^(x + e₀ - xt)`. -/
theorem lab₁_of_pass (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) {ℓ₀ : Nat}
    (hℓ : ℓ₀ ≤ (β₁ ((xt : Int), (yt : Int))).len)
    (hs : FP.strip true (β₁ ((xt : Int), (yt : Int))) = (β₁ ((xt : Int), (yt : Int))).pre ℓ₀)
    {t₁ x : Nat} (ht : t₁ ≤ L) (hpass : ¬ G1TestFail mm F.r2 F.r6 F.r8 L t₁ x tE xt e₀ ℓ₀) :
    lab₁ t₁ = ((β₁ ((xt : Int), (yt : Int))).pre ℓ₀).hz ((x : Int) + e₀ - xt) := by
  have hmm := H.mm_pos
  have hgL : (β₁ ((xt : Int), (yt : Int))).len ≤ L := by
    rw [← lab₁_tE G]; exact G.len₁_le _ G.tE_le
  rw [eq_pre_hz_iff hℓ (by rw [← hs]; exact FP.not_ends_strip true _) (by omega)]
  unfold G1TestFail at hpass
  rw [lenNe₁_iff G ht, lenNe₁_iff G ht] at hpass
  refine ⟨fun i hi => ?_, ?_⟩
  · have hmis : ¬ F.r8 0 t₁ tE (ℓ₀ - 1) := fun h => hpass (Or.inl ⟨by omega, h⟩)
    rw [G.mis₁] at hmis
    have hmis' : ¬ MisC (codeAt (lab₁ t₁)) (codeAt (lab₁ tE)) (ℓ₀ - 1) :=
      fun h => hmis ⟨ht, G.tE_le, by omega, h⟩
    rw [codes_of_not_misC hmis' i (by omega), lab₁_tE G]
  · have h2 : ¬ (((lab₁ t₁).len ≠ ℓ₀ ∨ ¬ DvdN mm (x + e₀) xt) ∧ ((lab₁ t₁).len ≠ ℓ₀ + 1 ∨
        ∃ c, c < L + 1 ∧ F.r6 3 t₁ ℓ₀ c ∧ (mm ≤ c ∨ ¬ DvdN mm (x + e₀) (xt + c)))) :=
      fun h => hpass (Or.inr h)
    by_cases hl : (lab₁ t₁).len = ℓ₀
    · refine Or.inl ⟨hl, ?_⟩
      apply Classical.byContradiction
      intro hd
      refine h2 ⟨Or.inr (fun hd' => hd ?_), Or.inl (by omega)⟩
      unfold DvdN at hd'
      rwa [Int.natCast_add] at hd'
    · by_cases hl' : (lab₁ t₁).len = ℓ₀ + 1
      · obtain ⟨c, hc⟩ : ∃ c, codeAt (lab₁ t₁) ℓ₀ = some c := by
          cases h' : codeAt (lab₁ t₁) ℓ₀ with
          | some c => exact ⟨c, rfl⟩
          | none =>
            exfalso
            unfold codeAt at h'
            rw [Option.map_eq_none_iff, List.getElem?_eq_none_iff, List.length_reverse] at h'
            unfold FP.len at hl'
            omega
        have hcL := G.code₁_le _ _ _ hc
        have h6 : F.r6 3 t₁ ℓ₀ c := (G.c3 _ _ _).mpr ⟨ht, by omega, hcL, hc⟩
        refine Or.inr ⟨hl', c, hc, ?_, ?_⟩
        · apply Classical.byContradiction
          intro hn
          exact h2 ⟨Or.inl hl, Or.inr ⟨c, by omega, h6, Or.inl (by omega)⟩⟩
        · apply Classical.byContradiction
          intro hn
          refine h2 ⟨Or.inl hl, Or.inr ⟨c, by omega, h6, Or.inr (fun hd => hn ?_)⟩⟩
          unfold DvdN at hd
          rw [Int.natCast_add, Int.natCast_add] at hd
          rwa [show ((x : Int) + e₀ - xt - c) = (x : Int) + e₀ - ((xt : Int) + c) by omega]
      · exact absurd ⟨Or.inl hl, Or.inl hl'⟩ h2

/-- The window of the low element fails exactly if the virtual `R` at the chosen edge does not
lie inside the virtual cells. -/
theorem rFail_iff (H : CopyH mm nn rr ss F vk yt L xt X e₀) :
    RFailR F.r2 F.r6 F.r9 mm nn L ↔
      ¬ ∀ c, InRect mm nn ((xt : Int) - e₀, (yt : Int) - nn) c → VCset F c := by
  have hmm := H.mm_pos
  have hnn := H.nn_pos
  have hyt := H.yt_le
  have hxt := H.xt_le
  have he₀ := H.e₀_le
  have hnotV : ∀ c : Cell, (c.1 < 0 ∨ c.2 < 0 ∨ (L : Int) ≤ c.1) → ¬ VCset F c := by
    rintro c hc ⟨x, y, rfl, h⟩
    have := H.vc_bd x y h
    dsimp only at hc
    omega
  constructor
  · rintro ⟨e, _, ℓ, _, hlow, xt', _, yt', _, h9, hc⟩ hsub
    obtain ⟨e1, e2⟩ := (H.k1 _ _).mp h9
    have e3 := H.lo_fun e ℓ (Or.inl ⟨rfl, rfl, hlow⟩)
    subst xt' yt' e
    rcases hc with hc | hc | hc | ⟨x, _, y, _, h1, h2, h3, h4, h5⟩
    · refine hnotV ((xt : Int) - e₀, (yt : Int) - 1) (Or.inl (by dsimp only; omega))
        (hsub _ ?_)
      unfold InRect; dsimp only; omega
    · refine hnotV ((xt : Int) - e₀, (yt : Int) - nn) (Or.inr (Or.inl (by dsimp only; omega)))
        (hsub _ ?_)
      unfold InRect; dsimp only; omega
    · refine hnotV ((xt : Int) - e₀ + mm - 1, (yt : Int) - 1)
        (Or.inr (Or.inr (by dsimp only; omega))) (hsub _ ?_)
      unfold InRect; dsimp only; omega
    · obtain ⟨x', y', e, h⟩ := hsub ((x : Int), (y : Int)) (by unfold InRect; dsimp only; omega)
      obtain ⟨rfl, rfl⟩ := natCell_inj e
      exact h5 h
  · intro hn
    apply Classical.byContradiction
    intro hf
    obtain ⟨ℓ₀, hℓ₀, hlo⟩ := H.lo
    have hlow : LowER F.r2 F.r6 F.r9 mm L e₀ ℓ₀ := by
      rcases hlo with ⟨_, _, h⟩ | ⟨h, _⟩
      · exact h
      · omega
    have k := fun h => hf ⟨e₀, by omega, ℓ₀, by omega, hlow, xt, by omega, yt, by omega,
      (H.k1 _ _).mpr ⟨rfl, rfl⟩, h⟩
    apply hn
    intro c hc
    unfold InRect at hc
    dsimp only at hc
    have h1 : e₀ ≤ xt := Nat.le_of_not_lt (fun h => k (Or.inl h))
    have h2 : nn ≤ yt := Nat.le_of_not_lt (fun h => k (Or.inr (Or.inl h)))
    have h3 : xt + mm ≤ L + e₀ := Nat.le_of_not_lt (fun h => k (Or.inr (Or.inr (Or.inl h))))
    refine ⟨c.1.toNat, c.2.toNat, Prod.ext (by dsimp only; omega) (by dsimp only; omega), ?_⟩
    apply Classical.byContradiction
    intro h6
    exact k (Or.inr (Or.inr (Or.inr ⟨c.1.toNat, by omega, c.2.toNat, by omega, by omega,
      by omega, by omega, by omega, h6⟩)))

/-- **A search that finds nothing.** If no lower edge is found, the left side of the virtual `R`
at the chosen edge is `xt - e₀`, the round rejects exactly if this `R` does not lie inside the
virtual cells, and otherwise it removes the cells of this `R`. -/
theorem copy_notFound (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) (hL : 1 ≤ L)
    (hnf : ¬ ∃ t₀, t₀ ≤ L ∧ FoundT mm nn rr ss F vk yt L t₀) :
    lowR β₁ (xt : Int) (yt : Int) = (xt : Int) - e₀ ∧
    (RemT mm nn rr ss F vk yt L 1 0 0 0 ↔
      ¬ ∀ c, InRect mm nn (lowR β₁ (xt : Int) (yt : Int), (yt : Int) - nn) c → VCset F c) ∧
    (¬ RemT mm nn rr ss F vk yt L 1 0 0 0 → ∀ c, RemSet mm nn rr ss F vk yt L c ↔
      InRect mm nn (lowR β₁ (xt : Int) (yt : Int), (yt : Int) - nn) c) := by
  obtain ⟨ℓ₀, hℓ₀, hlo, _, hle, _⟩ := low_facts H G
  have hlowR : lowR β₁ (xt : Int) (yt : Int) = (xt : Int) - e₀ := by unfold lowR; rw [hle]
  have hnD : ¬ Bnd L (DoT mm nn rr ss F vk yt L) 1 L 0 0 := fun h => hnf ((doT1_iff hL).mp h)
  have hnc : ¬ ∃ t₀, Chosen (Bnd L (DoT mm nn rr ss F vk yt L)) t₀ := by
    rintro ⟨t₀, hch⟩
    obtain ⟨ht, hf, _⟩ := (pchosen_iff H).mp hch
    exact hnf ⟨t₀, ht, hf⟩
  have hrej : RemT mm nn rr ss F vk yt L 1 0 0 0 ↔ RFailR F.r2 F.r6 F.r9 mm nn L := by
    unfold RemT RemR
    constructor
    · rintro (⟨h, _⟩ | ⟨_, _, _, _, _, _, _, _, _, ⟨h, _⟩ | ⟨_, _, _, _, hf⟩⟩)
      · omega
      · omega
      · exact hf
    · intro hf
      exact Or.inr ⟨rfl, rfl, rfl, rfl, hnD, ⟨hL, by omega, by omega, by omega,
        Or.inr ⟨rfl, rfl, rfl, rfl, hf⟩⟩⟩
  refine ⟨hlowR, by rw [hlowR]; exact hrej.trans (rFail_iff H), fun hnr c => ?_⟩
  rw [hlowR]
  have hnf2 : ¬ RFailR F.r2 F.r6 F.r9 mm nn L := fun h => hnr (hrej.mpr h)
  have hxt := H.xt_le
  have hyt := H.yt_le
  have he₀ := H.e₀_le
  have hsub := Classical.byContradiction (fun h => hnf2 ((rFail_iff H).mpr h))
  have hrem : ∀ x y : Nat, RemT mm nn rr ss F vk yt L 0 x y 0 ↔
      xt ≤ x + e₀ ∧ x + e₀ < xt + mm ∧ yt ≤ y + nn ∧ y < yt := by
    intro x y
    unfold RemT RemR RemRect RemStair
    constructor
    · rintro (⟨_, _, ⟨t₀, _, hch, _⟩ | ⟨_, _, xt', _, yt', _, h9, e, _, ℓ, _, hl, h1, h2, h3,
        h4⟩⟩ | ⟨h, _⟩)
      · exact absurd ⟨t₀, hch⟩ hnc
      · obtain ⟨rfl, rfl⟩ := (H.k1 _ _).mp h9
        obtain rfl := H.lo_fun e ℓ hl.2.2.2.2
        exact ⟨h1, h2, h3, h4⟩
      · omega
    · rintro ⟨h1, h2, h3, h4⟩
      exact Or.inl ⟨rfl, rfl, Or.inr ⟨hnD, fun h => hnf2 (by
        obtain ⟨_, _, _, _, ⟨h, _⟩ | ⟨_, _, _, _, hf⟩⟩ := h
        · omega
        · exact hf), xt, by omega, yt, by omega,
        (H.k1 _ _).mpr ⟨rfl, rfl⟩, e₀, by omega, ℓ₀, by omega,
        ⟨by omega, by omega, hℓ₀, by omega, hlo⟩, h1, h2, h3, h4⟩⟩
  unfold RemSet InRect
  constructor
  · rintro ⟨x, y, rfl, hr⟩
    obtain ⟨h1, h2, h3, h4⟩ := (hrem x y).mp hr
    dsimp only
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨x, y, rfl, _⟩ := hsub c ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    exact ⟨x, y, rfl, (hrem _ _).mpr ⟨by omega, by omega, by omega, by omega⟩⟩

end Tiling.Rect2
