module

public import Tiling.Rect2.MachGLowX
import Lean.Elab.Tactic.Omega

/-!
# The labels along the chosen path of a copy

Under the hypotheses `CopyH` and `FoundH`, the tests passed by a reachable left end describe the
labels of the visits at its exterior edges:

* a visit of the second walk at the bottom of the run at the position `j` (with the left end
  `A`) carries the prefix of `j + 1` codes of the label `w` at the chosen lower edge followed by
  `h^(x - A)` (`lab₂_of_bot`); at the top of the first run it carries `h^(x - X)`
  (`lab₂_of_top0`); at the top of a later run the prefix of `j - 1` codes followed by
  `h^(x + e₁ - A)` with the code `e₁` at the position `j - 1` (`lab₂_of_top`);
* the prescribed values `pval` of a proposal along the chosen path are the prefixes of `w` up to
  the code of each run, followed by `h^(-A i)` (`pval_path`), and the prescribed value at the
  top of the stair is `h^(-X)` (`pval_top`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Prefixes and codes -/

/-- The syllable at a position with a known code. -/
theorem syl_at {p q : Nat} {g : FP p q} {j c : Nat} (h : codeAt g j = some c) :
    ∃ x : Bool × Nat, g.word.reverse[j]? = some x ∧ sylCode p x = c := by
  unfold codeAt at h
  cases hx : g.word.reverse[j]? with
  | none => rw [hx] at h; cases h
  | some x => rw [hx] at h; exact ⟨x, rfl, Option.some.inj h⟩

/-- Every position below the length has a code. -/
theorem codeAt_some {p q : Nat} {g : FP p q} {j : Nat} (h : j < g.len) :
    ∃ c, codeAt g j = some c := by
  unfold codeAt
  rw [List.getElem?_eq_getElem (by rw [List.length_reverse]; exact h)]
  exact ⟨_, rfl⟩

/-- The prefix grows by a power of `H` at a code below `p`. -/
theorem pre_succ_h {p q : Nat} {g : FP p q} {j c : Nat} (h : codeAt g j = some c) (hc : c < p) :
    g.pre (j + 1) = (g.pre j).hz c := by
  obtain ⟨x, hx, _, e⟩ := FP.pre_succ_act g (codeAt_lt h)
  obtain ⟨x', hx', hs⟩ := syl_at h
  rw [hx] at hx'
  cases hx'
  obtain ⟨k, b⟩ := x
  cases k with
  | true =>
    unfold sylCode at hs
    simp only [ite_true] at hs
    subst hs
    exact e
  | false => unfold sylCode at hs; simp at hs; omega

/-- The prefix grows by a power of `V` at a code above `p`. -/
theorem pre_succ_v {p q : Nat} {g : FP p q} {j c : Nat} (h : codeAt g j = some c) (hc : p < c) :
    g.pre (j + 1) = (g.pre j).vz ((c : Int) - p) := by
  obtain ⟨x, hx, _, e⟩ := FP.pre_succ_act g (codeAt_lt h)
  obtain ⟨x', hx', hs⟩ := syl_at h
  rw [hx] at hx'
  cases hx'
  obtain ⟨k, b⟩ := x
  cases k with
  | true =>
    have hred := red_mem g.red (true, b) (List.mem_reverse.mp (List.mem_of_getElem? hx))
    unfold sylCode at hs
    simp only [ite_true] at hs
    simp only [per] at hred
    omega
  | false =>
    unfold sylCode at hs
    simp only [Bool.false_eq_true, ite_false] at hs
    rw [e]
    show (g.pre j).act false (b : Int) = (g.pre j).act false ((c : Int) - p)
    rw [show ((c : Int) - p) = (b : Int) by omega]

/-- **Comparison with a prefix followed by a power of `H`**, in the form of a failed test. -/
theorem eq_of_lenTest {p q : Nat} {g g' : FP p q} {ℓ : Nat} (hℓ : ℓ ≤ g.len)
    (hne : ¬ (g.pre ℓ).ends true) (hp : 0 < p) {z : Int}
    (hcodes : ∀ i, i < ℓ → codeAt g' i = codeAt g i)
    (htest : ¬ ((g'.len ≠ ℓ ∨ ¬ (p : Int) ∣ z) ∧
      (g'.len ≠ ℓ + 1 ∨ ∃ c, codeAt g' ℓ = some c ∧ (p ≤ c ∨ ¬ (p : Int) ∣ z - c)))) :
    g' = (g.pre ℓ).hz z := by
  rw [eq_pre_hz_iff hℓ hne hp]
  refine ⟨hcodes, ?_⟩
  by_cases hl : g'.len = ℓ
  · exact Or.inl ⟨hl, Classical.byContradiction fun hd => htest ⟨Or.inr hd, Or.inl (by omega)⟩⟩
  · by_cases hl' : g'.len = ℓ + 1
    · obtain ⟨c, hc⟩ := codeAt_some (g := g') (j := ℓ) (by omega)
      refine Or.inr ⟨hl', c, hc, ?_, ?_⟩
      · exact Classical.byContradiction fun hn =>
          htest ⟨Or.inl hl, Or.inr ⟨c, hc, Or.inl (by omega)⟩⟩
      · exact Classical.byContradiction fun hn => htest ⟨Or.inl hl, Or.inr ⟨c, hc, Or.inr hn⟩⟩
    · exact absurd ⟨Or.inl hl, Or.inl hl'⟩ htest

variable {mm nn rr ss : Nat} {F : FR} {vk : Nat → Nat → Option Nat} {yt L xt X e₀ tE : Nat}
  {lab₁ : Nat → FP mm ss} {lab₂ : Nat → FP rr nn} {β₁ : Cell → FP mm ss} {β₂ : Cell → FP rr nn}

/-! ## The tests of the second labels -/

/-- The codes of the second walk read from the window of the frame. -/
theorem r6_4_iff (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) {t j c : Nat} (ht : t ≤ L) :
    F.r6 4 t j c ↔ codeAt (lab₂ t) j = some c := by
  rw [H.c4, ← G.vk_eq]
  constructor
  · exact fun h => h.2.2.2
  · intro h
    obtain ⟨hj, hc⟩ := H.vk_bd t j c ht h
    exact ⟨ht, by omega, hc, h⟩

/-- Codes of two visits of the second walk that are not compared as different. -/
theorem codes₂_of_not_mis (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂)
    {t t' j : Nat} (ht : t ≤ L) (ht' : t' ≤ L) (hj : j ≤ L) (h : ¬ F.r7 0 t t' j) :
    ∀ i, i ≤ j → codeAt (lab₂ t) i = codeAt (lab₂ t') i := by
  intro i hi
  rw [G.mis₂] at h
  have := codes_of_not_misC (fun h' => h ⟨ht, ht', hj, h'⟩) i hi
  rwa [G.vk_eq, G.vk_eq] at this

/-- The length and last code test of a visit of the second walk, from a passed test. -/
theorem lenTest₂ (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) {t₂ ℓ a b : Nat} (ht₂ : t₂ ≤ L)
    (hpass : ¬ ((LenNe F.r5 L t₂ ℓ ∨ ¬ DvdN rr a b) ∧ (LenNe F.r5 L t₂ (ℓ + 1) ∨
      ∃ c, c < L + 1 ∧ F.r6 4 t₂ ℓ c ∧ (rr ≤ c ∨ ¬ DvdN rr a (b + c))))) :
    ¬ (((lab₂ t₂).len ≠ ℓ ∨ ¬ (rr : Int) ∣ (a : Int) - b) ∧ ((lab₂ t₂).len ≠ ℓ + 1 ∨
      ∃ c, codeAt (lab₂ t₂) ℓ = some c ∧ (rr ≤ c ∨ ¬ (rr : Int) ∣ (a : Int) - b - c))) := by
  rintro ⟨h1, h2⟩
  apply hpass
  refine ⟨?_, ?_⟩
  · rcases h1 with h | h
    · exact Or.inl ((lenNe₂_iff G ht₂).mpr h)
    · exact Or.inr h
  · rcases h2 with h | ⟨c, hc, h⟩
    · exact Or.inl ((lenNe₂_iff G ht₂).mpr h)
    · have hcL := (H.vk_bd t₂ ℓ c ht₂ (by rw [G.vk_eq]; exact hc)).2
      refine Or.inr ⟨c, by omega, (r6_4_iff H G ht₂).mpr hc, ?_⟩
      rcases h with h | h
      · exact Or.inl h
      · refine Or.inr (fun hd => h ?_)
        unfold DvdN at hd
        rw [Int.natCast_add] at hd
        rwa [show (a : Int) - b - c = (a : Int) - ((b : Int) + c) by omega]

/-- **A visit at the bottom of a run** carries the prefix of `j + 1` codes of the label at the
lower edge followed by `h^(x - A)`. -/
theorem lab₂_of_bot (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) {t₂ t₀ j A x cd : Nat}
    (ht₂ : t₂ ≤ L) (ht₀ : t₀ ≤ L) (hcd : codeAt (lab₂ t₀) j = some cd) (hcd' : rr < cd)
    (hpass : ¬ G2BotFail rr F.r5 F.r6 F.r7 L t₂ t₀ j A x) :
    lab₂ t₂ = ((lab₂ t₀).pre (j + 1)).hz ((x : Int) - A) := by
  have hjl := codeAt_lt hcd
  have hjL : j < L := (H.vk_bd t₀ j cd ht₀ (by rw [G.vk_eq]; exact hcd)).1
  unfold G2BotFail at hpass
  apply eq_of_lenTest (by omega) (not_ends_pre_of_code hcd hcd') (by have := H.rr_pos; omega)
  · intro i hi
    exact codes₂_of_not_mis G ht₂ ht₀ (by omega) (fun h => hpass (Or.inl h)) i (by omega)
  · exact lenTest₂ H G ht₂ (fun h => hpass (Or.inr h))

/-- **A visit at the top of the first run** carries `h^(x - X)`. -/
theorem lab₂_of_top0 (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) {t₂ t₀ j A x : Nat}
    (ht₂ : t₂ ≤ L) (hj : j ≤ 1) (hpass : ¬ G2TopFail rr F.r5 F.r6 F.r7 L t₂ t₀ j A x X) :
    lab₂ t₂ = (FP.one : FP rr nn).hz ((x : Int) - X) := by
  have e : ((FP.one : FP rr nn).pre 0) = FP.one := FP.pre_zero _
  rw [← e]
  apply eq_of_lenTest (Nat.zero_le _) (by rw [e]; exact FP.not_ends_one true)
    (by have := H.rr_pos; omega)
  · intro i hi; omega
  · exact lenTest₂ H G ht₂ (fun h => hpass (Or.inl ⟨hj, h⟩))

/-- **A visit at the top of a later run** carries the prefix of `j - 1` codes of the label at the
lower edge followed by `h^(x + e₁ - A)`. -/
theorem lab₂_of_top (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (G : FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂) {t₂ t₀ j A x cd e₁ : Nat}
    (ht₂ : t₂ ≤ L) (ht₀ : t₀ ≤ L) (hj : 2 ≤ j) (hcd : codeAt (lab₂ t₀) (j - 2) = some cd)
    (hcd' : rr < cd) (he₁ : codeAt (lab₂ t₀) (j - 1) = some e₁)
    (hpass : ¬ G2TopFail rr F.r5 F.r6 F.r7 L t₂ t₀ j A x X) :
    lab₂ t₂ = ((lab₂ t₀).pre (j - 1)).hz ((x : Int) + e₁ - A) := by
  have hjl := codeAt_lt he₁
  have he₁L := (H.vk_bd t₀ (j - 1) e₁ ht₀ (by rw [G.vk_eq]; exact he₁))
  have hne := not_ends_pre_of_code hcd hcd'
  rw [show j - 2 + 1 = j - 1 by omega] at hne
  have hpass' : ¬ (F.r7 0 t₂ t₀ (j - 2) ∨ ((LenNe F.r5 L t₂ (j - 1) ∨ ¬ DvdN rr (x + e₁) A) ∧
      (LenNe F.r5 L t₂ (j - 1 + 1) ∨ ∃ c, c < L + 1 ∧ F.r6 4 t₂ (j - 1) c ∧
        (rr ≤ c ∨ ¬ DvdN rr (x + e₁) (A + c))))) := by
    intro h
    apply hpass
    refine Or.inr ⟨hj, e₁, by omega, (r6_4_iff H G ht₀).mpr he₁, ?_⟩
    rw [show j - 1 + 1 = j by omega] at h
    exact h
  apply eq_of_lenTest (by omega) hne (by have := H.rr_pos; omega)
  · intro i hi
    exact codes₂_of_not_mis G ht₂ ht₀ (by omega) (fun h => hpass' (Or.inl h)) i (by omega)
  · have := lenTest₂ H G ht₂ (fun h => hpass' (Or.inr h))
    rwa [Int.natCast_add] at this

end Tiling.Rect2
