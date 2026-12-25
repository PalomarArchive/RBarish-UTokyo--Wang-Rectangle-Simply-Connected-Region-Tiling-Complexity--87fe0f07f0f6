module

public import Tiling.Rect2.MachGRuns
import Lean.Elab.Tactic.Omega

/-!
# Comparing prefixes of the codes of two labels

The tests of a proposed stair compare the label at a point of an interface with a prefix of the
label at the lower edge. The window `kM` holds `(0, t, t', j)` if the codes of the labels at the
times `t` and `t'` of a walk differ at some position at most `j`, or one of them has no code
there (`MisC`). It reads the codes from the tag `kc` of the window `kF` (`(kc, t, i, c)`) and the
lengths from the tag `1` of the window `kL` (`(1, t, e, 0)`). `wM_exact` describes the window.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-- The code lists `u` and `u'` do not agree on all positions at most `j`. -/
def MisC (u u' : Nat → Option Nat) (j : Nat) : Prop :=
  ∃ i, i ≤ j ∧ ¬ ∃ c, u i = some c ∧ u' i = some c

/-- The rule of the window `kM` at the quadruple `(a, b, c, d)`. -/
def MRuleW (kF kc kL : Nat) (w : Word) (L a b c d : Nat) : Prop :=
  a = 0 ∧ ∃ i, i < d + 1 ∧
    ((∃ e, e < L + 1 ∧ WBit w L kF kc b i e ∧ ¬ WBit w L kF kc c i e) ∨
     (∃ e, e < L + 1 ∧ ¬ WBit w L kF kc b i e ∧ WBit w L kF kc c i e) ∨
     (∃ e, e < i + 1 ∧ WBit w L kL 1 b e 0) ∨ (∃ e, e < i + 1 ∧ WBit w L kL 1 c e 0))

/-- **The rule of the window of mismatches.** -/
def mBody (kF kc kL : Nat) : Fm 5 :=
  .and (Fm.eq (.var 3) (.const 0)) (.ex (.add (.var 0) (.const 1))
    (.or (.ex (.add (.var 5) (.const 1))
        (.and (winF kF (.var 6) (.const kc) (.var 4) (.var 1) (.var 0))
          (notWinF kF (.var 6) (.const kc) (.var 3) (.var 1) (.var 0))))
      (.or (.ex (.add (.var 5) (.const 1))
          (.and (notWinF kF (.var 6) (.const kc) (.var 4) (.var 1) (.var 0))
            (winF kF (.var 6) (.const kc) (.var 3) (.var 1) (.var 0))))
        (.or (.ex (.add (.var 0) (.const 1))
            (winF kL (.var 6) (.const 1) (.var 4) (.var 0) (.const 0)))
          (.ex (.add (.var 0) (.const 1))
            (winF kL (.var 6) (.const 1) (.var 3) (.var 0) (.const 0)))))))

theorem eval_mBody (kF kc kL : Nat) (w : Word) (L a b c d : Nat) :
    (mBody kF kc kL).eval w (env4 a b c d L) ↔ MRuleW kF kc kL w L a b c d := by
  simp only [mBody, MRuleW, Fm.eval_and, Fm.eval_or, Fm.eval_eq, Fm.eval_ex, eval_winF,
    eval_notWinF, NumExpr.eval, extend_zero, extend_at_one, extend_at_two, extend_at_three,
    extend_at_four, extend_at_five, extend_at_six]

/-- **The window of mismatches after its fixed point.** The tag `kc` of the window `kF` shows
the codes `u t` and the tag `1` of the window `kL` the lengths `len t`; codes exist exactly at
the positions below the length. -/
theorem wM_exact {K kF kL kM : Nat} (hK : kM < K) (hkF : kF ≠ kM) (hkL : kL ≠ kM) (kc : Nat)
    {v : Word} {L : Nat} (hL : 1 ≤ L) (hkc : kc ≤ L) (hlen : v.length = L + K * quads L)
    (hz : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit v L kM a b c d)
    {u : Nat → Nat → Option Nat} {len : Nat → Nat}
    (hu : ∀ t j c, t ≤ L → j ≤ L → c ≤ L → (WBit v L kF kc t j c ↔ u t j = some c))
    (hl : ∀ t e, t ≤ L → e ≤ L → (WBit v L kL 1 t e 0 ↔ len t = e))
    (hul : ∀ t j, (∃ c, u t j = some c) ↔ j < len t)
    (hub : ∀ t j c, u t j = some c → c ≤ L) (hlb : ∀ t, t ≤ L → len t ≤ L) :
    Agree (InWin L kM) v (winFix K kM (mBody kF kc kL) v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (winFix K kM (mBody kF kc kL) v) L kM a b c d ↔ (a = 0 ∧ MisC (u b) (u c) d)) := by
  refine winFix_exact_nr hK (mBody kF kc kL) hlen hz (fun a b c d => a = 0 ∧
    MisC (u b) (u c) d) ?_
  intro w hag a b c d ha hb hc hd
  have ru : ∀ t j c, t ≤ L → j ≤ L → c ≤ L → (WBit w L kF kc t j c ↔ u t j = some c) :=
    fun t j c ht hj hc => by
      rw [hag.wbit (not_inWin_lt hkc ht hj hc hkF.symm)]; exact hu t j c ht hj hc
  have rl : ∀ t e, t ≤ L → e ≤ L → (WBit w L kL 1 t e 0 ↔ len t = e) :=
    fun t e ht he => by
      rw [hag.wbit (not_inWin_lt hL ht he (Nat.zero_le _) hkL.symm)]; exact hl t e ht he
  rw [eval_mBody]
  unfold MRuleW MisC
  constructor
  · rintro ⟨rfl, i, hi, hcase⟩
    refine ⟨rfl, i, by omega, fun ⟨e, h1, h2⟩ => ?_⟩
    rcases hcase with ⟨e', he', b1, b2⟩ | ⟨e', he', b1, b2⟩ | ⟨e', he', b1⟩ | ⟨e', he', b1⟩
    · have h1' := (ru _ _ _ hb (by omega) (by omega)).mp b1
      rw [h1] at h1'
      cases h1'
      exact b2 ((ru _ _ _ hc (by omega) (by omega)).mpr h2)
    · have h2' := (ru _ _ _ hc (by omega) (by omega)).mp b2
      rw [h2] at h2'
      cases h2'
      exact b1 ((ru _ _ _ hb (by omega) (by omega)).mpr h1)
    · have := (rl _ _ hb (by omega)).mp b1
      have := (hul b i).mp ⟨e, h1⟩
      omega
    · have := (rl _ _ hc (by omega)).mp b1
      have := (hul c i).mp ⟨e, h2⟩
      omega
  · rintro ⟨rfl, i, hi, hn⟩
    refine ⟨rfl, i, by omega, ?_⟩
    by_cases h1 : ∃ e, u b i = some e
    · obtain ⟨e, he⟩ := h1
      have hib : i < len b := (hul b i).mp ⟨e, he⟩
      by_cases h2 : ∃ e', u c i = some e'
      · obtain ⟨e', he'⟩ := h2
        have hne : e ≠ e' := fun h => hn ⟨e, he, h ▸ he'⟩
        have heL := hub _ _ _ he
        refine Or.inl ⟨e, by omega, (ru _ _ _ hb (by omega) heL).mpr he, fun b2 => ?_⟩
        have := (ru _ _ _ hc (by omega) heL).mp b2
        rw [he'] at this
        exact hne (Option.some.inj this).symm
      · have hic : ¬ i < len c := fun h => h2 ((hul c i).mpr h)
        have := hlb c hc
        exact Or.inr (Or.inr (Or.inr ⟨len c, by omega, (rl _ _ hc (by omega)).mpr rfl⟩))
    · have hib : ¬ i < len b := fun h => h1 ((hul b i).mpr h)
      have := hlb b hb
      exact Or.inr (Or.inr (Or.inl ⟨len b, by omega, (rl _ _ hb (by omega)).mpr rfl⟩))

/-! ## Virtual codes as functions -/

/-- The virtual code of the code `c` of a syllable of `FP p q` in the frame `d`. -/
def cmap (p q d c : Nat) : Nat :=
  if d = 2 then c
  else if d = 0 then (if c < p then c else 2 * p + q - c)
  else if d = 1 then (if c < p then q + c else c - p)
  else (if c < p then q + p - c else c - p)

theorem codeMap_iff {p q d c c' : Nat} (hd : d < 4) (hc : c ≠ p) (hcq : c < p + q) :
    CodeMap p q d c c' ↔ c' = cmap p q d c := by
  unfold CodeMap cmap
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> by_cases hcp : c < p <;> simp [hcp] <;> omega

/-- The virtual codes of the labels of a walk. -/
def vcodes {p q : Nat} (lab : Nat → FP p q) (d : Nat) (t j : Nat) : Option Nat :=
  (codeAt (lab t) j).map (cmap p q d)

theorem vcodes_iff {p q : Nat} (lab : Nat → FP p q) {d : Nat} (hd : d < 4) (t j c' : Nat) :
    (∃ e, codeAt (lab t) j = some e ∧ CodeMap p q d e c') ↔ vcodes lab d t j = some c' := by
  unfold vcodes
  constructor
  · rintro ⟨e, he, hm⟩
    have hb := codeAt_bound he
    rw [he, Option.map_some, (codeMap_iff hd hb.2.2 hb.2.1).mp hm]
  · intro h
    cases he : codeAt (lab t) j with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he, Option.map_some, Option.some.injEq] at h
      have hb := codeAt_bound he
      exact ⟨e, rfl, (codeMap_iff hd hb.2.2 hb.2.1).mpr h.symm⟩

/-- Virtual codes exist exactly at the positions below the length. -/
theorem vcodes_some_iff {p q : Nat} (lab : Nat → FP p q) (d t j : Nat) :
    (∃ c, vcodes lab d t j = some c) ↔ j < (lab t).len := by
  unfold vcodes
  constructor
  · rintro ⟨c, hc⟩
    cases he : codeAt (lab t) j with
    | none => rw [he] at hc; cases hc
    | some e => exact codeAt_lt he
  · intro h
    have : j < (lab t).word.reverse.length := by rw [List.length_reverse]; exact h
    unfold codeAt
    rw [List.getElem?_eq_getElem this]
    exact ⟨_, rfl⟩

/-- Virtual codes are bounded by `2 p + q`. -/
theorem vcodes_le {p q : Nat} (lab : Nat → FP p q) (d t j c : Nat)
    (h : vcodes lab d t j = some c) : c ≤ 2 * p + q := by
  unfold vcodes at h
  cases he : codeAt (lab t) j with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he, Option.map_some, Option.some.injEq] at h
    have hb := codeAt_bound he
    rw [← h]
    unfold cmap
    split <;> (try split) <;> (try split) <;> (try split) <;> omega

end Tiling.Rect2
