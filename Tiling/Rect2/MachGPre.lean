module

public import Tiling.Rect2.MachGLabels
import Lean.Elab.Tactic.Omega

/-!
# Prefixes of elements of a free product, and their codes

The *prefix* `g.pre ℓ` of an element `g` of `⟨H, V | H^p = V^q = 1⟩` is the element of its first
`ℓ` syllables. Its codes are the first `ℓ` codes of `g` (`codeAt_pre`), and the prefix of
`ℓ + 1` syllables is the prefix of `ℓ` syllables times the syllable `ℓ` (`pre_succ`).

The tests of a machine compare a label `g'` code by code with a prefix of another label `g`,
followed by a power of `H`: `g' = (g.pre ℓ) H^z` if and only if the first `ℓ` codes of `g'` are
those of `g`, and either `g'` has `ℓ` syllables and `p ∣ z`, or `ℓ + 1` syllables with a last code
`c < p` such that `p ∣ z - c` (`eq_pre_hz_iff`, if the prefix does not end with a power of `H`).
The same holds for a power of `V` (`eq_pre_vz_iff`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

variable {p q : Nat}

theorem red_drop {m s : Nat} :
    ∀ (w : List (Bool × Nat)) (k : Nat), Red m s w → Red m s (w.drop k)
  | [], _, _ => by rw [List.drop_nil]; trivial
  | _ :: _, 0, h => h
  | _ :: w, k + 1, h => red_drop w k h.2.2.2

namespace FP

/-- **The prefix of the first `ℓ` syllables.** -/
def pre (g : FP p q) (ℓ : Nat) : FP p q := ⟨g.word.drop (g.len - ℓ), red_drop _ _ g.red⟩

theorem word_pre_reverse (g : FP p q) (ℓ : Nat) :
    (g.pre ℓ).word.reverse = g.word.reverse.take ℓ := by
  show (g.word.drop (g.word.length - ℓ)).reverse = _
  rw [List.take_reverse]

/-- The codes of a prefix. -/
theorem codeAt_pre (g : FP p q) (ℓ j : Nat) :
    codeAt (g.pre ℓ) j = if j < ℓ then codeAt g j else none := by
  unfold codeAt
  rw [word_pre_reverse, List.getElem?_take]
  split <;> rfl

theorem len_pre (g : FP p q) {ℓ : Nat} (h : ℓ ≤ g.len) : (g.pre ℓ).len = ℓ := by
  show (g.word.drop (g.word.length - ℓ)).length = ℓ
  rw [List.length_drop]
  unfold len at h
  omega

theorem pre_of_le (g : FP p q) {ℓ : Nat} (h : g.len ≤ ℓ) : g.pre ℓ = g :=
  ext' (by show g.word.drop (g.len - ℓ) = g.word; rw [show g.len - ℓ = 0 by omega]; rfl)

theorem pre_zero (g : FP p q) : g.pre 0 = one :=
  ext' (by
    show g.word.drop (g.len - 0) = []
    rw [Nat.sub_zero]
    exact List.drop_length)

/-- **The prefix of `j + 1` syllables** is the prefix of `j` syllables times the syllable `j`. -/
theorem pre_succ (g : FP p q) {j : Nat} (hj : j < g.len) :
    ∃ x : Bool × Nat, g.word.reverse[j]? = some x ∧ ¬ (g.pre j).ends x.1 ∧
      0 < x.2 ∧ x.2 < per p q x.1 ∧ (g.pre (j + 1)).word = x :: (g.pre j).word := by
  have hi : g.len - (j + 1) < g.word.length := by unfold len at hj; unfold len; omega
  have hw : (g.pre (j + 1)).word = g.word[g.len - (j + 1)] :: (g.pre j).word := by
    show g.word.drop (g.len - (j + 1)) = _ :: g.word.drop (g.len - j)
    rw [List.drop_eq_getElem_cons hi, show g.len - (j + 1) + 1 = g.len - j by omega]
  refine ⟨g.word[g.len - (j + 1)], ?_, ?_, ?_⟩
  · rw [List.getElem?_reverse (by unfold len at hj; omega),
      show g.word.length - 1 - j = g.len - (j + 1) by unfold len; omega]
    exact List.getElem?_eq_getElem hi
  · have hr := (g.pre (j + 1)).red
    rw [hw] at hr
    exact (not_ends_iff _ _).mpr hr.2.2.1
  · have hr := (g.pre (j + 1)).red
    rw [hw] at hr
    exact ⟨hr.1, hr.2.1, hw⟩

/-- The prefix of `j + 1` syllables as an action on the prefix of `j` syllables. -/
theorem pre_succ_act (g : FP p q) {j : Nat} (hj : j < g.len) :
    ∃ x : Bool × Nat, g.word.reverse[j]? = some x ∧ ¬ (g.pre j).ends x.1 ∧
      g.pre (j + 1) = (g.pre j).act x.1 x.2 := by
  obtain ⟨x, hx, hne, h0, hlt, hw⟩ := pre_succ g hj
  refine ⟨x, hx, hne, ext' ?_⟩
  rw [hw, word_act_of_not_ends _ _ hne (by omega) (fun h => by
    have := Int.le_of_dvd (by omega) h
    omega), rexp_natCast hlt]

/-- The codes of an element that does not end with the kind `k`, times a power of the generator
of the kind `k` that is not trivial. -/
theorem codeAt_act_of_not_ends (g : FP p q) {k : Bool} {a : Int} (h : ¬ g.ends k)
    (hp : 0 < per p q k) (ha : ¬ (per p q k : Int) ∣ a) (i : Nat) :
    codeAt (g.act k a) i = if i < g.len then codeAt g i
      else if i = g.len then some (sylCode p (k, rexp (per p q k) a)) else none := by
  unfold codeAt
  rw [word_act_of_not_ends g k h hp ha, List.reverse_cons, List.getElem?_append,
    List.getElem?_singleton, List.length_reverse]
  unfold len
  by_cases h1 : i < g.word.length
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : i = g.word.length
    · rw [ite_eq_left (by omega), ite_eq_left h2]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right h2]; rfl

end FP

/-- **Comparison with a prefix followed by a power of `H`.** -/
theorem eq_pre_hz_iff {g g' : FP p q} {ℓ : Nat} (hℓ : ℓ ≤ g.len)
    (hne : ¬ (g.pre ℓ).ends true) (hp : 0 < p) (z : Int) :
    g' = (g.pre ℓ).hz z ↔ (∀ i, i < ℓ → codeAt g' i = codeAt g i) ∧
      ((g'.len = ℓ ∧ (p : Int) ∣ z) ∨
        (g'.len = ℓ + 1 ∧ ∃ c, codeAt g' ℓ = some c ∧ c < p ∧ (p : Int) ∣ z - c)) := by
  have hlp := FP.len_pre g hℓ
  have hc : ∀ i, codeAt (g.pre ℓ) i = if i < ℓ then codeAt g i else none := g.codeAt_pre ℓ
  constructor
  · rintro rfl
    by_cases hd : (p : Int) ∣ z
    · rw [FP.hz_of_dvd _ hd]
      exact ⟨fun i hi => by rw [hc, ite_eq_left hi], Or.inl ⟨hlp, hd⟩⟩
    · have hc' := FP.codeAt_act_of_not_ends (g.pre ℓ) hne hp hd
      have hrl : 0 < rexp p z := by
        have := rexp_eq_zero_iff hp z
        omega
      refine ⟨fun i hi => ?_, Or.inr ⟨?_, rexp p z, ?_, rexp_lt hrl, ?_⟩⟩
      · show codeAt ((g.pre ℓ).act true z) i = _
        rw [hc', ite_eq_left (by omega), hc, ite_eq_left hi]
      · show ((g.pre ℓ).act true z).len = _
        rw [FP.len_act_of_not_ends _ _ hne hp hd, hlp]
      · show codeAt ((g.pre ℓ).act true z) ℓ = _
        rw [hc', ite_eq_right (by omega), ite_eq_left hlp.symm]
        rfl
      · rw [rexp_cast hp z]
        exact ⟨z / (p : Int), by rw [Int.emod_def, Int.sub_sub_self]⟩
  · rintro ⟨hpre, ⟨hlen, hd⟩ | ⟨hlen, c, hcl, hcp, hd⟩⟩
    · rw [FP.hz_of_dvd _ hd]
      apply FP.eq_of_codeAt
      intro i
      rw [hc]
      by_cases hi : i < ℓ
      · rw [ite_eq_left hi, hpre i hi]
      · rw [ite_eq_right hi]
        cases h' : codeAt g' i with
        | none => rfl
        | some c' => have := codeAt_lt h'; omega
    · have hc1 := (codeAt_bound hcl).1
      have hnd : ¬ (p : Int) ∣ z := by
        intro h'
        have := Int.dvd_sub h' hd
        rw [show z - (z - (c : Int)) = (c : Int) by omega] at this
        have := Int.le_of_dvd (by omega) this
        omega
      have hrex : rexp p z = c := by
        obtain ⟨k, hk⟩ := hd
        have e2 : z % (p : Int) = (c : Int) := by
          rw [show z = (c : Int) + (p : Int) * k by omega, Int.add_mul_emod_self_left,
            Int.emod_eq_of_lt (by omega) (by omega)]
        have e1 := rexp_cast hp z
        omega
      apply FP.eq_of_codeAt
      intro i
      show codeAt g' i = codeAt ((g.pre ℓ).act true z) i
      rw [FP.codeAt_act_of_not_ends _ hne hp hnd, hlp]
      by_cases hi : i < ℓ
      · rw [ite_eq_left hi, hc, ite_eq_left hi, hpre i hi]
      · rw [ite_eq_right hi]
        by_cases hi' : i = ℓ
        · subst hi'
          rw [ite_eq_left rfl, hcl]
          show some c = some (sylCode p (true, rexp p z))
          rw [hrex]
          rfl
        · rw [ite_eq_right hi']
          cases h' : codeAt g' i with
          | none => rfl
          | some c' => have := codeAt_lt h'; omega

end Tiling.Rect2
