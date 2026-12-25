module

public import Tiling.Rect2.MachGGlue
import Lean.Elab.Tactic.Omega

/-!
# The normal form of the prescribed second labels of a stair

For a proposed stair with `k` runs (left ends `A i`, numbers of layers `L i`, from the bottom),
let the second labels be normalized so that the normalized label at the chosen edge is `h^(-X)`.
If the prescribed value at the top of the last run is this label (`pval k = h^(-X)`), then the
prescribed value at the interface below the run `i` is obtained from `h^(-X)` by the inverse
steps of the runs `k - 1, …, i` (`pval_chain`):

  `pval i = chainE (k - i)`, `chainE 0 = h^(-X)`, `chainE (d + 1) = chainE d · Q⁻¹`, where `Q` is
  the step `Z_c^L` of the run `k - 1 - d`.

Up to a last power of `h`, `chainE d` is the element
`Ch d = h^(A(k-1) - X) v^(e(k-1)) h^(A(k-2) - A(k-1)) ⋯ v^(e(k-d))`, `e j = -s L j`
(`chainE_eq`). If no `s L j` is divisible by `n` and no difference of consecutive left ends is
divisible by `r`, the word of `Ch d` grows by two syllables at every run (`word_ch_succ`,
`word_ch_one`), and a last power `h^y` adds one syllable unless `r ∣ y` (`word_hz_ch`). Hence the
labels expected on the interfaces of a stair are prefixes of the label expected at the lower
edge, followed by at most one power of `h`; this is what a machine checks code by code.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

variable {r n : Nat}

/-- The prescribed value at the interface `d` runs below the top of a stair, from the value
`h^(-X)` at the top. -/
def chainE (s : Nat) (A : Nat → Int) (L : Nat → Nat) (X : Int) (k : Nat) : Nat → FP r n
  | 0 => (FP.one : FP r n).hz (-X)
  | d + 1 => (chainE s A L X k d).qz (A (k - 1 - d)) (-((s : Int) * (L (k - 1 - d) : Int)))

/-- **The prescribed values from the top.** -/
theorem pval_chain (s : Nat) (B₀ : FP r n) (A : Nat → Int) (L : Nat → Nat) (X : Int) (k : Nat)
    (hk : pval s B₀ A L k = (FP.one : FP r n).hz (-X)) :
    ∀ d, d ≤ k → pval s B₀ A L (k - d) = chainE s A L X k d
  | 0, _ => by rw [Nat.sub_zero, hk]; rfl
  | d + 1, hd => by
    have ih := pval_chain s B₀ A L X k hk d (by omega)
    have e1 : k - d = (k - (d + 1)) + 1 := by omega
    rw [e1, pval_succ] at ih
    show _ = (chainE s A L X k d).qz (A (k - 1 - d)) (-((s : Int) * (L (k - 1 - d) : Int)))
    rw [← ih, show k - 1 - d = k - (d + 1) by omega, FP.qz_neg]

/-- The element `h^(A(k-1) - X) v^(e(k-1)) ⋯ v^(e(k-d))` (for `d ≥ 1`). -/
def ch (s : Nat) (A : Nat → Int) (L : Nat → Nat) (X : Int) (k : Nat) : Nat → FP r n
  | 0 => (FP.one : FP r n).hz (-X)
  | 0 + 1 => ((FP.one : FP r n).hz (A (k - 1) - X)).vz (-((s : Int) * (L (k - 1) : Int)))
  | d + 1 + 1 => ((ch s A L X k (d + 1)).hz (A (k - 1 - (d + 1)) - A (k - 1 - d))).vz
      (-((s : Int) * (L (k - 1 - (d + 1)) : Int)))

/-- The prescribed values are `ch d` followed by a power of `h`. -/
theorem chainE_eq (s : Nat) (A : Nat → Int) (L : Nat → Nat) (X : Int) (k : Nat) :
    ∀ d, 1 ≤ d → (chainE s A L X k d : FP r n) = (ch s A L X k d).hz (-(A (k - d)))
  | 0, h => absurd h (by omega)
  | 0 + 1, _ => by
    show ((FP.one : FP r n).hz (-X)).qz (A (k - 1 - 0)) _ = _
    unfold FP.qz
    rw [FP.hz_add, show -X + A (k - 1 - 0) = A (k - 1) - X by rw [Nat.sub_zero]; omega,
      show k - (0 + 1) = k - 1 by omega, show k - 1 - 0 = k - 1 by omega]
    rfl
  | d + 1 + 1, _ => by
    show (chainE s A L X k (d + 1)).qz (A (k - 1 - (d + 1))) _ = _
    rw [chainE_eq s A L X k (d + 1) (by omega)]
    unfold FP.qz
    rw [FP.hz_add, show -A (k - (d + 1)) + A (k - 1 - (d + 1)) =
      A (k - 1 - (d + 1)) - A (k - 1 - d) by
        rw [show k - (d + 1) = k - 1 - d by omega]; omega,
      show k - (d + 1 + 1) = k - 1 - (d + 1) by omega]
    rfl

/-! ## Words -/

/-- The word of `one.hz y`. -/
theorem word_one_hz (hr : 0 < r) (y : Int) :
    ((FP.one : FP r n).hz y).word = if (r : Int) ∣ y then [] else [(true, rexp r y)] := by
  by_cases h : (r : Int) ∣ y
  · simp only [h, ite_true]; rw [FP.hz_of_dvd _ h]; rfl
  · simp only [h, ite_false]
    exact FP.word_act_of_not_ends _ true (FP.not_ends_one true) hr h

/-- The word of `g.hz y` for an element that does not end with a power of `h`. -/
theorem word_hz_of_not_ends (hr : 0 < r) {g : FP r n} (hg : ¬ g.ends true) (y : Int) :
    (g.hz y).word = if (r : Int) ∣ y then g.word else (true, rexp r y) :: g.word := by
  by_cases h : (r : Int) ∣ y
  · simp only [h, ite_true]; rw [FP.hz_of_dvd _ h]
  · simp only [h, ite_false]
    exact FP.word_act_of_not_ends _ true hg hr h

/-- The word of `g.vz b` for an element that does not end with a power of `v`. -/
theorem word_vz_of_not_ends (hn : 0 < n) {g : FP r n} (hg : ¬ g.ends false) {b : Int}
    (hb : ¬ (n : Int) ∣ b) : (g.vz b).word = (false, rexp n b) :: g.word :=
  FP.word_act_of_not_ends _ false hg hn hb

theorem ends_false_of_word {g : FP r n} {b : Nat} {w : List (Bool × Nat)}
    (h : g.word = (false, b) :: w) : g.ends false ∧ ¬ g.ends true := by
  refine ⟨⟨b, by unfold FP.last; rw [h]; rfl⟩, fun ⟨e, he⟩ => ?_⟩
  unfold FP.last at he
  rw [h] at he
  simp at he

theorem not_ends_of_word_true {g : FP r n} {a : Nat} {w : List (Bool × Nat)}
    (h : g.word = (true, a) :: w) : ¬ g.ends false := by
  intro ⟨e, he⟩
  unfold FP.last at he
  rw [h] at he
  simp at he

/-- **The word of the first run.** -/
theorem word_ch_one (hr : 0 < r) (hn : 0 < n) (s : Nat) (A : Nat → Int) (L : Nat → Nat)
    (X : Int) (k : Nat) (hL : ¬ (n : Int) ∣ (s : Int) * (L (k - 1) : Int)) :
    (ch s A L X k 1 : FP r n).word =
      (false, rexp n (-((s : Int) * (L (k - 1) : Int)))) ::
        (if (r : Int) ∣ A (k - 1) - X then [] else [(true, rexp r (A (k - 1) - X))]) := by
  show (((FP.one : FP r n).hz (A (k - 1) - X)).vz _).word = _
  have hne : ¬ ((FP.one : FP r n).hz (A (k - 1) - X)).ends false := by
    by_cases h : (r : Int) ∣ A (k - 1) - X
    · rw [FP.hz_of_dvd _ h]; exact FP.not_ends_one false
    · have hw := word_one_hz (n := n) hr (A (k - 1) - X)
      simp only [h, ite_false] at hw
      exact not_ends_of_word_true hw
  rw [word_vz_of_not_ends hn hne (fun h => hL (by
    have := Int.dvd_neg.mpr h; rwa [Int.neg_neg] at this)), word_one_hz hr]

/-- **The word grows by two syllables at every run.** -/
theorem word_ch_succ (hr : 0 < r) (hn : 0 < n) (s : Nat) (A : Nat → Int) (L : Nat → Nat)
    (X : Int) (k d : Nat) (hd : ∃ b w, (ch s A L X k (d + 1) : FP r n).word = (false, b) :: w)
    (hA : ¬ (r : Int) ∣ A (k - 1 - (d + 1)) - A (k - 1 - d))
    (hL : ¬ (n : Int) ∣ (s : Int) * (L (k - 1 - (d + 1)) : Int)) :
    (ch s A L X k (d + 2) : FP r n).word =
      (false, rexp n (-((s : Int) * (L (k - 1 - (d + 1)) : Int)))) ::
        (true, rexp r (A (k - 1 - (d + 1)) - A (k - 1 - d))) ::
          (ch s A L X k (d + 1) : FP r n).word := by
  obtain ⟨b, w, hw⟩ := hd
  show (((ch s A L X k (d + 1)).hz _).vz _).word = _
  have h1 := word_hz_of_not_ends hr (ends_false_of_word hw).2 (A (k - 1 - (d + 1)) - A (k - 1 - d))
  simp only [hA, ite_false] at h1
  rw [word_vz_of_not_ends hn (not_ends_of_word_true h1) (fun h => hL (by
    have := Int.dvd_neg.mpr h; rwa [Int.neg_neg] at this)), h1]

/-- Every `ch d` with `1 ≤ d ≤ k` ends with a power of `v`, under the hypotheses on the runs. -/
theorem ch_ends (hr : 0 < r) (hn : 0 < n) (s : Nat) (A : Nat → Int) (L : Nat → Nat) (X : Int)
    (k : Nat) (hL : ∀ j, j < k → ¬ (n : Int) ∣ (s : Int) * (L j : Int))
    (hA : ∀ j, j + 1 < k → ¬ (r : Int) ∣ A j - A (j + 1)) :
    ∀ d, 1 ≤ d → d ≤ k → ∃ b w, (ch s A L X k d : FP r n).word = (false, b) :: w
  | 0, h, _ => absurd h (by omega)
  | 0 + 1, _, hk => ⟨_, _, word_ch_one hr hn s A L X k (hL _ (by omega))⟩
  | d + 1 + 1, _, hk => ⟨_, _, word_ch_succ hr hn s A L X k d
      (ch_ends hr hn s A L X k hL hA (d + 1) (by omega) (by omega))
      (by
        have := hA (k - 1 - (d + 1)) (by omega)
        rwa [show k - 1 - (d + 1) + 1 = k - 1 - d by omega] at this)
      (hL _ (by omega))⟩

end Tiling.Rect2
