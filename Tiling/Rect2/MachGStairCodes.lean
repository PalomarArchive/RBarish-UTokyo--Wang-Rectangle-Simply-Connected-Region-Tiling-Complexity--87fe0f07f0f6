module

public import Tiling.Rect2.MachGPre
public import Tiling.Rect2.MachGChain
import Lean.Elab.Tactic.Omega

/-!
# The codes of the prescribed second labels of a stair

For a stair of `k` runs (left ends `A i`, numbers of layers `L i`, from the bottom) whose
prescribed second label at the top is `h^(-X)`, the prescribed labels at the interfaces are the
elements `Ch d` followed by a power of `h`, and, if every run adds two syllables (`ChRuns`), the
word of `Ch (d + 1 + e)` ends with the word of `Ch (d + 1)` (`word_ch_extends`). Read from the
first syllable, the code list of the prescribed label `Ch k h^z` at the lower edge is:

* a first code `c₀ < r` of the power `h^(A (k-1) - X)` if `r ∤ A (k - 1) - X`
  (`codeAt_chz_first_syl`); let `j₀ ∈ {0, 1}` be the number of such codes (`chFirst`);
* at the position `j₀ + 2 (k - 1 - i)` the code `r + b` of the syllable `v^b` of the run `i`,
  `b ≡ -s L i (mod n)` (`codeAt_chz_run_syl`);
* between the runs `i + 1` and `i` the code of the power `h^(A i - A (i + 1))`
  (`codeAt_chz_gap_syl`).

Its prefix of `j₀ + 2 (k - 1 - i) + 1` syllables is `Ch (k - i)` (`pre_chz_eq`). A run of
`0 < L < n` layers is read back from the code of its syllable (`runLy_of_layers`).

The low element at the chosen edge is a prefix of the first label at the chosen edge: the label
without its last syllable if this syllable is a power of `H`; a machine reads the exponent of
this syllable from the last code (`lowE_strip_pre`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-! ## Codes of words with a common beginning -/

section words

variable {p q : Nat}

/-- The length of an element whose word ends with the word of another element. -/
theorem len_eq_of_word_append {g g' : FP p q} {w : List (Bool × Nat)} (h : g'.word = w ++ g.word) :
    g'.len = w.length + g.len := by
  show g'.word.length = w.length + g.word.length
  rw [h, List.length_append]

/-- The codes of the common first syllables. -/
theorem codeAt_eq_of_word_append {g g' : FP p q} {w : List (Bool × Nat)} (h : g'.word = w ++ g.word)
    {j : Nat} (hj : j < g.len) : codeAt g' j = codeAt g j := by
  unfold codeAt
  rw [h, List.reverse_append, List.getElem?_append_left (by rw [List.length_reverse]; exact hj)]

/-- An element is the prefix of every element whose word ends with its word. -/
theorem pre_eq_of_word_append {g g' : FP p q} {w : List (Bool × Nat)} (h : g'.word = w ++ g.word) :
    g'.pre g.len = g := by
  apply FP.ext'
  show g'.word.drop (g'.len - g.len) = g.word
  rw [len_eq_of_word_append h, Nat.add_sub_cancel, h, List.drop_left]

/-- The codes of two syllables added at the end. -/
theorem codeAt_of_word_cons_cons {g g' : FP p q} {x y : Bool × Nat}
    (h : g'.word = x :: y :: g.word) :
    codeAt g' g.len = some (sylCode p y) ∧ codeAt g' (g.len + 1) = some (sylCode p x) := by
  unfold codeAt
  have hl : g.word.reverse.length = g.len := List.length_reverse
  rw [h, List.reverse_cons, List.reverse_cons, List.append_assoc]
  constructor
  · rw [List.getElem?_append_right (by omega), hl, Nat.sub_self]; rfl
  · rw [List.getElem?_append_right (by omega), hl, show g.len + 1 - g.len = 1 by omega]; rfl

/-- The code of the last syllable. -/
theorem codeAt_len_sub_one_of_word {g : FP p q} {x : Bool × Nat} {w : List (Bool × Nat)}
    (h : g.word = x :: w) : codeAt g (g.len - 1) = some (sylCode p x) := by
  unfold codeAt
  have hl : g.len = w.length + 1 := by
    show g.word.length = _; rw [h, List.length_cons]
  rw [h, List.reverse_cons, hl, Nat.add_sub_cancel,
    List.getElem?_append_right (by rw [List.length_reverse]; exact Nat.le_refl _)]
  rw [List.length_reverse, Nat.sub_self]; rfl

/-- **The low element is a prefix.** If the last code of `g` is `e < p` (a power of `H`) and
`ℓ` is the number of the other syllables, or `e = 0` and `ℓ` is the length of `g` whose last
syllable is not a power of `H`, then `e` is the last exponent of `H` and the low element is the
prefix of `ℓ` syllables. -/
theorem lowE_strip_pre {g : FP p q} {e ℓ : Nat}
    (h : (1 ≤ g.len ∧ codeAt g (g.len - 1) = some e ∧ e < p ∧ ℓ + 1 = g.len) ∨
      (e = 0 ∧ ℓ = g.len ∧ (g.len = 0 ∨ ∃ c, codeAt g (g.len - 1) = some c ∧ p < c))) :
    FP.lastExp true g = e ∧ FP.strip true g = g.pre ℓ ∧ ℓ ≤ g.len ∧
      ¬ (g.pre ℓ).ends true := by
  obtain ⟨w, hw⟩ := g
  cases w with
  | nil =>
    have hlen : (⟨[], hw⟩ : FP p q).len = 0 := rfl
    rcases h with ⟨h1, _⟩ | ⟨rfl, rfl, _⟩
    · omega
    · refine ⟨rfl, ?_, Nat.le_refl _, ?_⟩
      · apply FP.ext'; rfl
      · rintro ⟨e', he'⟩; cases he'
  | cons x w =>
    have hc := codeAt_len_sub_one_of_word (p := p) (g := ⟨x :: w, hw⟩) rfl
    have hlen : (⟨x :: w, hw⟩ : FP p q).len = w.length + 1 := rfl
    obtain ⟨k, a⟩ := x
    have hx2 := hw.2.1
    have hred := hw.2.2.1
    rcases h with ⟨_, h2, h3, h4⟩ | ⟨rfl, rfl, h3⟩
    · rw [hc, Option.some.injEq] at h2
      cases k with
      | false => unfold sylCode at h2; simp at h2; omega
      | true =>
        unfold sylCode at h2
        simp only [ite_true] at h2
        subst h2
        have hℓ : ℓ = w.length := by omega
        subst hℓ
        have hpre : (⟨(true, a) :: w, hw⟩ : FP p q).pre w.length = ⟨w, hw.2.2.2⟩ := by
          apply FP.ext'
          show List.drop (w.length + 1 - w.length) ((true, a) :: w) = w
          rw [show w.length + 1 - w.length = 1 by omega]; rfl
        refine ⟨rfl, ?_, by omega, ?_⟩
        · rw [hpre]; apply FP.ext'; rfl
        · rw [hpre, FP.not_ends_iff]
          intro y hy e
          exact hred y hy (by rw [e])
    · have hpre : (⟨(k, a) :: w, hw⟩ : FP p q).pre (w.length + 1) = ⟨(k, a) :: w, hw⟩ :=
        FP.pre_of_le _ (Nat.le_refl _)
      rcases h3 with h3 | ⟨c, hc', hpc⟩
      · omega
      · rw [hc, Option.some.injEq] at hc'
        cases k with
        | true => unfold sylCode at hc'; simp only [per] at hx2; simp at hc'; omega
        | false =>
          refine ⟨rfl, ?_, Nat.le_refl _, ?_⟩
          · rw [show (⟨(false, a) :: w, hw⟩ : FP p q).len = w.length + 1 from rfl, hpre]
            apply FP.ext'; rfl
          · rw [show (⟨(false, a) :: w, hw⟩ : FP p q).len = w.length + 1 from rfl, hpre,
              FP.not_ends_iff]
            intro y hy
            simp only [List.head?_cons, Option.some.injEq] at hy
            rw [← hy]
            simp

end words

/-! ## The prescribed labels of a stair -/

section chain

variable {r n : Nat}

/-- The number of codes before the code of the first run: `0` if the first syllable of the
prescribed label at the lower edge is the syllable of the top run, `1` if it is a power of
`h`. -/
def chFirst (r : Nat) (A : Nat → Int) (X : Int) (k : Nat) : Nat :=
  if (r : Int) ∣ A (k - 1) - X then 0 else 1

/-- At most one code comes before the code of the first run. -/
theorem chFirst_le (r : Nat) (A : Nat → Int) (X : Int) (k : Nat) : chFirst r A X k ≤ 1 := by
  unfold chFirst; split <;> omega

/-- The hypotheses on a stair under which every run adds two syllables to the prescribed
labels: no `s L j` is divisible by `n`, and no difference of consecutive left ends is divisible
by `r`. -/
structure ChRuns (r n s : Nat) (A : Nat → Int) (L : Nat → Nat) (k : Nat) : Prop where
  /-- The order of `h` is positive. -/
  hr : 0 < r
  /-- The order of `v` is positive. -/
  hn : 0 < n
  /-- The vertical syllable of every run is not trivial. -/
  hL : ∀ j, j < k → ¬ (n : Int) ∣ (s : Int) * (L j : Int)
  /-- The horizontal syllable between consecutive runs is not trivial. -/
  hA : ∀ j, j + 1 < k → ¬ (r : Int) ∣ A j - A (j + 1)

variable {s : Nat} {A : Nat → Int} {L : Nat → Nat} {X : Int} {k : Nat}

/-- Every run adds two syllables: a power of `h` and the syllable of the run. -/
theorem word_ch_two_more (hc : ChRuns r n s A L k) {d : Nat} (hd : d + 2 ≤ k) :
    (ch s A L X k (d + 2) : FP r n).word =
      (false, rexp n (-((s : Int) * (L (k - 1 - (d + 1)) : Int)))) ::
        (true, rexp r (A (k - 1 - (d + 1)) - A (k - 1 - d))) ::
          (ch s A L X k (d + 1) : FP r n).word := by
  refine word_ch_succ hc.hr hc.hn s A L X k d
    (ch_ends hc.hr hc.hn s A L X k hc.hL hc.hA (d + 1) (by omega) (by omega)) ?_
    (hc.hL _ (by omega))
  have := hc.hA (k - 1 - (d + 1)) (by omega)
  rwa [show k - 1 - (d + 1) + 1 = k - 1 - d by omega] at this

/-- The word of `Ch 1`. -/
theorem word_ch_first_run (hc : ChRuns r n s A L k) (hk : 1 ≤ k) :
    (ch s A L X k 1 : FP r n).word =
      (false, rexp n (-((s : Int) * (L (k - 1) : Int)))) ::
        (if (r : Int) ∣ A (k - 1) - X then [] else [(true, rexp r (A (k - 1) - X))]) :=
  word_ch_one hc.hr hc.hn s A L X k (hc.hL _ (by omega))

/-- The number of syllables of `Ch (d + 1)`. -/
theorem len_ch_runs (hc : ChRuns r n s A L k) : ∀ d, d + 1 ≤ k →
    (ch s A L X k (d + 1) : FP r n).len = chFirst r A X k + 2 * d + 1
  | 0, hk => by
    show (ch s A L X k 1 : FP r n).word.length = _
    rw [word_ch_first_run hc hk]
    unfold chFirst
    split <;> simp
  | d + 1, hk => by
    show (ch s A L X k (d + 2) : FP r n).word.length = _
    rw [word_ch_two_more hc hk, List.length_cons, List.length_cons]
    have := len_ch_runs hc d (by omega)
    unfold FP.len at this
    omega

/-- The word of `Ch (d + 1 + e)` ends with the word of `Ch (d + 1)`. -/
theorem word_ch_extends (hc : ChRuns r n s A L k) (d : Nat) : ∀ e, d + 1 + e ≤ k →
    ∃ w, (ch s A L X k (d + 1 + e) : FP r n).word = w ++ (ch s A L X k (d + 1) : FP r n).word
  | 0, _ => ⟨[], rfl⟩
  | e + 1, he => by
    obtain ⟨w, hw⟩ := word_ch_extends hc d e (by omega)
    have e1 : (ch s A L X k (d + 1 + (e + 1)) : FP r n) = ch s A L X k ((d + e) + 2) := by
      rw [show d + 1 + (e + 1) = (d + e) + 2 by omega]
    have e2 : (ch s A L X k (d + e + 1) : FP r n) = ch s A L X k (d + 1 + e) := by
      rw [show d + e + 1 = d + 1 + e by omega]
    rw [e1, word_ch_two_more hc (by omega), e2, hw]
    exact ⟨_ :: _ :: w, rfl⟩

/-- The prescribed label at the lower edge ends with the word of every `Ch (d + 1)`. -/
theorem word_chz_extends (hc : ChRuns r n s A L k) (z : Int) {d : Nat} (hd : d + 1 ≤ k) :
    ∃ w, ((ch s A L X k k : FP r n).hz z).word =
      w ++ (ch s A L X k (d + 1) : FP r n).word := by
  obtain ⟨w, hw⟩ := word_ch_extends hc (X := X) d (k - (d + 1)) (by omega)
  rw [show d + 1 + (k - (d + 1)) = k by omega] at hw
  obtain ⟨b, w', hb⟩ := ch_ends hc.hr hc.hn s A L X k hc.hL hc.hA k (by omega) (Nat.le_refl _)
  rw [word_hz_of_not_ends hc.hr (ends_false_of_word hb).2 z, hw]
  split
  · exact ⟨w, rfl⟩
  · exact ⟨_ :: w, rfl⟩

/-- `Ch (d + 1)` does not end with a power of `h`. -/
theorem ch_not_endsH (hc : ChRuns r n s A L k) {d : Nat} (hd : d + 1 ≤ k) :
    ¬ (ch s A L X k (d + 1) : FP r n).ends true := by
  obtain ⟨b, w', hb⟩ := ch_ends hc.hr hc.hn s A L X k hc.hL hc.hA (d + 1) (by omega) hd
  exact (ends_false_of_word hb).2

/-- **The prefixes of the prescribed label at the lower edge.** -/
theorem pre_chz_eq (hc : ChRuns r n s A L k) (z : Int) {i : Nat} (hi : i < k) :
    ((ch s A L X k k : FP r n).hz z).pre (chFirst r A X k + 2 * (k - 1 - i) + 1) =
      ch s A L X k (k - i) := by
  obtain ⟨w, hw⟩ := word_chz_extends hc (X := X) z (d := k - 1 - i) (by omega)
  have hl := len_ch_runs hc (X := X) (k - 1 - i) (by omega)
  rw [show k - 1 - i + 1 = k - i by omega] at hw hl
  rw [← hl]
  exact pre_eq_of_word_append hw

/-- **The code of the syllable of the run `i`** in the prescribed label at the lower edge. -/
theorem codeAt_chz_run_syl (hc : ChRuns r n s A L k) (z : Int) {i : Nat} (hi : i < k) :
    codeAt ((ch s A L X k k : FP r n).hz z) (chFirst r A X k + 2 * (k - 1 - i)) =
      some (r + rexp n (-((s : Int) * (L i : Int)))) := by
  obtain ⟨w, hw⟩ := word_chz_extends hc (X := X) z (d := k - 1 - i) (by omega)
  have hl := len_ch_runs hc (X := X) (k - 1 - i) (by omega)
  rw [codeAt_eq_of_word_append hw (by omega)]
  cases hd : k - 1 - i with
  | zero =>
    have hi' : i = k - 1 := by omega
    subst hi'
    have hw1 := word_ch_first_run hc (X := X) (by omega)
    have h1 := codeAt_len_sub_one_of_word (p := r) hw1
    have hl1 := len_ch_runs hc (X := X) 0 (by omega)
    rw [hl1] at h1
    simp only [Nat.mul_zero, Nat.add_zero, Nat.add_sub_cancel] at h1 ⊢
    rw [h1]
    rfl
  | succ d =>
    have hw2 := word_ch_two_more hc (X := X) (d := d) (by omega)
    have h2 := (codeAt_of_word_cons_cons (p := r) hw2).2
    have hl2 := len_ch_runs hc (X := X) d (by omega)
    rw [hl2, show k - 1 - (d + 1) = i by omega] at h2
    rw [show chFirst r A X k + 2 * (d + 1) = chFirst r A X k + 2 * d + 1 + 1 by omega]
    exact h2.trans rfl

/-- **The code of the power of `h` between the runs `i + 1` and `i`.** -/
theorem codeAt_chz_gap_syl (hc : ChRuns r n s A L k) (z : Int) {i : Nat} (hi : i + 1 < k) :
    codeAt ((ch s A L X k k : FP r n).hz z) (chFirst r A X k + 2 * (k - 1 - i) - 1) =
      some (rexp r (A i - A (i + 1))) := by
  obtain ⟨d, hd⟩ : ∃ d, k - 1 - i = d + 1 := ⟨k - 2 - i, by omega⟩
  obtain ⟨w, hw⟩ := word_chz_extends hc (X := X) z (d := d + 1) (by omega)
  have hw2 := word_ch_two_more hc (X := X) (d := d) (by omega)
  have h2 := (codeAt_of_word_cons_cons (p := r) hw2).1
  have hl2 := len_ch_runs hc (X := X) d (by omega)
  have hl3 := len_ch_runs hc (X := X) (d + 1) (by omega)
  rw [hl2, show k - 1 - (d + 1) = i by omega, show k - 1 - d = i + 1 by omega] at h2
  rw [hd, codeAt_eq_of_word_append hw (by omega),
    show chFirst r A X k + 2 * (d + 1) - 1 = chFirst r A X k + 2 * d + 1 by omega]
  exact h2.trans rfl

/-- **The first code**, a power of `h`, if `r ∤ A (k - 1) - X`. -/
theorem codeAt_chz_first_syl (hc : ChRuns r n s A L k) (z : Int) (hk : 1 ≤ k)
    (hj : chFirst r A X k = 1) :
    codeAt ((ch s A L X k k : FP r n).hz z) 0 = some (rexp r (A (k - 1) - X)) := by
  obtain ⟨w, hw⟩ := word_chz_extends hc (X := X) z (d := 0) hk
  have hl := len_ch_runs hc (X := X) 0 hk
  rw [codeAt_eq_of_word_append hw (by omega)]
  have hnd : ¬ (r : Int) ∣ A (k - 1) - X := by
    unfold chFirst at hj; split at hj
    · omega
    · assumption
  have hw1 := word_ch_first_run hc (X := X) hk
  rw [ite_eq_right hnd] at hw1
  unfold codeAt
  rw [hw1]
  rfl

/-- The prescribed label at the lower edge has a code at every position up to the run `0`. -/
theorem len_chz_ge (hc : ChRuns r n s A L k) (z : Int) (hk : 1 ≤ k) :
    chFirst r A X k + 2 * (k - 1) + 1 ≤ ((ch s A L X k k : FP r n).hz z).len := by
  obtain ⟨w, hw⟩ := word_chz_extends hc (X := X) z (d := k - 1) (by omega)
  have hl := len_ch_runs hc (X := X) (k - 1) (by omega)
  rw [len_eq_of_word_append hw, hl]
  omega

end chain


/-! ## Runs from codes -/

/-- **A run of `0 < L < n` layers is read from the code of its syllable.** -/
theorem runLy_of_layers {rr nn ss : Nat} (hn : 0 < nn) {L : Nat} (hL0 : 0 < L) (hLn : L < nn)
    (y : Nat) : RunLy rr nn ss (rr + rexp nn (-((ss : Int) * (L : Int)))) y (y + ss * L) := by
  refine ⟨L, hL0, hLn, ?_, rfl⟩
  have hc := rexp_cast hn (-((ss : Int) * (L : Int)))
  have h1 := Int.emod_nonneg (-((ss : Int) * (L : Int))) (b := (nn : Int)) (by omega)
  have h2 := Int.emod_lt_of_pos (-((ss : Int) * (L : Int))) (b := (nn : Int)) (by omega)
  have e := Int.emod_def (-((ss : Int) * (L : Int))) (nn : Int)
  generalize rexp nn (-((ss : Int) * (L : Int))) = R at hc ⊢
  generalize (-((ss : Int) * (L : Int))) / (nn : Int) = Q at e
  generalize (-((ss : Int) * (L : Int))) % (nn : Int) = M at e hc h1 h2
  -- `ss L + R = nn (-Q)`
  have hsl : ((ss * L : Nat) : Int) = (ss : Int) * (L : Int) := Int.natCast_mul ss L
  have hQ : 0 ≤ -Q := by
    have : (nn : Int) * (-Q) = ((ss * L : Nat) : Int) + R := by rw [Int.mul_neg]; omega
    have hpos : (0 : Int) ≤ ((ss * L : Nat) : Int) + R := by omega
    rw [← this] at hpos
    exact Int.nonneg_of_mul_nonneg_left (by rw [Int.mul_comm]; exact hpos) (by omega)
  have hq : (((-Q).toNat * nn : Nat) : Int) = ((ss * L : Nat) : Int) + R := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg hQ, Int.mul_comm, Int.mul_neg]
    omega
  have hle : ss * L ≤ ss * nn := Nat.mul_le_mul_left ss (Nat.le_of_lt hLn)
  refine ⟨(-Q).toNat, ?_, ?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a := nn)
    have : (-Q).toNat * nn = ss * L + R := by omega
    rw [this, Nat.add_mul]
    omega
  · omega

end Tiling.Rect2
