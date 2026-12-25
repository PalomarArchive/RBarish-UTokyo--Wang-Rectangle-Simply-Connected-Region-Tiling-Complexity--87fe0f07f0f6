module

public import Tiling.Rect2.ExtSelect
import Lean.Elab.Tactic.Omega

/-!
# The extraction lemma

Let `T` be a labeled tiling of a set `D` by `R = m × n` and `T = r × s` (`IsGenPair`). A stair of
`k` runs (`StairHyp`) has left ends `A i`, numbers of layers `0 < L i < n`, consecutive left ends
differing by a nonzero multiple of `m` of absolute value less than `W = m r`, all proposed cells
in `D`, an anchor at each end with the prescribed normalized values, and at every internal turn
an anchor for the run below (above) whenever a cell of its interval just above (below) the line
is missing from `D`. The extraction lemma (`GTiling.extraction`): every proposed tile of every
run occurs in the tiling, and the normalized values at the bottom and the top of every run are
the prescribed ones.

The proof is by induction on the number of runs. If a cell just above the line is missing at the
turn after the run `a`, the prefix ending with the run `a` has an anchor at its top; the prefix is
proved first, and then the top of the run `a` (or the anchor given by the hypothesis) is an anchor
for the remaining runs. The case of a missing cell just below the line is symmetric. In the
remaining case both rows at every turn are complete, and `GTiling.two_row_case` gives a run that is
entirely present; its bottom and top are anchors for the runs before and after it.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling FP

variable {m n r s : Nat} {D : Cell → Prop}

/-- The hypotheses of the extraction lemma for a stair of `k` runs with left ends `A i`, numbers of
layers `L i`, lowest ordinate `y₀` and prescribed normalized value `B₀` at the bottom. -/
structure StairHyp (T : GTiling m n r s D) (k : Nat) (A : Nat → Int) (L : Nat → Nat) (y₀ : Int)
    (B₀ : FP r n) : Prop where
  /-- Every run has between `1` and `n - 1` layers. -/
  len : ∀ i, i < k → 0 < L i ∧ L i < n
  /-- Consecutive left ends differ by a nonzero multiple of `m` of absolute value less than
  `m r`. -/
  step : ∀ i, i + 1 < k → (m : Int) ∣ A (i + 1) - A i ∧ A (i + 1) ≠ A i ∧
    A (i + 1) - A i < m * r ∧ A i - A (i + 1) < m * r
  /-- All proposed cells belong to `D`. -/
  cells : ∀ i, i < k → ∀ x y, A i ≤ x → x < A i + m * r → ord s y₀ L i ≤ y →
    y < ord s y₀ L (i + 1) → D (x, y)
  /-- An anchor at the bottom. -/
  bot : 0 < k → Anchor T (A 0) y₀ B₀
  /-- An anchor at the top. -/
  top : 0 < k → Anchor T (A (k - 1)) (ord s y₀ L k) (pval s B₀ A L k)
  /-- An anchor for the run below a turn where a cell of its interval above the line is
  missing. -/
  turnU : ∀ i, i + 1 < k → (∃ x, A i ≤ x ∧ x < A i + m * r ∧ ¬ D (x, ord s y₀ L (i + 1))) →
    Anchor T (A i) (ord s y₀ L (i + 1)) (pval s B₀ A L (i + 1))
  /-- An anchor for the run above a turn where a cell of its interval below the line is
  missing. -/
  turnD : ∀ i, i + 1 < k →
    (∃ x, A (i + 1) ≤ x ∧ x < A (i + 1) + m * r ∧ ¬ D (x, ord s y₀ L (i + 1) - 1)) →
    Anchor T (A (i + 1)) (ord s y₀ L (i + 1)) (pval s B₀ A L (i + 1))

/-- The conclusion for the run `i`: all its proposed tiles occur in the tiling, and the
normalized values at its bottom and its top are the prescribed ones. -/
def RunOK (T : GTiling m n r s D) (A : Nat → Int) (L : Nat → Nat) (y₀ : Int) (B₀ : FP r n)
    (i : Nat) : Prop :=
  (∀ c, c < m → Matched T A L y₀ i c) ∧ T.norm₂ (A i) (ord s y₀ L i) = pval s B₀ A L i ∧
    T.norm₂ (A i) (ord s y₀ L (i + 1)) = pval s B₀ A L (i + 1)

theorem runOK_shift {T : GTiling m n r s D} {A : Nat → Int} {L : Nat → Nat} {y₀ : Int}
    {B₀ : FP r n} (j i : Nat)
    (h : RunOK T (fun i => A (i + j)) (fun i => L (i + j)) (ord s y₀ L j) (pval s B₀ A L j) i) :
    RunOK T A L y₀ B₀ (i + j) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun c hc l hl => ?_, ?_, ?_⟩
  · have := h1 c hc l hl
    rw [ord_shift] at this
    exact this
  · rw [ord_shift, pval_shift] at h2
    exact h2
  · rw [ord_shift, pval_shift, show i + 1 + j = i + j + 1 by omega] at h3
    exact h3

/-- The prefix of the first `j` runs, with a given anchor at its top. -/
theorem StairHyp.prefix {T : GTiling m n r s D} {k : Nat} {A : Nat → Int} {L : Nat → Nat}
    {y₀ : Int} {B₀ : FP r n} (h : StairHyp T k A L y₀ B₀) (j : Nat) (hj : j ≤ k)
    (htop : 0 < j → Anchor T (A (j - 1)) (ord s y₀ L j) (pval s B₀ A L j)) :
    StairHyp T j A L y₀ B₀ where
  len i hi := h.len i (by omega)
  step i hi := h.step i (by omega)
  cells i hi := h.cells i (by omega)
  bot hj' := h.bot (by omega)
  top := htop
  turnU i hi := h.turnU i (by omega)
  turnD i hi := h.turnD i (by omega)

/-- The suffix of the runs from `j` on, with a given anchor at its bottom. -/
theorem StairHyp.suffix {T : GTiling m n r s D} {k : Nat} {A : Nat → Int} {L : Nat → Nat}
    {y₀ : Int} {B₀ : FP r n} (h : StairHyp T k A L y₀ B₀) (j : Nat) (hj : j < k)
    (hbot : Anchor T (A j) (ord s y₀ L j) (pval s B₀ A L j)) :
    StairHyp T (k - j) (fun i => A (i + j)) (fun i => L (i + j)) (ord s y₀ L j)
      (pval s B₀ A L j) where
  len i hi := h.len (i + j) (by omega)
  step i hi := by
    have := h.step (i + j) (by omega)
    rw [show i + j + 1 = i + 1 + j by omega] at this
    exact this
  cells i hi x y h1 h2 h3 h4 := by
    rw [ord_shift] at h3
    rw [ord_shift, show i + 1 + j = i + j + 1 by omega] at h4
    exact h.cells (i + j) (by omega) x y h1 h2 h3 h4
  bot _ := by
    show Anchor T (A (0 + j)) (ord s (ord s y₀ L j) (fun i => L (i + j)) 0)
      (pval s (pval s B₀ A L j) (fun i => A (i + j)) (fun i => L (i + j)) 0)
    rw [Nat.zero_add]
    exact hbot
  top _ := by
    show Anchor T (A (k - j - 1 + j)) (ord s (ord s y₀ L j) (fun i => L (i + j)) (k - j))
      (pval s (pval s B₀ A L j) (fun i => A (i + j)) (fun i => L (i + j)) (k - j))
    rw [ord_shift, pval_shift, show k - j - 1 + j = k - 1 by omega, Nat.sub_add_cancel (by omega)]
    exact h.top (by omega)
  turnU i hi hx := by
    show Anchor T (A (i + j)) (ord s (ord s y₀ L j) (fun i => L (i + j)) (i + 1))
      (pval s (pval s B₀ A L j) (fun i => A (i + j)) (fun i => L (i + j)) (i + 1))
    rw [ord_shift, pval_shift, show i + 1 + j = i + j + 1 by omega]
    apply h.turnU (i + j) (by omega)
    obtain ⟨x, h1, h2, h3⟩ := hx
    refine ⟨x, h1, h2, ?_⟩
    rw [ord_shift, show i + 1 + j = i + j + 1 by omega] at h3
    exact h3
  turnD i hi hx := by
    show Anchor T (A (i + 1 + j)) (ord s (ord s y₀ L j) (fun i => L (i + j)) (i + 1))
      (pval s (pval s B₀ A L j) (fun i => A (i + j)) (fun i => L (i + j)) (i + 1))
    rw [ord_shift, pval_shift, show i + 1 + j = i + j + 1 by omega]
    apply h.turnD (i + j) (by omega)
    obtain ⟨x, h1, h2, h3⟩ := hx
    refine ⟨x, by rw [show i + j + 1 = i + 1 + j by omega]; exact h1,
      by rw [show i + j + 1 = i + 1 + j by omega]; exact h2, ?_⟩
    rw [ord_shift, show i + 1 + j = i + j + 1 by omega] at h3
    exact h3

theorem RunOK.bottom_row {T : GTiling m n r s D} {A : Nat → Int} {L : Nat → Nat} {y₀ : Int}
    {B₀ : FP r n} {i : Nat} (h : RunOK T A L y₀ B₀ i) (hL : 0 < L i) :
    ∀ c, c < m → (r, s, (A i + r * c, ord s y₀ L i)) ∈ T.placed := by
  intro c hc
  have := h.1 c hc 0 hL
  rwa [Int.natCast_zero, Int.mul_zero, Int.add_zero] at this

theorem RunOK.top_row {T : GTiling m n r s D} {A : Nat → Int} {L : Nat → Nat} {y₀ : Int}
    {B₀ : FP r n} {i : Nat} (h : RunOK T A L y₀ B₀ i) (hL : 0 < L i) :
    ∀ c, c < m → (r, s, (A i + r * c, ord s y₀ L (i + 1) - s)) ∈ T.placed := by
  intro c hc
  have := h.1 c hc (L i - 1) (by omega)
  rwa [show ord s y₀ L i + (s : Int) * ((L i - 1 : Nat) : Int) = ord s y₀ L (i + 1) - s by
    rw [ord_succ, Int.natCast_sub hL, Int.mul_sub, Int.natCast_one, Int.mul_one]
    omega] at this

namespace GTiling

variable (T : GTiling m n r s D)

/-- **The extraction lemma.** For every stair satisfying the hypotheses `StairHyp`, every proposed
tile of every run occurs in the tiling, and the normalized second labels at the bottom and the top
of every run are the prescribed values. -/
theorem extraction (hgp : IsGenPair m n r s) :
    ∀ (k : Nat) (A : Nat → Int) (L : Nat → Nat) (y₀ : Int) (B₀ : FP r n),
      StairHyp T k A L y₀ B₀ → ∀ i, i < k → RunOK T A L y₀ B₀ i := by
  have hm : 0 < m := by have := hgp.1; omega
  have hn : 0 < n := by have := hgp.2.1; omega
  have hr : 0 < r := by have := hgp.2.2.1; omega
  have hs : 0 < s := by have := hgp.2.2.2.1; omega
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro A L y₀ B₀ h i hi
    -- the anchor for the runs after the run `a`, given by the top of the run `a`
    have topAnchor : ∀ a, a + 1 < k → RunOK T A L y₀ B₀ a →
        (∀ x, A (a + 1) ≤ x → x < A (a + 1) + m * r → D (x, ord s y₀ L (a + 1) - 1)) →
        Anchor T (A (a + 1)) (ord s y₀ L (a + 1)) (pval s B₀ A L (a + 1)) := by
      intro a ha hok hsup
      obtain ⟨h1, h2, h3, h4⟩ := h.step a ha
      have h1' : (m : Int) ∣ A a - A (a + 1) := by
        have := Int.dvd_neg.mpr h1
        rwa [show -(A (a + 1) - A a) = A a - A (a + 1) by omega] at this
      exact anchor_of_top (hok.top_row (h.len a (by omega)).1) h1' (by omega) (by omega) hok.2.2
        hsup
    -- the anchor for the runs up to the run `a`, given by the bottom of the run `a + 1`
    have botAnchor : ∀ a, a + 1 < k → RunOK T A L y₀ B₀ (a + 1) →
        (∀ x, A a ≤ x → x < A a + m * r → D (x, ord s y₀ L (a + 1))) →
        Anchor T (A a) (ord s y₀ L (a + 1)) (pval s B₀ A L (a + 1)) := by
      intro a ha hok hsup
      obtain ⟨h1, h2, h3, h4⟩ := h.step a ha
      exact anchor_of_bottom (hok.bottom_row (h.len (a + 1) ha).1) h1 (by omega) (by omega)
        hok.2.1 hsup
    -- combining a prefix and a suffix
    have combine : ∀ a, a + 1 ≤ k → (∀ i, i < a + 1 → RunOK T A L y₀ B₀ i) →
        (∀ i, i < k - (a + 1) → RunOK T (fun i => A (i + (a + 1))) (fun i => L (i + (a + 1)))
          (ord s y₀ L (a + 1)) (pval s B₀ A L (a + 1)) i) → RunOK T A L y₀ B₀ i := by
      intro a ha hpre hsuf
      by_cases hia : i < a + 1
      · exact hpre i hia
      · have := runOK_shift (a + 1) (i - (a + 1)) (hsuf (i - (a + 1)) (by omega))
        rwa [Nat.sub_add_cancel (by omega)] at this
    by_cases hU : ∃ a, a + 1 < k ∧
        ∃ x, A a ≤ x ∧ x < A a + m * r ∧ ¬ D (x, ord s y₀ L (a + 1))
    · -- a missing cell above the line after the run `a`: the prefix first
      obtain ⟨a, ha, hx⟩ := hU
      have hpre := ih (a + 1) (by omega) A L y₀ B₀
        (h.prefix (a + 1) (by omega) (fun _ => by
          rw [Nat.add_sub_cancel]; exact h.turnU a ha hx))
      have hbot : Anchor T (A (a + 1)) (ord s y₀ L (a + 1)) (pval s B₀ A L (a + 1)) := by
        by_cases hD : ∃ x, A (a + 1) ≤ x ∧ x < A (a + 1) + m * r ∧
            ¬ D (x, ord s y₀ L (a + 1) - 1)
        · exact h.turnD a ha hD
        · exact topAnchor a ha (hpre a (by omega)) (fun x h1 h2 =>
            Classical.byContradiction fun h3 => hD ⟨x, h1, h2, h3⟩)
      exact combine a (by omega) hpre (ih (k - (a + 1)) (by omega) _ _ _ _
        (h.suffix (a + 1) ha hbot))
    by_cases hD : ∃ a, a + 1 < k ∧
        ∃ x, A (a + 1) ≤ x ∧ x < A (a + 1) + m * r ∧ ¬ D (x, ord s y₀ L (a + 1) - 1)
    · -- a missing cell below the line before the run `a + 1`: the suffix first
      obtain ⟨a, ha, hx⟩ := hD
      have hsuf := ih (k - (a + 1)) (by omega) _ _ _ _ (h.suffix (a + 1) ha (h.turnD a ha hx))
      have hok1 : RunOK T A L y₀ B₀ (a + 1) := by
        have := runOK_shift (a + 1) 0 (hsuf 0 (by omega))
        rwa [Nat.zero_add] at this
      have htop : Anchor T (A a) (ord s y₀ L (a + 1)) (pval s B₀ A L (a + 1)) :=
        botAnchor a ha hok1 (fun x h1 h2 => Classical.byContradiction fun h3 =>
          hU ⟨a, ha, x, h1, h2, h3⟩)
      have hpre := ih (a + 1) (by omega) A L y₀ B₀
        (h.prefix (a + 1) (by omega) (fun _ => by rw [Nat.add_sub_cancel]; exact htop))
      exact combine a (by omega) hpre hsuf
    -- both rows are complete at every turn
    have hk : 0 < k := by omega
    have htwo : ∀ a, a + 1 < k → ∀ x, min (A a) (A (a + 1)) ≤ x →
        x < max (A a) (A (a + 1)) + m * r →
        D (x, ord s y₀ L (a + 1)) ∧ D (x, ord s y₀ L (a + 1) - 1) := by
      intro a ha x h1 h2
      have hLa := (h.len a (by omega)).1
      have hLa1 := (h.len (a + 1) ha).1
      have hsL : (s : Int) ≤ s * L (a + 1) := by
        have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ L (a + 1) by omega)
          (show (0 : Int) ≤ s by omega)
        rwa [Int.mul_one] at this
      have hsLa : (s : Int) ≤ s * L a := by
        have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ L a by omega)
          (show (0 : Int) ≤ s by omega)
        rwa [Int.mul_one] at this
      have hst := h.step a ha
      constructor
      · by_cases hx : A (a + 1) ≤ x ∧ x < A (a + 1) + m * r
        · exact h.cells (a + 1) ha x _ hx.1 hx.2 (Int.le_refl _)
            (by rw [ord_succ s y₀ L (a + 1)]; omega)
        · apply Classical.byContradiction
          intro h3
          exact hU ⟨a, ha, x, by omega, by omega, h3⟩
      · by_cases hx : A a ≤ x ∧ x < A a + m * r
        · exact h.cells a (by omega) x _ hx.1 hx.2 (by rw [ord_succ s y₀ L a]; omega) (by omega)
        · apply Classical.byContradiction
          intro h3
          exact hD ⟨a, ha, x, by omega, by omega, h3⟩
    obtain ⟨j, hj, hall, hv1, hv2⟩ := T.two_row_case hgp hk (h.len) (h.step) (h.cells)
      ((h.bot hk).toP hm hn hr hs) ((h.top hk).toP hm hn hr hs) htwo
    have hokj : RunOK T A L y₀ B₀ j := ⟨hall, hv1, hv2⟩
    -- the runs before the run `j`
    have hpre : ∀ i, i < j → RunOK T A L y₀ B₀ i := by
      by_cases hj0 : j = 0
      · intro i hi; omega
      · obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
        have htop : Anchor T (A a) (ord s y₀ L (a + 1)) (pval s B₀ A L (a + 1)) :=
          botAnchor a hj hokj (fun x h1 h2 => (htwo a hj x (by omega) (by omega)).1)
        exact ih (a + 1) (by omega) A L y₀ B₀
          (h.prefix (a + 1) (by omega) (fun _ => by rw [Nat.add_sub_cancel]; exact htop))
    -- the runs after the run `j`
    by_cases hjk : j + 1 < k
    · have hbot : Anchor T (A (j + 1)) (ord s y₀ L (j + 1)) (pval s B₀ A L (j + 1)) :=
        topAnchor j hjk hokj (fun x h1 h2 => (htwo j hjk x (by omega) (by omega)).2)
      exact combine j (by omega) (fun i hi => by
          by_cases e : i = j
          · rw [e]; exact hokj
          · exact hpre i (by omega))
        (ih (k - (j + 1)) (by omega) _ _ _ _ (h.suffix (j + 1) hjk hbot))
    · by_cases e : i = j
      · rw [e]; exact hokj
      · exact hpre i (by omega)

/-- In the conclusion of the extraction lemma, the prescribed values hold at every point of the
bottom and of the top of the run. -/
theorem runOK_interfaces {A : Nat → Int} {L : Nat → Nat} {y₀ : Int} {B₀ : FP r n} {i : Nat}
    (hr : 0 < r) (hs : 0 < s) (h : RunOK T A L y₀ B₀ i) (hL : 0 < L i) :
    ∀ x, A i ≤ x → x ≤ A i + m * r →
      T.norm₂ x (ord s y₀ L i) = pval s B₀ A L i ∧
      T.norm₂ x (ord s y₀ L (i + 1)) = pval s B₀ A L (i + 1) := by
  have hb := h.bottom_row hL
  have ht := h.top_row hL
  have hb' := T.norm₂_run_bottom hs hb
  have ht' := T.norm₂_run_top hs ht
  have hord : ord s y₀ L (i + 1) - s + s = ord s y₀ L (i + 1) := by omega
  rw [hord] at ht'
  intro x h1 h2
  by_cases hx : x = A i + m * r
  · have e : A i + (r : Int) * (m : Nat) = x := by rw [hx, Int.mul_comm]
    have b1 := hb' m (Nat.le_refl _)
    have b2 := ht' m (Nat.le_refl _)
    rw [e] at b1 b2
    exact ⟨b1.trans h.2.1, b2.trans h.2.2⟩
  · obtain ⟨c, hc, hc1, hc2⟩ := exists_block (m := m) hr h1 (by omega)
    have e1 := T.norm₂_bottom (hb c hc) hs (x := x) hc1 (by omega)
    have e2 := T.norm₂_top (ht c hc) hs (x := x) hc1 (by omega)
    rw [hord] at e2
    exact ⟨e1.trans ((hb' c (by omega)).trans h.2.1), e2.trans ((ht' c (by omega)).trans h.2.2)⟩

end GTiling

end Tiling.Rect2
