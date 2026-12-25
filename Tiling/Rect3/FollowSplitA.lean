module

public import Tiling.Rect3.FollowJoin
import Lean.Elab.Tactic.Omega

/-!
# The rows around a split line, and counting left of the split

Let `t` be the split line of a step `i` that removes `d ≥ 1` stored bits and is not the last
step, let `x0 = lbX P i` and `x1 = x0 + 808 d - 98`.

* The lower branches of the earlier steps have ended above row `t - 1`
  (`lowerBot_lt_split`), so in the rows `t - 1` and `t` the region has no cell left of `x0`; in
  row `t - 1` the main interval begins at `x0`, and in row `t` the lower branch of step `i`
  occupies `[x0, x1)`, the bridge slot `[x1, x1 + 98)` lies outside the region, and the main
  interval begins at `x1 + 98` (`split_rows`, `split_cells`).
* Left of a block of line `t`, if the region does not change there, the rows `t - 1` and `t`
  have equally many rectangles of each kind (`left_count`): every block there is a run whose
  rectangles of row `t - 1` are at most one of each kind, so by the lemma on widths the same
  rectangles begin as end (`nochange_block`), and the rectangles that cross `t` are counted in
  both rows (`cntAt_sep`). The proof is an induction over the separators
  (`sep_induction_pred`).
* In row `t - 1`, the bridge after the last removed stored bit is the stack of `B`'s of rank
  `7 d - 1` (`split_rank`), and it ends on `t` (`split_bridge_last`).
-/

@[expose] public section

namespace Tiling.Rect3

open Tiling

/-! ## Lower branches around a split line -/

/-- The lower branch of a step has ended in the row above the split line of every step with a
larger number. -/
theorem lowerBot_lt_split {P : Plan} {i i' e q : Nat} (hlt : i' < i) (he : e < remAt P i')
    (hq : q < 8) : lowerBot P i' e q < splitLine P i - 1 := by
  have hb := base_lt P hlt
  have hL1 := Lb_succ P i'
  have hL2 := Lb_mono P (show i' + 1 ≤ i + 1 by omega)
  have hs := slot_bounds q hq
  rw [lowerBot_eq]
  unfold splitLine
  omega

/-- In the row above a split line and on it, a cell of a lower branch belongs to the lower
branch of the step of the split line, and lies on the split line. -/
theorem lower_at_split {P : Plan} {i : Nat} {x y : Int} (h : lowerBranch P (x, y))
    (hy : y = splitLine P i - 1 ∨ y = splitLine P i) :
    y = splitLine P i ∧ lbX P i ≤ x ∧ x < lbX P i + 808 * remAt P i - 98 := by
  obtain ⟨i', e, q, hi', he, hq, h6, hx1, hx2, hy1, hy2⟩ := h
  obtain ⟨f1, f2, -, -, -⟩ := lower_facts (x := x) (y := y) hi' he hq h6 hx1 hx2 hy1 hy2
  have hy1' : splitLine P i' ≤ y := hy1
  have hy2' : y < lowerBot P i' e q := hy2
  clear hx1 hx2 hy1 hy2 h6
  have hii : i' = i := by
    rcases Nat.lt_trichotomy i' i with hlt | heq | hgt
    · have := lowerBot_lt_split (P := P) hlt he hq
      clear f1 f2 hy1'
      omega
    · exact heq
    · have := splitLine_lt P hgt
      clear f1 f2 hy2'
      omega
  subst hii
  refine ⟨?_, f1, f2⟩
  clear f1 f2 hy2'
  omega

theorem Rrow_le_nBits (P : Plan) (y : Int) : Rrow P y ≤ nBits P := by
  unfold Rrow nBits
  apply Rb_mono
  have := List.countP_le_length (p := fun i => decide (joinLine P i ≤ y))
    (l := List.range P.length)
  rw [List.length_range] at this
  exact this

/-- A stack of `B`'s whose stored bits lie in the main part of row `y` is present. -/
theorem present_b_main {P : Plan} (hP : Valid P) {y : Int} {m : Nat} (h1 : 7 * Lrow P y ≤ m)
    (h2 : m + 2 ≤ 7 * Rrow P y) : Present P (.b m) y := by
  have hRn := Rrow_le_nBits P y
  apply isMain_present hP (S := .b m) (by show m + 1 < 7 * nBits P; omega)
  show Lrow P y ≤ m / 7 ∧ m / 7 + (if m % 7 = 6 then 1 else 0) < Rrow P y
  refine ⟨by omega, ?_⟩
  split <;> omega

/-- The row above the split line of a step that is not the last step, and the split line
itself, lie in the rows of the main part. -/
theorem split_lines {P : Plan} (hP : Valid P) {i : Nat} (hi : i + 1 < P.length) {t : Int}
    (ht : splitLine P i = t) : joinLine P 0 ≤ t - 1 ∧ t < splitLine P (P.length - 1) := by
  have h1 := joinLine_zero_lt P hP
  have h2 := splitLine_le P (Nat.zero_le i)
  have h3 := splitLine_lt P (show i < P.length - 1 by omega)
  omega

/-- The stored bit after the bits that a step removes was joined to the main part above the
split line of the step. -/
theorem split_next_joined {P : Plan} (hP : Valid P) {i : Nat} (hi : i + 1 < P.length) {t : Int}
    (ht : splitLine P i = t) : Lb P (i + 1) < Rrow P (t - 1) := by
  have hpos := hP.pos i hi
  have hRn : Rb P (i + 1) ≤ nBits P := Rb_mono P (by omega)
  have hj : Lb P (i + 1) < nBits P := by omega
  rw [lt_Rrow_iff P hj]
  obtain ⟨_, c2, _⟩ := creator_spec P hj
  have hci : creator P (Lb P (i + 1)) ≤ i := by
    apply Nat.le_of_not_lt
    intro h
    have := Rb_mono P (show i + 1 ≤ creator P (Lb P (i + 1)) by omega)
    clear hRn hj
    omega
  have hb := base_mono P hci
  unfold joinLine
  unfold splitLine at ht
  clear hRn hj hpos
  omega

/-- The rows around the split line of a step `i` that is not the last step. -/
theorem split_rows {P : Plan} (hP : Valid P) {i : Nat} (hi : i + 1 < P.length) {t : Int}
    (ht : splitLine P i = t) :
    Lrow P (t - 1) = Lb P i ∧ mainL P (t - 1) = lbX P i ∧
      mainL P t = lbX P i + 808 * remAt P i ∧ joinLine P 0 ≤ t - 1 ∧
      t < splitLine P (P.length - 1) ∧ Lb P (i + 1) < Rrow P (t - 1) := by
  have hi0 : i < P.length := by omega
  have e1 : splitLine P i - 1 ≤ t - 1 := by omega
  have e2 : t - 1 ≤ splitLine P i := by omega
  have e3 : splitLine P i - 1 ≤ t := by omega
  have e4 : t ≤ splitLine P i := by omega
  obtain ⟨j0, jl⟩ := split_lines hP hi ht
  have hn := split_next_joined hP hi ht
  have hL0 : Lrow P (t - 1) = Lb P i := split_Lrow hi0 ht
  have hL1 : Lrow P t = Lb P (i + 1) := Lrow_split P hi0 (Int.le_of_eq ht) (fun _ => by
      rw [← ht]
      exact splitLine_lt P (Nat.lt_succ_self i))
  have hI0 : nIn P (t - 1) = nPlus P i := nIn_split P i e1 e2
  have hI1 : nIn P t = nPlus P i := nIn_split P i e3 e4
  refine ⟨hL0, ?_, ?_, j0, jl, hn⟩
  · unfold mainL lbX
    rw [hL0, hI0]
  · unfold mainL lbX
    rw [hL1, hI1, xi_succ_eq']

/-- The cells of the rows `t - 1` and `t` around the split line `t` of a step `i`. -/
theorem split_cells {P : Plan} (hP : Valid P) {i : Nat} (hi : i + 1 < P.length) {t : Int}
    (ht : splitLine P i = t) (x : Int) :
    (x < lbX P i → ¬ region P (x, t - 1) ∧ ¬ region P (x, t)) ∧
    (lbX P i ≤ x → x < mainR P (t - 1) → region P (x, t - 1)) ∧
    (lbX P i ≤ x → x < lbX P i + 808 * remAt P i - 98 → region P (x, t)) ∧
    (lbX P i + 808 * remAt P i - 98 ≤ x → x < lbX P i + 808 * remAt P i → ¬ region P (x, t)) ∧
    (lbX P i + 808 * remAt P i ≤ x → x < mainR P t → region P (x, t)) := by
  obtain ⟨-, hm0, hm1, j0, jl, -⟩ := split_rows hP hi ht
  have hlr0 := mainL_lt_mainR hP j0 (by omega)
  have hlr1 := mainL_lt_mainR hP (show joinLine P 0 ≤ t by omega) jl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hx
    constructor
    · intro h
      rcases zone h with ⟨hl, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1⟩
      · have := lower_at_split hl (Or.inl (by rw [ht]))
        omega
      · omega
      · omega
    · intro h
      rcases zone h with ⟨hl, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1⟩
      · have := lower_at_split hl (Or.inr ht.symm)
        omega
      · omega
      · omega
  · intro h1 h2
    exact region_of_main j0 (by omega) (by omega) h2
  · intro h1 h2
    have := lower_full (P := P) (i := i) (by omega) h1 h2
    rw [ht] at this
    exact Or.inr (Or.inr this)
  · intro h1 h2 h
    rcases zone h with ⟨hl, _⟩ | ⟨_, h3, _⟩ | ⟨_, h3⟩
    · have := lower_at_split hl (Or.inr ht.symm)
      omega
    · omega
    · omega
  · intro h1 h2
    exact region_of_main (by omega) jl (by omega) h2

/-- On a line that is not the exit line of a signal, the main interval does not lose columns on
the right. -/
theorem mainR_le_of_even {P : Plan} {t : Int} (ht : t % 2 = 0) : mainR P (t - 1) ≤ mainR P t := by
  rcases mainR_cases P t with h | ⟨k, -, hk, -, -⟩ | ⟨i, -, -, hR0, hR1, hO1, hO0⟩
  · omega
  · have := (entry_exit_odd (sigAt P k)).2
    omega
  · unfold mainR
    rw [hR0, hR1, hO1, hO0, xi_succ_eq]
    omega

/-! ## The bridge that is split off -/

/-- The bridge after the last stored bit that a step removes ends on the split line of the
step. -/
theorem split_bridge_last {P : Plan} (hP : Valid P) {i : Nat} (hi : i + 1 < P.length)
    (hrem : Lb P i < Lb P (i + 1)) :
    (Stk.b (7 * (Lb P (i + 1) - 1) + 6)).Valid P ∧
      last P (.b (7 * (Lb P (i + 1) - 1) + 6)) = splitLine P i := by
  have hpos := hP.pos i hi
  have hRn : Rb P (i + 1) ≤ nBits P := Rb_mono P (by omega)
  have hj : Lb P (i + 1) < nBits P := by omega
  have hr : remover P (Lb P (i + 1) - 1) = i :=
    remover_eq P (by omega) (by omega) (by omega)
  have hr' : remover P (Lb P (i + 1)) ≠ i := by
    intro h
    have := remover_spec P hP hj
    rw [h] at this
    omega
  refine ⟨show 7 * (Lb P (i + 1) - 1) + 6 + 1 < 7 * nBits P by omega, ?_⟩
  show lastB P (7 * (Lb P (i + 1) - 1) + 6) = splitLine P i
  unfold lastB
  rw [show (7 * (Lb P (i + 1) - 1) + 6) / 7 = Lb P (i + 1) - 1 by omega,
    show (7 * (Lb P (i + 1) - 1) + 6) % 7 = 6 by omega,
    show Lb P (i + 1) - 1 + 1 = Lb P (i + 1) by omega, hr, ite_eq_left ⟨rfl, hr'⟩]

/-- A stack of `B`'s of a stored bit before the bits that step `i` removes has ended above the
split line of step `i`. -/
theorem lastB_lt_split {P : Plan} (hP : Valid P) {i n : Nat} (hi : i < P.length)
    (hn : n / 7 < Lb P i) : last P (.b n) < splitLine P i := by
  have hLn : Lb P i ≤ nBits P := by
    unfold nBits
    rw [← hP.fin]
    exact Lb_mono P (Nat.le_of_lt hi)
  have hjn : n / 7 < nBits P := by omega
  obtain ⟨r1, r2, r3⟩ := remover_spec P hP hjn
  have hri : remover P (n / 7) < i := by
    apply Nat.lt_of_not_ge
    intro h
    have := Lb_mono P h
    omega
  show lastB P n < splitLine P i
  by_cases hc : n % 7 = 6 ∧ remover P (n / 7 + 1) ≠ remover P (n / 7)
  · unfold lastB
    rw [ite_eq_left hc]
    exact splitLine_lt P hri
  · rw [lastB_eq P hP hjn hc]
    have hb := base_lt P hri
    have hd := dq_le_1350 (n % 7)
    have hL1 := Lb_mono P (show remover P (n / 7) + 1 ≤ i by omega)
    have hL2 := Lb_mono P (show i ≤ i + 1 by omega)
    unfold splitLine
    omega

/-- The number of elements of `List.range N` in an interval. -/
theorem countP_range_interval (N lo hi : Nat) (h1 : lo ≤ hi) (h2 : hi ≤ N) :
    (List.range N).countP (fun n => decide (lo ≤ n ∧ n < hi)) = hi - lo := by
  have e := countP_or (List.range N) (fun n => n < hi) (fun n => n < lo)
    (fun n => lo ≤ n ∧ n < hi) (fun n => by omega) (fun n => by omega)
  have ehi : (List.range N).countP (fun n => decide (n < hi)) = hi :=
    countP_range_nat _ N hi h2 (fun j hj => by simp [hj]) (fun j hj _ => by simp; omega)
  have elo : (List.range N).countP (fun n => decide (n < lo)) = lo :=
    countP_range_nat _ N lo (by omega) (fun j hj => by simp [hj]) (fun j hj _ => by simp; omega)
  omega

/-- **The rank of the bridge that is split off.** In the row above the split line of a step
`i` that removes `d` stored bits, the bridge after the last of them is the stack of `B`'s of
rank `7 d - 1`. -/
theorem split_rank {P : Plan} (hP : Valid P) {i : Nat} (hi : i + 1 < P.length)
    (hrem : Lb P i < Lb P (i + 1)) {t : Int} (ht : splitLine P i = t) :
    (expK P (t - 1) .b)[7 * remAt P i - 1]? = some (.b (7 * (Lb P (i + 1) - 1) + 6)) := by
  obtain ⟨hL0, -, -, -, -, hLR⟩ := split_rows hP hi ht
  have hL1 := Lb_succ P i
  have hG : Present P (.b (7 * (Lb P (i + 1) - 1) + 6)) (t - 1) :=
    present_b_main hP (by omega) (by omega)
  have hmem : Stk.b (7 * (Lb P (i + 1) - 1) + 6) ∈ expK P (t - 1) .b := mem_expK.mpr ⟨rfl, hG⟩
  have hget := get_count (expK_sorted P (t - 1) .b) hmem
  have hRn : Rrow P (t - 1) ≤ nBits P := Rrow_le_nBits P (t - 1)
  have hcount : (expK P (t - 1) .b).countP
      (fun S' => decide (StkLt S' (.b (7 * (Lb P (i + 1) - 1) + 6)))) = 7 * remAt P i - 1 := by
    unfold expK allStk
    rw [List.countP_filter, List.countP_map]
    rw [show 7 * remAt P i - 1 = (7 * (Lb P (i + 1) - 1) + 6) - 7 * Lb P i by omega,
      ← countP_range_interval (7 * nBits P - 1) (7 * Lb P i) (7 * (Lb P (i + 1) - 1) + 6)
        (by omega) (by omega)]
    apply List.countP_congr
    intro n hn
    rw [List.mem_range] at hn
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h1' : n < 7 * (Lb P (i + 1) - 1) + 6 := h1
      refine ⟨?_, h1'⟩
      apply Classical.byContradiction
      intro hlt
      have := lastB_lt_split hP (i := i) (n := n) (by omega) (by omega)
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨show n < 7 * (Lb P (i + 1) - 1) + 6 from h2, ?_⟩
      have hp := present_b_main hP (y := t - 1) (m := n) (by omega) (by omega)
      exact ⟨hp.2.1, hp.2.2⟩
  rw [hcount] at hget
  exact hget

/-! ## Counting left of a block -/

/-- The rectangles of a row that begin on one column. -/
theorem cntBetween_succ (L : List PRect) (y : Int) (K : Kd) (X : Int) :
    cntBetween L y K X (X + 1) = cntAt L y K X := by
  unfold cntBetween cntAt
  apply List.countP_congr
  intro r _
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by omega, by omega⟩

/-- The rectangles of the rows `t - 1` and `t` that begin on a separator of line `t` are the
rectangles that cross `t` there. -/
theorem cntAt_sep {P : Plan} {L : List PRect} (T : Tiles (region P) L) {t X : Int}
    (hX : Sep P L t X) (K : Kd) : cntAt L t K X = cntAt L (t - 1) K X := by
  unfold cntAt
  apply List.countP_congr
  intro r hr
  simp only [decide_eq_true_eq]
  have hw := T.width_pos hr
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(sep_cover_cross T hX (Or.inr rfl) hr h1 (by omega) (by omega)).1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(sep_cover_cross T hX (Or.inl rfl) hr h1 (by omega) (by omega)).2, h2, h3⟩

/-- **Induction over the separators** for a predicate on columns. -/
theorem sep_induction_pred {P : Plan} {L : List PRect} {t : Int} (Q : Int → Prop) (X0 : Int)
    (hX0 : Sep P L t X0) (h0 : Q X0)
    (hstep : ∀ X' X, Sep P L t X' → Sep P L t X → X0 ≤ X' → X' < X →
      (∀ z, X' < z → z < X → ¬ Sep P L t z) → Q X' → Q X) :
    ∀ X, Sep P L t X → X0 ≤ X → Q X := by
  intro X hX hle
  obtain ⟨n, hn⟩ : ∃ n : Nat, X = X0 + n := ⟨(X - X0).toNat, by omega⟩
  induction n using Nat.strongRecOn generalizing X with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with hz | hpos
    · subst hz
      have : X = X0 := by omega
      subst this
      exact h0
    · obtain ⟨X', h1, h2, h3, h4⟩ := exists_greatest (Sep P L t) X0 (n - 1) (X - 1) (by omega)
        (by omega) hX0
      have hq := ih (X' - X0).toNat (by omega) X' h3 h1 (by omega)
      exact hstep X' X h3 hX h1 (by omega) (fun z hz1 hz2 => h4 z hz1 (by omega)) hq

/-- **Blocks without change.** In a block of line `t` whose cells lie in the region in both rows
`t - 1` and `t`, as many rectangles of each kind begin as end. -/
theorem nochange_block {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {a b : Int} (hb : IsBlock P L t a b)
    (hreg : ∀ z, a < z → z < b → region P (z, t - 1) ∧ region P (z, t)) (K : Kd) :
    cntBetween L t K (a + 1) b = cntBetween L (t - 1) K (a + 1) b := by
  obtain ⟨hone, hwid⟩ := run_block hP T D I hb (o1 := a + 1) (o2 := a + 1)
    ⟨Int.le_refl _, Int.le_refl _, by have := hb.2.2.1; omega⟩
    (fun z h1 h2 => (hreg z h1 h2).1)
    (fun z h1 h2 => ⟨fun _ h => by omega, fun _ => (hreg z h1 h2).2⟩)
  unfold wsum at hwid
  have hw := widths_one (cntBetween L (t - 1) .a (a + 1) b) (cntBetween L (t - 1) .b (a + 1) b)
    (cntBetween L (t - 1) .c (a + 1) b) (cntBetween L t .a (a + 1) b)
    (cntBetween L t .b (a + 1) b) (cntBetween L t .c (a + 1) b) (by omega) (hone .a) (hone .b)
    (hone .c)
  cases K
  · exact hw.1
  · exact hw.2.1
  · exact hw.2.2

/-- **Counting left of a block.** If no rectangle of the rows `t - 1` and `t` begins left of
`x0`, the column `x0 - 1` is a separator, and the region contains the cells of both rows from
`x0` to a separator `a`, then the rows `t - 1` and `t` have equally many rectangles of each kind
that begin left of `a + 1`. -/
theorem left_count {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {x0 a : Int} (hX0 : Sep P L t (x0 - 1))
    (hnone : ∀ r ∈ L, ∀ y, (y = t - 1 ∨ y = t) → r.Covers y → x0 ≤ r.x)
    (hreg : ∀ z, x0 ≤ z → z ≤ a → region P (z, t - 1) ∧ region P (z, t))
    (ha : Sep P L t a) (hxa : x0 - 1 ≤ a) (K : Kd) :
    cntLeft L t K (a + 1) = cntLeft L (t - 1) K (a + 1) := by
  have hmain := sep_induction_pred (P := P) (L := L) (t := t)
    (fun X => X ≤ a → ∀ K, cntLeft L t K X = cntLeft L (t - 1) K X) (x0 - 1) hX0
    (by
      intro _ K
      have z1 : cntLeft L t K (x0 - 1) = 0 := by
        unfold cntLeft
        rw [List.countP_eq_zero]
        intro r hr h
        simp only [decide_eq_true_eq] at h
        have := hnone r hr t (Or.inr rfl) h.1
        omega
      have z2 : cntLeft L (t - 1) K (x0 - 1) = 0 := by
        unfold cntLeft
        rw [List.countP_eq_zero]
        intro r hr h
        simp only [decide_eq_true_eq] at h
        have := hnone r hr (t - 1) (Or.inl rfl) h.1
        omega
      omega)
    (by
      intro X' X hX' hX h0 hlt hno hq hXa K
      have hq' := hq (by omega) K
      rw [cntLeft_add L t K (Int.le_of_lt hlt), cntLeft_add L (t - 1) K (Int.le_of_lt hlt),
        cntBetween_split L t K (show X' ≤ X' + 1 by omega) (show X' + 1 ≤ X by omega),
        cntBetween_split L (t - 1) K (show X' ≤ X' + 1 by omega) (show X' + 1 ≤ X by omega),
        cntBetween_succ, cntBetween_succ, cntAt_sep T hX' K, hq']
      rcases Int.lt_or_le (X' + 1) X with h1 | h1
      · rw [nochange_block hP T D I ⟨hX', hX, hlt, hno⟩
          (fun z hz1 hz2 => hreg z (by omega) (by omega)) K]
      · have : X = X' + 1 := by omega
        subst this
        rw [cntBetween_empty, cntBetween_empty])
  have h := hmain a ha hxa (Int.le_refl _) K
  rw [cntLeft_succ, cntLeft_succ, cntAt_sep T ha K, h]

end Tiling.Rect3
