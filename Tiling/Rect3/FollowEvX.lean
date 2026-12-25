module

public import Tiling.Rect3.FollowEvB3
public import Tiling.Rect3.FollowRun2
import Lean.Elab.Tactic.Omega

/-!
# The balance on the exit line of a signal

On the exit line `t` of a signal `k`, the left end of the main part stays and its right end moves
left by `97`; the column left of the main part and the column of its old right end are outside
the region in the rows `t - 1` and `t` (`exit_cells`). The block of the exit is a run that loses
`97` cells, so exactly one rectangle `A` ends in it without a rectangle `A` beginning. The
rectangle of `k` in row `t - 1` is the rightmost rectangle `A` of that row, so it lies in the
block and is that rectangle (`ev_exit`).
-/

@[expose] public section

namespace Tiling.Rect3

open Tiling

/-- Every signal has a level of at least `base P 0 + 45`. -/
theorem sig_level_ge {P : Plan} {s : Signal} (hs : s ∈ signals P) : base P 0 + 45 ≤ s.level := by
  rcases sig_cases' hs with ⟨k, e, -, he, rfl⟩ | ⟨i, -, a1, -, -, -, -⟩
  · have := (guard_level_bounds P k e he).1
    have := base_mono P (Nat.zero_le k)
    omega
  · have := base_mono P (Nat.zero_le i)
    omega

/-- A cell of the main interval of a row of the main part lies in the region. -/
theorem region_of_main {P : Plan} {x y : Int} (h1 : joinLine P 0 ≤ y)
    (h2 : y < splitLine P (P.length - 1)) (h3 : mainL P y ≤ x) (h4 : x < mainR P y) :
    region P (x, y) :=
  Or.inl ⟨h1, h2, h3, h4⟩

/-- The rows around the exit line of a signal. -/
theorem exit_rows {P : Plan} (hP : Valid P) {k : Nat} (hk : k < nSigs P) {t : Int}
    (ht : (sigAt P k).exit = t) :
    nOut P (t - 1) = k ∧ mainR P t + 97 = mainR P (t - 1) ∧ mainL P t = mainL P (t - 1) ∧
      joinLine P 0 ≤ t - 1 ∧ t < splitLine P (P.length - 1) := by
  have hs := sigAt_mem P hk
  have hn := nOut_exit P (sigAt_get P hk)
  rw [ht] at hn
  have hodd := (entry_exit_odd (sigAt P k)).2
  have hR : Rrow P t = Rrow P (t - 1) := by
    apply Rrow_stable
    intro i _ h
    have := (join_split_even P i).1
    omega
  have hL : Lrow P t = Lrow P (t - 1) := by
    apply Lrow_stable
    intro i _ h
    have := (join_split_even P i).2
    omega
  have hI : nIn P t = nIn P (t - 1) := by
    apply nIn_stable
    intro s _ h
    rw [← ht] at h
    unfold Signal.entry Signal.exit at h
    omega
  refine ⟨hn.1, ?_, ?_, ?_, ?_⟩
  · unfold mainR xi
    rw [hR, hn.1, hn.2]
    push_cast
    omega
  · unfold mainL
    rw [hL, hI]
  · have := join_lt_exit hs 0 (sig_level_ge hs)
    omega
  · have := exit_lt_last_split hP hs
    omega

/-- The cells of the rows `t - 1` and `t` from the column left of the main part to the old right
end of the main part, on the exit line `t` of a signal. -/
theorem exit_cells {P : Plan} (hP : Valid P) {k : Nat} (hk : k < nSigs P) {t : Int}
    (ht : (sigAt P k).exit = t) {x : Int} (hx1 : mainL P t - 1 ≤ x)
    (hx2 : x ≤ mainR P (t - 1)) :
    (region P (x, t - 1) ↔ mainL P t ≤ x ∧ x < mainR P (t - 1)) ∧
    (region P (x, t) ↔ mainL P t ≤ x ∧ x < mainR P t) := by
  obtain ⟨_, hR, hL, j0, jl⟩ := exit_rows hP hk ht
  constructor
  · constructor
    · intro h
      rcases zone h with ⟨_, h1⟩ | ⟨_, h1, h2⟩ | ⟨_, h1⟩ <;> omega
    · intro h
      exact region_of_main j0 (by omega) (by omega) h.2
  · constructor
    · intro h
      rcases zone h with ⟨_, h1⟩ | ⟨_, h1, h2⟩ | ⟨hu, h1⟩
      · omega
      · omega
      · obtain ⟨i, e, q, hi, he, hq, h6, hx1', hx2', hy1, hy2⟩ := hu
        have hf := upper_facts (x := x) (y := t) hi he hq h6 hx1' hx2' hy1 hy2
        have hodd := (entry_exit_odd (sigAt P k)).2
        have htop := upperTop_zero P i
        have hf5 := hf.2.2.2.2
        have hne : upperTop P i 0 0 ≠ t := by
          intro h'
          rw [htop] at h'
          omega
        have := upper_rows hi (y := t - 1) (by omega) (by omega)
        omega
    · intro h
      exact region_of_main (by omega) jl h.1 h.2

/-- A rectangle of row `t - 1` whose stack ends on line `t` belongs to a signal that leaves, to
the stack of a slot of a lower branch that ends there (and then it lies left of the main part),
or to the bridge that is split off. -/
theorem stop_cases {P : Plan} (hP : Valid P) {L : List PRect} {t : Int} (I : Inv P L (t - 1))
    {r : PRect} (hr : r ∈ L) (hc : r.Covers (t - 1)) (hl : last P (labOf P L r) = t) :
    (∃ k, labOf P L r = .a k ∧ k < nSigs P ∧ (sigAt P k).exit = t) ∨
    (∃ i e q, LSlot P i e q ∧ labOf P L r = slotStk (Lb P i + e) q ∧ lowerBot P i e q = t ∧
      r.x + r.w < mainL P (t - 1)) ∨
    (∃ i, i + 1 < P.length ∧ Lb P i < Lb P (i + 1) ∧
      labOf P L r = .b (7 * (Lb P (i + 1) - 1) + 6) ∧ splitLine P i = t) := by
  have hp := (I.row.rank r hr hc).present
  rcases last_cases hP hp.1 hl with h | ⟨i, e, q, hs, hS, hb⟩ | h
  · exact Or.inl h
  · right; left
    refine ⟨i, e, q, hs, hS, hb, ?_⟩
    apply (I.loc r hr hc).2.2
    have hq := hs.2.2.1
    refine ⟨?_, hp, ?_⟩
    · rw [hS]; unfold slotStk; split <;> simp [Stk.kind]
    · rw [hS]
      have hrm := (remover_of_lslot hP hs).2.1
      have hlow : lowBit (slotStk (Lb P i + e) q) = Lb P i + e := by
        unfold slotStk; split <;> simp only [lowBit] <;> omega
      rw [hlow, hrm]
      have hb8 := slot_bounds q hq
      have hL1 := Lb_succ P i
      have hr3 := remAt_le P i
      rw [lowerBot_eq] at hb
      unfold splitLine
      omega
  · exact Or.inr (Or.inr h)

/-- **The balance on the exit line of a signal**, and the rectangle of the signal in the row
above the line lies in the block of the exit. -/
theorem ev_exit {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {k : Nat} (hk : k < nSigs P)
    (ht : (sigAt P k).exit = t) {a b z : Int} (hb : IsBlock P L t a b) (hz : a < z ∧ z < b)
    (hz1 : mainR P t ≤ z) (hz2 : z < mainR P t + 97) :
    Balanced P L (home P) t a b ∧
      ∀ r ∈ L, r.Covers (t - 1) → labOf P L r = .a k → a < r.x ∧ r.x < b := by
  obtain ⟨hO, hR, hL, j0, jl⟩ := exit_rows hP hk ht
  have hm2 := mainL_lt_mainR hP (show joinLine P 0 ≤ t by omega) jl
  have hodd := (entry_exit_odd (sigAt P k)).2
  have hc : ∀ x, mainL P t - 1 ≤ x → x ≤ mainR P (t - 1) →
      (region P (x, t - 1) ↔ mainL P t ≤ x ∧ x < mainR P (t - 1)) ∧
      (region P (x, t) ↔ mainL P t ≤ x ∧ x < mainR P t) :=
    fun x h1 h2 => exit_cells hP hk ht h1 h2
  obtain ⟨N, hN⟩ : ∃ N, N = mainR P (t - 1) := ⟨_, rfl⟩
  have hsepM : Sep P L t (mainL P t - 1) := Or.inr
    ⟨fun h => by have := (hc _ (by omega) (by omega)).1.mp h; omega,
     fun h => by have := (hc _ (by omega) (by omega)).2.mp h; omega⟩
  have hsepN : Sep P L t N := Or.inr
    ⟨fun h => by have := (hc N (by omega) (by omega)).1.mp h; omega,
     fun h => by have := (hc N (by omega) (by omega)).2.mp h; omega⟩
  have nonsep : ∀ x, mainR P t ≤ x → x < N → ¬ Sep P L t x := by
    intro x h1 h2 hs
    rcases hs with ⟨c, hcm, _, c2, c3, c4⟩ | ⟨n1, _⟩
    · have := (hc x (by omega) (by omega)).2.mp (T.cell_mem hcm c3 c4 c2); omega
    · exact n1 ((hc x (by omega) (by omega)).1.mpr ⟨by omega, by omega⟩)
  have hbN : b = N := by
    rcases Int.lt_trichotomy b N with h | h | h
    · exact absurd hb.2.1 (nonsep b (by omega) h)
    · exact h
    · exact absurd hsepN (hb.2.2.2 N (by omega) h)
  subst b
  have haM : mainL P t - 1 ≤ a := by
    apply Classical.byContradiction
    intro h
    exact hb.2.2.2 _ (by omega) (by omega) hsepM
  have haR : a < mainR P t := by
    apply Classical.byContradiction
    intro h
    exact nonsep a (by omega) (by omega) hb.1
  obtain ⟨hone, hwid⟩ := run_block hP T D I hb (o1 := mainR P t) (o2 := N)
    ⟨by omega, by omega, Int.le_refl _⟩
    (fun x h1 h2 => (hc x (by omega) (by omega)).1.mpr ⟨by omega, by omega⟩)
    (fun x h1 h2 => by rw [(hc x (by omega) (by omega)).2]; omega)
  unfold wsum at hwid
  have hw1 := widths_one (cntBetween L (t - 1) .a (a + 1) N)
    (cntBetween L (t - 1) .b (a + 1) N) (cntBetween L (t - 1) .c (a + 1) N)
    (cntBetween L t .a (a + 1) N + 1) (cntBetween L t .b (a + 1) N)
    (cntBetween L t .c (a + 1) N) (by omega) (hone .a) (hone .b) (hone .c)
  -- the rectangle of the signal in row `t - 1`
  have hpres : Present P (.a k) (t - 1) := (present_signal_iff P hk (t - 1)).mpr
    ⟨by have := entry_lt_exit hP (sigAt_mem P hk); omega, by omega⟩
  obtain ⟨rk, hrk, crk, kk, lk⟩ := I.row.ex D (K := .a) (mem_expK.mpr ⟨rfl, hpres⟩)
  have hright : ∀ r ∈ L, r.Covers (t - 1) → kindOf r = .a → r ≠ rk → r.x < rk.x := by
    intro r hr hcr hkr hne
    have hrr := I.row.rank r hr hcr
    have hrr' := I.row.rank rk hrk crk
    rw [RankOK.lt_iff D hr hrk hcr crk (by rw [hkr, kk]) hrr hrr', lk]
    have hkind : (labOf P L r).kind = .a := by rw [hrr.kind, hkr]
    have hpr := hrr.present
    have hne' : labOf P L r ≠ .a k := fun h =>
      hne (RankOK.eq_of_lab D hr hrk hcr crk hrr hrr' (by rw [h, lk]))
    revert hkind hpr hne'
    generalize labOf P L r = S
    intro hkind hpr hne'
    cases S with
    | a k' =>
      have hk' : k' < nSigs P := hpr.1
      have hm := (isMain_signal_iff P hk' (t - 1)).mpr ((present_signal_iff P hk' (t - 1)).mp hpr)
      simp only [IsMain] at hm
      have : k' ≠ k := fun h => hne' (by rw [h])
      show k < k'
      omega
    | b n => simp [Stk.kind] at hkind
    | c j => simp [Stk.kind] at hkind
  have hpos : 0 < cntBetween L (t - 1) .a (a + 1) N := by omega
  unfold cntBetween at hpos
  obtain ⟨rA, hrA, prA⟩ := List.countP_pos_iff.mp hpos
  simp only [decide_eq_true_eq] at prA
  obtain ⟨cA, kA, xA1, xA2⟩ := prA
  have hmk : IsMain P (t - 1) (labOf P L rk) := by
    rw [lk]
    exact (isMain_signal_iff P hk (t - 1)).mpr ((present_signal_iff P hk (t - 1)).mp hpres)
  have hlocK := (I.loc rk hrk crk).1 hmk
  have hwk := T.width_pos hrk
  have hxk : a < rk.x ∧ rk.x < N := by
    by_cases h : rA = rk
    · subst h; omega
    · have := hright rA hrA cA kA h; omega
  have hsec : ∀ r ∈ L, r.Covers (t - 1) → labOf P L r = .a k → a < r.x ∧ r.x < N := by
    intro r hr hcr hl
    have : r = rk := RankOK.eq_of_lab D hr hrk hcr crk (I.row.rank r hr hcr)
      (I.row.rank rk hrk crk) (by rw [hl, lk])
    subst this
    exact hxk
  refine ⟨?_, hsec⟩
  -- the balance
  have hN0 : ∀ K, cN P (home P) t K a N = 0 := by
    intro K
    unfold cN
    rw [List.countP_eq_zero]
    intro S hS h
    simp only [decide_eq_true_eq] at h
    obtain ⟨hf, h1, h2⟩ := h
    rcases new_home_cases hP (mem_allStk.mp hS).2 hf with ⟨k', -, he, -⟩ |
        ⟨i, e, q, -, -, -, -, hh, -, hR', -⟩ | ⟨i, -, -, -, hj, -, -⟩
    · rw [← ht] at he
      unfold Signal.entry Signal.exit at he
      omega
    · omega
    · have := (join_split_even P i).1
      omega
  have cont : ∀ r ∈ L, r.Covers (t - 1) → kindOf r ≠ .a → a < r.x →
      last P (labOf P L r) ≠ t := by
    intro r hr hcr hkr hxr hl
    rcases stop_cases hP I hr hcr hl with ⟨k', h1, -, -⟩ | ⟨i, e, q, -, -, -, h4⟩ |
        ⟨i, -, -, -, h4⟩
    · have := (I.row.rank r hr hcr).kind
      rw [h1] at this
      exact hkr this.symm
    · omega
    · have := (join_split_even P i).2
      omega
  intro K
  rw [hN0 K, cB_block T D hb K, Nat.add_zero]
  cases K with
  | a =>
    have h0 : cE P L t .a a N = 0 := by
      unfold cE
      rw [List.countP_eq_zero]
      intro r hr h
      simp only [decide_eq_true_eq] at h
      obtain ⟨hcr, her, hkr, hlr, hx1, hx2⟩ := h
      have hxa : r.x ≠ a := fun hx => block_left T hb (Or.inl rfl) hr hcr hx
        (fun h => by unfold PRect.Covers at h; omega)
      have hone' := hone .a
      unfold cntBetween at hone'
      have hrr : r = rk := eq_of_countP_le_one D.nodup hone' hr hrk
        (by simp only [decide_eq_true_eq]; exact ⟨hcr, hkr, by omega, hx2⟩)
        (by simp only [decide_eq_true_eq]; exact ⟨crk, kk, by omega, hxk.2⟩)
      subst hrr
      rw [lk] at hlr
      exact hlr ht
    have := hone .a
    rw [h0]
    omega
  | b =>
    rw [hw1.2.1, ← cEnd_block T D hb .b]
    unfold cE
    apply List.countP_congr
    intro r hr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨c1, c2, c3, c5, c6⟩
      refine ⟨c1, c2, c3, ?_, c5, c6⟩
      have hxa : r.x ≠ a := fun hx => block_left T hb (Or.inl rfl) hr c1 hx
        (fun h => by unfold PRect.Covers at h; omega)
      exact cont r hr c1 (by rw [c3]; simp) (by omega)
    · rintro ⟨c1, c2, c3, _, c5, c6⟩
      exact ⟨c1, c2, c3, c5, c6⟩
  | c =>
    rw [hw1.2.2, ← cEnd_block T D hb .c]
    unfold cE
    apply List.countP_congr
    intro r hr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨c1, c2, c3, c5, c6⟩
      refine ⟨c1, c2, c3, ?_, c5, c6⟩
      have hxa : r.x ≠ a := fun hx => block_left T hb (Or.inl rfl) hr c1 hx
        (fun h => by unfold PRect.Covers at h; omega)
      exact cont r hr c1 (by rw [c3]; simp) (by omega)
    · rintro ⟨c1, c2, c3, _, c5, c6⟩
      exact ⟨c1, c2, c3, c5, c6⟩

end Tiling.Rect3
