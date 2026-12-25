module

public import Tiling.Rect3.FollowSplitA
import Lean.Elab.Tactic.Omega

/-!
# The balance on the split line of a step

Let `t` be the split line of a step `i` that removes `d ≥ 1` stored bits and is not the last
step, let `x0 = lbX P i`, `x1 = x0 + 808 d - 98` and `M = x1 + 98`. In row `t - 1` the main
interval begins at `x0`; in row `t` the lower branch of step `i` occupies `[x0, x1)`, the bridge
slot `[x1, M)` lies outside the region, and the main interval begins at `M`.

* The block `(a, b)` of the split contains the bridge slot; it begins at `x0 - 1` or right of
  it, and it ends at the right end of the main interval of row `t - 1` or left of it: if no join
  happens on `t`, that column lies outside the region in both rows; if a join happens on `t`,
  the marker of the join that crosses `t` stands far right of `M` (`split_right_sep`,
  `split_block`).
* The block is a run that loses the `98` columns of the bridge slot, so exactly one rectangle `B`
  ends in it without a rectangle `B` beginning, and as many signals and storage stacks begin as
  end (`split_counts`).
* By the lemma on widths, row `t` holds exactly `7 d - 1` rectangles `B` in `[x0, x1)`
  (`split_lower_B`); left of the block the rows `t - 1` and `t` have equally many rectangles `B`
  (`left_count`). So the rectangle `B` of the block has rank `7 d - 1` in row `t - 1`, and its
  stack is the bridge after the last removed stored bit (`split_rank`), which ends on `t`. No
  other stack ends in the block, and none begins with its home there (`split_no_new`,
  `splitOK_holds`).
-/

@[expose] public section

namespace Tiling.Rect3

open Tiling

/-! ## Arithmetic -/

theorem ar_s1 {ML x0 r : Int} {d : Nat} (h1 : ML = x0) (h2 : ML + 2450 ≤ r) (h3 : d ≤ 3) :
    x0 + 808 * d < r := by
  omega

theorem ar_s2 {r MR : Int} (h : r + 98 ≤ MR) : r ≤ MR := by
  omega

theorem ar_x1 {X MR : Int} (h : X + 710 ≤ MR) : X - 98 < MR ∧ X < MR := by
  omega

theorem ar_z1 {x ML MR : Int} (h1 : x + 2 ≤ ML) (h2 : ML + 710 ≤ MR) (h3 : MR = x) : False := by
  omega

theorem ar_z2 {x MR : Int} (h1 : MR + 1 ≤ x) (h2 : MR = x) : False := by
  omega

theorem ar_left {A B C D E F k : Nat} (h1 : A = B + C) (h2 : D = C + E) (h3 : D = 0) (h4 : A = k)
    (h5 : B = F) : F = k := by
  omega

theorem ar_rank {A B C D E k : Nat} (h1 : A = B + C) (h2 : D = C + E) (h3 : D = 1) (h4 : 0 < E)
    (h5 : B = k) : A = k := by
  omega

/-- The widths of a run that loses `98` cells. -/
theorem widths_lose98 (x y z u v w : Nat) (o1 o2 : Int)
    (h : ((97 * x + 98 * y + 122 * z : Nat) : Int) =
      ((97 * u + 98 * v + 122 * w : Nat) : Int) + (o2 - o1))
    (ho : o2 = o1 + 98) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) :
    u = x ∧ v = 0 ∧ y = 1 ∧ w = z := by
  subst ho
  have := widths_one x y z u (v + 1) w (by omega) hx hy hz
  omega

/-- The widths of the lower branch of a step that removes `d` stored bits. -/
theorem widths_lower (u v w : Nat) (d : Nat) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (h : 97 * u + 98 * v + 122 * w = 808 * d - 98) :
    u = 0 ∧ v = 7 * d - 1 ∧ w = d :=
  have := widths_bc (7 * d - 1) d u v w (by omega) (by omega) hd3
  ⟨this.1, this.2.1, this.2.2⟩

/-! ## The block of a split -/

/-- In the row above the split line of a step, the main interval reaches at least `710` columns
beyond the bridge slot. -/
theorem split_mainR {P : Plan} (hP : Valid P) {i : Nat} (hi : i + 1 < P.length) {t : Int}
    (ht : splitLine P i = t) : lbX P i + 808 * remAt P i + 710 ≤ mainR P (t - 1) := by
  obtain ⟨-, -, -, -, -, hLR⟩ := split_rows hP hi ht
  have hio := nOut_le_nIn hP (t - 1)
  have hI0 : nIn P (t - 1) = nPlus P i := nIn_split P i (by omega) (by omega)
  have hL1 := Lb_succ P i
  unfold mainR lbX xi
  omega

/-- A join line that coincides with the split line of a step is the join line of a step
`i'' ≥ 1`. -/
theorem split_join_pos {P : Plan} (hP : Valid P) {i i'' : Nat} {t : Int}
    (ht : splitLine P i = t) (hj : joinLine P i'' = t) : 1 ≤ i'' := by
  apply Nat.pos_of_ne_zero
  intro h0
  subst h0
  have := joinLine_zero_lt P hP
  have := splitLine_le P (Nat.zero_le i)
  omega

/-- If no join happens on the split line `t` of a step, the column of the right end of the
main interval of row `t - 1` lies outside the region in both rows `t - 1` and `t`. -/
theorem split_sep_mainR {P : Plan} (hP : Valid P) {L : List PRect} {i : Nat}
    (hi : i + 1 < P.length) {t : Int} (ht : splitLine P i = t)
    (hj : ¬ ∃ i'', i'' < P.length ∧ joinLine P i'' = t) : Sep P L t (mainR P (t - 1)) := by
  obtain ⟨j0, jl⟩ := split_lines hP hi ht
  have hR : mainR P t = mainR P (t - 1) := by
    rcases mainR_cases P t with h | ⟨k, -, hk, -, -⟩ | ⟨i'', hi'', hj'', -⟩
    · exact h
    · exact absurd hk (ar_parity (entry_exit_odd (sigAt P k)).2
        (by rw [← ht]; exact (join_split_even P i).2))
    · exact absurd ⟨i'', hi'', hj''⟩ hj
  have hlr0 := mainL_lt_mainR hP j0 (Int.lt_trans (Int.sub_one_lt_of_le (Int.le_refl t)) jl)
  have hlr1 := mainL_lt_mainR hP (ar_le_of_le_pred j0) jl
  refine Or.inr ⟨?_, ?_⟩
  · intro h
    rcases zone h with ⟨_, h1⟩ | ⟨_, _, h2⟩ | ⟨_, h1⟩
    · exact ar_z1 h1 hlr0 rfl
    · exact Int.lt_irrefl _ h2
    · exact ar_z2 h1 rfl
  · intro h
    rcases zone h with ⟨_, h1⟩ | ⟨_, _, h2⟩ | ⟨_, h1⟩
    · exact ar_z1 h1 hlr1 hR
    · exact Int.lt_irrefl _ (hR ▸ h2)
    · exact ar_z2 h1 hR

/-- **The right end of the block of a split.** On the split line `t` of a step `i`, some
separator lies right of the bridge slot and at most at the right end of the main interval of
row `t - 1`. -/
theorem split_right_sep {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {i : Nat} (hi : i + 1 < P.length)
    (ht : splitLine P i = t) :
    ∃ Y, Sep P L t Y ∧ lbX P i + 808 * remAt P i < Y ∧ Y ≤ mainR P (t - 1) := by
  have hi0 : i < P.length := by omega
  have hrem := remAt_le P i
  have hm0 := (split_rows hP hi ht).2.1
  by_cases hj : ∃ i'', i'' < P.length ∧ joinLine P i'' = t
  · obtain ⟨i'', hi'', hj''⟩ := hj
    obtain ⟨r5, hr5, hc5, hx5, -, -, hM5, hfar⟩ :=
      join_r5 hP T D I (split_join_pos hP ht hj'') hi'' hj''
    exact ⟨r5.x, Or.inl ⟨r5, hr5, hc5, hx5, Int.le_refl _, ar_w (T.width_pos hr5)⟩,
      ar_s1 hm0 (hfar i hi0 ht) hrem, ar_s2 hM5⟩
  · exact ⟨mainR P (t - 1), split_sep_mainR hP hi ht hj, (ar_x1 (split_mainR hP hi ht)).2,
      Int.le_refl _⟩

/-- **The block of a split.** A block of the split line of a step `i` that contains a column of
the bridge slot begins at `lbX P i - 1` or right of it, left of the bridge slot, and ends right
of the bridge slot, at most at the right end of the main interval of row `t - 1`. -/
theorem split_block {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {i : Nat} (hi : i + 1 < P.length)
    (hd1 : 1 ≤ remAt P i) (ht : splitLine P i = t) {a b z : Int} (hb : IsBlock P L t a b)
    (haz : a < z) (hzb : z < b) (hz1 : lbX P i + 808 * remAt P i - 98 ≤ z)
    (hz2 : z < lbX P i + 808 * remAt P i) :
    lbX P i - 1 ≤ a ∧ a < lbX P i + 808 * remAt P i - 98 ∧ lbX P i + 808 * remAt P i ≤ b ∧
      b ≤ mainR P (t - 1) := by
  have hc := split_cells hP hi ht
  have hMR := split_mainR hP hi ht
  obtain ⟨Y, hY, hY1, hY2⟩ := split_right_sep hP T D I hi ht
  have hnsep : ∀ x, lbX P i + 808 * remAt P i - 98 ≤ x → x < lbX P i + 808 * remAt P i →
      ¬ Sep P L t x := by
    intro x h1 h2 hs
    rcases hs with ⟨c, hcm, c1, c2, c3, c4⟩ | ⟨n1, _⟩
    · exact (hc x).2.2.2.1 h1 h2 (T.cell_mem hcm c3 c4 c2)
    · exact n1 ((hc x).2.1 (by omega) (by omega))
  have hsep0 : Sep P L t (lbX P i - 1) :=
    Or.inr ((hc (lbX P i - 1)).1 (Int.sub_one_lt_of_le (Int.le_refl _)))
  clear hc
  have ha0 : lbX P i - 1 ≤ a := by
    apply Classical.byContradiction
    intro h
    exact hb.2.2.2 _ (by omega) (by omega) hsep0
  have ha1 : a < lbX P i + 808 * remAt P i - 98 := by
    apply Classical.byContradiction
    intro h
    exact hnsep a (by omega) (by omega) hb.1
  have hbM : lbX P i + 808 * remAt P i ≤ b := by
    apply Classical.byContradiction
    intro h
    exact hnsep b (by omega) (by omega) hb.2.1
  have hbY : b ≤ Y := by
    apply Classical.byContradiction
    intro h
    exact hb.2.2.2 Y (by omega) (by omega) hY
  exact ⟨ha0, ha1, hbM, Int.le_trans hbY hY2⟩

/-- **The counts of a split block.** The block of a split is a run that loses the bridge slot:
exactly one rectangle `B` ends in it and none begins, and as many rectangles `A` and `C` begin
as end. -/
theorem split_counts {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {i : Nat} (hi : i + 1 < P.length)
    (ht : splitLine P i = t) {a b : Int} (hb : IsBlock P L t a b) (ha0 : lbX P i - 1 ≤ a)
    (ha1 : a < lbX P i + 808 * remAt P i - 98) (hbM : lbX P i + 808 * remAt P i ≤ b)
    (hbR : b ≤ mainR P (t - 1)) :
    cntBetween L t .a (a + 1) b = cntBetween L (t - 1) .a (a + 1) b ∧
      cntBetween L t .b (a + 1) b = 0 ∧ cntBetween L (t - 1) .b (a + 1) b = 1 ∧
      cntBetween L t .c (a + 1) b = cntBetween L (t - 1) .c (a + 1) b := by
  have hc := split_cells hP hi ht
  have hRR := mainR_le_of_even (P := P) (t := t) (by rw [← ht]; exact (join_split_even P i).2)
  have hJ1 : ∀ x, a < x → x < b → region P (x, t - 1) := fun x h1 h2 =>
    (hc x).2.1 (by omega) (by omega)
  have hJ2 : ∀ x, a < x → x < b → (region P (x, t) ↔
      ¬ (lbX P i + 808 * remAt P i - 98 ≤ x ∧ x < lbX P i + 808 * remAt P i)) := by
    intro x h1 h2
    constructor
    · intro h hh
      exact (hc x).2.2.2.1 hh.1 hh.2 h
    · intro hh
      rcases Int.lt_or_le x (lbX P i + 808 * remAt P i - 98) with h3 | h3
      · exact (hc x).2.2.1 (by omega) h3
      · exact (hc x).2.2.2.2 (by omega) (by omega)
  obtain ⟨hone, hwid⟩ := run_block hP T D I hb (o1 := lbX P i + 808 * remAt P i - 98)
    (o2 := lbX P i + 808 * remAt P i) ⟨by omega, by omega, hbM⟩ hJ1 hJ2
  unfold wsum at hwid
  have hw := widths_lose98 _ _ _ _ _ _ _ _ hwid (Int.sub_add_cancel _ _).symm (hone .a)
    (hone .b) (hone .c)
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩

/-- **The lower branch on the split line.** No rectangle of the rows `t - 1` and `t` begins left
of the lower branch of step `i`, and in row `t` the lower branch holds exactly `7 d - 1`
rectangles `B`, where `d` is the number of removed stored bits. -/
theorem split_lower_B {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {i : Nat} (hi : i + 1 < P.length) (hd1 : 1 ≤ remAt P i) {t : Int}
    (ht : splitLine P i = t) :
    (∀ r ∈ L, ∀ y, (y = t - 1 ∨ y = t) → r.Covers y → lbX P i ≤ r.x) ∧
      cntLeft L t .b (lbX P i + 808 * remAt P i - 98) = 7 * remAt P i - 1 := by
  have hc := split_cells hP hi ht
  have hnone : ∀ r ∈ L, ∀ y, (y = t - 1 ∨ y = t) → r.Covers y → lbX P i ≤ r.x := by
    intro r hr y hy hcov
    apply Classical.byContradiction
    intro h
    have hreg := T.cell_mem hr (Int.le_refl _) (ar_w (T.width_pos hr)) hcov
    rcases hy with rfl | rfl
    · exact ((hc r.x).1 (Int.not_le.mp h)).1 hreg
    · exact ((hc r.x).1 (Int.not_le.mp h)).2 hreg
  refine ⟨hnone, ?_⟩
  have hd3 := remAt_le P i
  have hcut0 : IsCut L t (lbX P i) := fun r hr hcov => Or.inr (hnone r hr t (Or.inr rfl) hcov)
  have hcut1 : IsCut L t (lbX P i + 808 * remAt P i - 98) := by
    intro r hr hcov
    by_cases h : r.x < lbX P i + 808 * remAt P i - 98 ∧
        lbX P i + 808 * remAt P i - 98 < r.x + r.w
    · exfalso
      exact (hc _).2.2.2.1 (Int.le_refl _) (by omega) (T.cell_mem hr (by omega) h.2 hcov)
    · rcases Int.lt_or_le r.x (lbX P i + 808 * remAt P i - 98) with h1 | h1
      · left; omega
      · right; exact h1
  have hcast : lbX P i + ((808 * remAt P i - 98 : Nat) : Int) =
      lbX P i + 808 * remAt P i - 98 := by omega
  have hwbc := wsum_eq_cells T D t (808 * remAt P i - 98) (lbX P i) hcut0
    (by rw [hcast]; exact hcut1)
  rw [cells_full (808 * remAt P i - 98) (lbX P i)
    (fun k hk => (hc _).2.2.1 (by omega) (by omega)), hcast] at hwbc
  unfold wsum at hwbc
  have hbc := widths_lower _ _ _ (remAt P i) hd1 hd3 hwbc
  have hzero : cntLeft L t .b (lbX P i) = 0 := by
    unfold cntLeft
    rw [List.countP_eq_zero]
    intro r hr h
    simp only [decide_eq_true_eq] at h
    exact absurd (hnone r hr t (Or.inr rfl) h.1) (Int.not_le.mpr h.2.2)
  rw [cntLeft_add L t .b (show lbX P i ≤ lbX P i + 808 * remAt P i - 98 by omega), hzero,
    Nat.zero_add]
  exact hbc.2.1

/-- On the split line `t` of a step, no stack that begins on `t` has its home in a block that
ends at most at the right end of the main interval of row `t - 1`. -/
theorem split_no_new {P : Plan} (hP : Valid P) {i : Nat} {t : Int} (ht : splitLine P i = t)
    {a b : Int} (hbR : b ≤ mainR P (t - 1)) (K : Kd) : cN P (home P) t K a b = 0 := by
  have hev : t % 2 = 0 := by rw [← ht]; exact (join_split_even P i).2
  have hRR := mainR_le_of_even (P := P) hev
  unfold cN
  rw [List.countP_eq_zero]
  intro S hS h
  simp only [decide_eq_true_eq] at h
  obtain ⟨hf, h1, h2⟩ := h
  rcases new_home_cases hP (mem_allStk.mp hS).2 hf with ⟨k, -, he, -⟩ |
      ⟨i'', e, q, -, -, -, -, hh, -, hR', -⟩ | ⟨i', -, -, -, -, hh, hmr⟩
  · exact ar_parity (entry_exit_odd (sigAt P k)).1 hev he
  · omega
  · omega

/-- **The condition on splits holds** for every valid plan, every tiling of its region and
every line. -/
theorem splitOK_holds (P : Plan) (L : List PRect) (t : Int) (hP : Valid P)
    (T : Tiles (region P) L) : SplitOK P L t := by
  intro D I _ i hi hrem ht a b z hb haz hzb hz1 hz2
  have hd1 : 1 ≤ remAt P i := ar_cre hrem (Lb_succ P i)
  obtain ⟨ha0, ha1, hbM, hbR⟩ := split_block hP T D I hi hd1 ht hb haz hzb hz1 hz2
  obtain ⟨hca, hcb, hBJ, hcc⟩ := split_counts hP T D I hi ht hb ha0 ha1 hbM hbR
  obtain ⟨hnone, hlow⟩ := split_lower_B hP T D hi hd1 ht
  have hc := split_cells hP hi ht
  have hx1R := (ar_x1 (split_mainR hP hi ht)).1
  have hsep0 : Sep P L t (lbX P i - 1) :=
    Or.inr ((hc (lbX P i - 1)).1 (Int.sub_one_lt_of_le (Int.le_refl _)))
  -- left of the block the rows `t - 1` and `t` have equally many rectangles `B`
  have hleft := left_count hP T D I (x0 := lbX P i) (a := a) hsep0 hnone
    (fun x h1 h2 => ⟨(hc x).2.1 h1 (Int.lt_of_le_of_lt h2 (Int.lt_trans ha1 hx1R)),
      (hc x).2.2.1 h1 (Int.lt_of_le_of_lt h2 ha1)⟩) hb.1 ha0 .b
  have ha1' : a + 1 ≤ lbX P i + 808 * remAt P i - 98 := Int.lt_iff_add_one_le.mp ha1
  have hx1b : lbX P i + 808 * remAt P i - 98 ≤ b :=
    Int.le_trans (Int.le_of_lt (Int.sub_lt_self _ (by decide))) hbM
  have hcnt : cntLeft L (t - 1) .b (a + 1) = 7 * remAt P i - 1 :=
    ar_left (cntLeft_add L t .b ha1') (cntBetween_split L t .b ha1' hx1b) hcb hlow hleft
  -- the rectangle `B` of the block in row `t - 1`
  have hpos : 0 < cntBetween L (t - 1) .b (a + 1) b := by
    rw [hBJ]
    exact Nat.one_pos
  unfold cntBetween at hpos
  obtain ⟨rJ, hrJ, prJ⟩ := List.countP_pos_iff.mp hpos
  simp only [decide_eq_true_eq] at prJ
  obtain ⟨cJ, kJ, xJ1, xJ2⟩ := prJ
  have hrank : cntLeft L (t - 1) .b rJ.x = 7 * remAt P i - 1 :=
    ar_rank (cntLeft_add L (t - 1) .b xJ1) (cntBetween_split L (t - 1) .b xJ1 (Int.le_of_lt xJ2))
      hBJ (cntBetween_pos hrJ cJ kJ (a := rJ.x) (b := b) (Int.le_refl _) xJ2) hcnt
  have hlabJ : labOf P L rJ = .b (7 * (Lb P (i + 1) - 1) + 6) := by
    have hk := I.row.rank rJ hrJ cJ
    unfold RankOK at hk
    rw [kJ, hrank, split_rank hP hi hrem ht] at hk
    exact (Option.some.inj hk).symm
  have hsec : ∀ r ∈ L, r.Covers (t - 1) → labOf P L r = .b (7 * (Lb P (i + 1) - 1) + 6) →
      a < r.x ∧ r.x < b := by
    intro r hr hcr hl
    have : r = rJ := RankOK.eq_of_lab D hr hrJ hcr cJ (I.row.rank r hr hcr)
      (I.row.rank rJ hrJ cJ) (by rw [hl, hlabJ])
    rw [this]
    exact ⟨Int.lt_iff_add_one_le.mpr xJ1, xJ2⟩
  -- the balance
  obtain ⟨-, hlastG⟩ := split_bridge_last hP hi hrem
  rw [ht] at hlastG
  have hev : t % 2 = 0 := by rw [← ht]; exact (join_split_even P i).2
  have hEac : ∀ K, K ≠ .b → cE P L t K a b = cntBetween L (t - 1) K (a + 1) b := by
    intro K hK
    rw [← cEnd_block T D hb K]
    unfold cE
    apply List.countP_congr
    intro r hr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨c1, c2, c3, _, c5, c6⟩
      exact ⟨c1, c2, c3, c5, c6⟩
    · rintro ⟨c1, c2, c3, c5, c6⟩
      refine ⟨c1, c2, c3, ?_, c5, c6⟩
      have hk := (I.row.rank r hr c1).kind
      have hv := (I.row.rank r hr c1).present.1
      exact last_ne_even hP hv (by rw [hk, c3]; exact hK) hev
  have hEb : cE P L t .b a b = 0 := by
    unfold cE
    rw [List.countP_eq_zero]
    intro r hr h
    simp only [decide_eq_true_eq] at h
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h
    have hone : L.countP (fun r => decide (r.Covers (t - 1) ∧ kindOf r = .b ∧ a + 1 ≤ r.x ∧
        r.x < b)) ≤ 1 := by
      have := hBJ
      unfold cntBetween at this
      rw [this]
      exact Nat.le_refl _
    have : r = rJ := eq_of_countP_le_one D.nodup hone hr hrJ
      (by simp only [decide_eq_true_eq]; exact ⟨c1, c3, block_x_gt T hb hr c1 c2 c5, c6⟩)
      (by simp only [decide_eq_true_eq]; exact ⟨cJ, kJ, xJ1, xJ2⟩)
    rw [this, hlabJ] at c4
    exact c4 hlastG
  refine ⟨?_, hsec⟩
  intro K
  rw [cB_block T D hb K, split_no_new hP ht hbR K, Nat.add_zero]
  cases K with
  | a =>
    rw [hEac .a (by decide)]
    exact hca
  | b =>
    rw [hEb]
    exact hcb
  | c =>
    rw [hEac .c (by decide)]
    exact hcc

end Tiling.Rect3
