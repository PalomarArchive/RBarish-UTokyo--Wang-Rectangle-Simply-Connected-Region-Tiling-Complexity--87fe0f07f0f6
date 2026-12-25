module

public import Tiling.Rect3.FollowTop
import Lean.Elab.Tactic.Omega

/-!
# Storage stacks in their last rows

In the row above the bottom line of the slot of a storage stack `C^j`, its rectangle covers
exactly its slot (`cbot_rect`). Right of it, up to the end of the lower branch, all slots are
present; by the lemma on widths their columns hold exactly `k = 3 + 7 m` rectangles `B`, where
`m` is the number of later stored bits of the branch. The stacks of `B`'s of the lower branch are
the first ones of the row, and the last `k` of them are the marker `3` of `j` and the later
ones. Counting ranks, the marker `3` of `j` is the first stack of `B`'s right of `C^j`, so `C^j`
stands between the markers `2` and `3` (`bot_mid`).
-/

@[expose] public section

namespace Tiling.Rect3

open Tiling

/-- The numbers of an interval among the first `N` numbers. -/
theorem countP_range_between (a : Nat) : ∀ (N b : Nat), b ≤ N → a ≤ b →
    (List.range N).countP (fun n => decide (a ≤ n ∧ n < b)) = b - a := by
  intro N
  induction N with
  | zero => intro b h1 h2; simp; omega
  | succ N ih =>
    intro b h1 h2
    rw [List.range_succ, List.countP_append]
    by_cases hb : b ≤ N
    · rw [ih b hb h2]
      simp only [List.countP_cons, List.countP_nil]
      have : ¬ (a ≤ N ∧ N < b) := by omega
      simp [this]
    · have hb' : b = N + 1 := by omega
      subst hb'
      by_cases ha : a ≤ N
      · have e : (List.range N).countP (fun n => decide (a ≤ n ∧ n < N + 1)) =
            (List.range N).countP (fun n => decide (a ≤ n ∧ n < N)) := by
          apply List.countP_congr
          intro n hn
          rw [List.mem_range] at hn
          simp only [decide_eq_true_eq]
          omega
        rw [e, ih N (Nat.le_refl _) ha]
        simp only [List.countP_cons, List.countP_nil]
        have : a ≤ N ∧ N < N + 1 := ⟨ha, by omega⟩
        simp [this]
        omega
      · have e : (List.range N).countP (fun n => decide (a ≤ n ∧ n < N + 1)) = 0 := by
          rw [List.countP_eq_zero]
          intro n hn
          rw [List.mem_range] at hn
          simp only [decide_eq_true_eq]
          omega
        rw [e]
        simp only [List.countP_cons, List.countP_nil]
        simp [ha]
        omega

/-- The present stacks of `B`'s between two numbers, when all of them are present. -/
theorem count_b_between {P : Plan} {y : Int} {a b : Nat} (hab : a ≤ b)
    (hb : b ≤ 7 * nBits P - 1) (hall : ∀ n, a ≤ n → n < b → Present P (.b n) y) :
    (expK P y .b).countP (fun S => decide (StkLt (.b a) S ∨ S = .b a) && decide (StkLt S (.b b))) =
      b - a := by
  unfold expK
  rw [List.countP_filter]
  simp only [allStk]
  rw [List.countP_map]
  rw [← countP_range_between a (7 * nBits P - 1) b hb hab]
  apply List.countP_congr
  intro n hn
  rw [List.mem_range] at hn
  simp only [Function.comp, StkLt, Bool.and_eq_true, decide_eq_true_eq, Stk.b.injEq]
  constructor
  · rintro ⟨⟨h1, h2⟩, _⟩; omega
  · intro h
    have hp := hall n h.1 h.2
    exact ⟨⟨by omega, h.2⟩, hp.2.1, hp.2.2⟩

/-- A slot of a lower branch right of the storage slot of a stored bit ends later. -/
theorem lbot_after {P : Plan} {i e e' q' : Nat} (hq' : q' < 8)
    (h : 808 * (e : Int) + 416 < 808 * e' + slotOff q' + slotWidth q') :
    lowerBot P i e 7 < lowerBot P i e' q' := by
  rw [lowerBot_eq, lowerBot_eq]
  have : q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 ∨ q' = 4 ∨ q' = 5 ∨ q' = 6 ∨ q' = 7 := by omega
  have e7 : slotBot 7 = -1479 := rfl
  rw [e7]
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [slotOff, slotWidth, slotBot, dq] at h ⊢ <;> simp at h ⊢ <;> omega

/-- The split line of the next step lies below the lower branch of a step. -/
theorem split_after_bottom (P : Plan) (i : Nat) :
    (base P i + 84) * 2938 + 1356 * Lb P (i + 1) - 5 < splitLine P (i + 1) := by
  have := base_lt P (show i < i + 1 by omega)
  have := Lb_mono P (show i + 1 ≤ i + 1 + 1 by omega)
  unfold splitLine
  omega

section

variable {P : Plan} {L : List PRect}

/-- **In its last row, a storage stack stands between the markers `2` and `3`.** -/
theorem bot_mid (hP : Valid P) (T : Tiles (region P) L) (D : RowDisj L) {y : Int}
    (I : Inv P L y) {r r' : PRect} (hr : r ∈ L) (hr' : r' ∈ L) {j q : Nat}
    (hy : y = last P (.c j) - 1) (hc : r.Covers y) (hc' : r'.Covers y)
    (hl : labOf P L r = .c j) (hl' : labOf P L r' = .b (7 * j + q)) (hq : q ≤ 5) :
    (q ≤ 2 → r'.x < r.x) ∧ (3 ≤ q → r.x < r'.x) := by
  have hp := (I.row.rank r hr hc).present
  rw [hl] at hp
  have hj : j < nBits P := hp.1
  obtain ⟨q1, q2, q3⟩ := remover_spec P hP hj
  have hre := re_add P hP hj
  have hL1 := Lb_succ P (remover P j)
  have hd := remAt_le P (remover P j)
  have hsl : LSlot P (remover P j) (re P j) 7 := ⟨q1, by omega, by omega, by omega⟩
  subst hy
  obtain ⟨r0, hr0, hc0, -, hl0, hx0, -, -⟩ := cbot_rect hP T D I hsl
    (show lowerBot P (remover P j) (re P j) 7 = last P (.c j) from rfl)
  rw [hre] at hl0 hx0
  have hrr : r = r0 := RankOK.eq_of_lab D hr hr0 hc hc0 (I.row.rank r hr hc)
    (I.row.rank r0 hr0 hc0) (by rw [hl, hl0])
  subst hrr
  generalize hi : remover P j = i at *
  generalize he : re P j = e at *
  have hi' : i < P.length := q1
  have hlast : last P (.c j) = lowerBot P i e 7 := by rw [← hi, ← he]; rfl
  rw [hlast] at I hc hc' hp
  -- the rows of the lower branch
  have hb7 := lowerBot_lt hsl
  have hge : splitLine P i + 1 ≤ lowerBot P i e 7 := by
    rw [lowerBot_eq]; unfold splitLine
    have e7 : slotBot 7 = -1479 := rfl
    rw [e7]; push_cast at hL1 ⊢; omega
  have hxa := xi_add P (Lb P i) e (nPlus P i)
  rw [← hre] at hx0
  -- the columns right of the storage slot up to the end of the branch
  obtain ⟨m, hm⟩ : ∃ m : Nat, m + e + 1 = remAt P i := ⟨remAt P i - e - 1, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n : Nat, (n : Int) = 808 * (m : Int) + 294 := ⟨808 * m + 294, by omega⟩
  have hw := T.width_pos hr
  have hrw : r.w = 122 := by
    have := (T.size r hr).1
    have hk : kindOf r = .c := by rw [← (I.row.rank r hr hc).kind, hl]; rfl
    rw [hk] at this; exact this
  have c1 : IsCut L (lowerBot P i e 7 - 1) (r.x + 122) := by
    intro r'' hr'' hc''
    by_cases h1 : r''.x + r''.w ≤ r.x + 122
    · exact Or.inl h1
    · right
      apply Classical.byContradiction
      intro h2
      have := T.eq_of_cover hr'' hr (x := r.x + 121) ⟨by omega, by omega⟩ hc''
        ⟨by omega, by omega⟩ hc
      subst this
      omega
  have hE : ¬ region P (lbX P i + 808 * remAt P i - 98, lowerBot P i e 7 - 1) :=
    lb_right_hole hP hi' (by omega) (by omega)
  have c2 : IsCut L (lowerBot P i e 7 - 1) (r.x + 122 + n) := by
    have := (cut_of_hole T hE).1
    rw [show lbX P i + 808 * remAt P i - 98 = r.x + 122 + n by unfold lbX; push_cast at hm; omega]
      at this
    exact this
  have hcells : cells (region P) (lowerBot P i e 7 - 1) (r.x + 122) n = n := by
    apply cells_full
    intro k hk
    have hk' : (k : Int) < n := by omega
    obtain ⟨e', q', hsl', hz1, hz2⟩ := lb_slot_of hi' (x := r.x + 122 + k)
      (by unfold lbX; omega) (by unfold lbX; push_cast at hm; omega)
    rw [lower_slot_iff hP hsl' hz1 hz2 (by omega) (by omega)]
    have hxa' := xi_add P (Lb P i) e' (nPlus P i)
    have := lbot_after (P := P) (i := i) (e := e) (e' := e') hsl'.2.2.1 (by omega)
    omega
  have hws := wsum_eq_cells T D (lowerBot P i e 7 - 1) n (r.x + 122) c1 c2
  rw [hcells] at hws
  unfold wsum at hws
  have hwb := widths_bc (3 + 7 * m) m
    (cntBetween L (lowerBot P i e 7 - 1) .a (r.x + 122) (r.x + 122 + n))
    (cntBetween L (lowerBot P i e 7 - 1) .b (r.x + 122) (r.x + 122 + n))
    (cntBetween L (lowerBot P i e 7 - 1) .c (r.x + 122) (r.x + 122 + n)) (by omega) (by omega)
    (by omega)
  -- the stacks of `B`'s of the lower branch are the first ones of the row
  have hnb1 : Lb P (i + 1) ≤ nBits P := by
    have := hP.fin
    have := Lb_mono P (show i + 1 ≤ P.length by omega)
    unfold nBits; omega
  have hlow : ∀ n', Present P (.b n') (lowerBot P i e 7 - 1) →
      (IsLower P (lowerBot P i e 7 - 1) (.b n') ↔ n' < 7 * Lb P (i + 1) - 1) := by
    intro n' hp'
    have hv : n' / 7 < nBits P := by have := hp'.1; simp only [Stk.Valid] at this; omega
    obtain ⟨s1, s2, s3⟩ := remover_spec P hP hv
    constructor
    · rintro ⟨_, _, hs⟩
      simp only [lowBit] at hs
      have hri : remover P (n' / 7) ≤ i := by
        apply Classical.byContradiction; intro h
        have := splitLine_le P (show i + 1 ≤ remover P (n' / 7) by omega)
        have := split_after_bottom P i
        omega
      have := Lb_mono P (show remover P (n' / 7) + 1 ≤ i + 1 by omega)
      have hne : n' ≠ 7 * Lb P (i + 1) - 1 := by
        intro hn'
        subst hn'
        have hrm : remover P (Lb P (i + 1) - 1) = i := remover_eq P hi' (by omega) (by omega)
        have hlb : last P (.b (7 * Lb P (i + 1) - 1)) = splitLine P i := by
          rw [show 7 * Lb P (i + 1) - 1 = 7 * (Lb P (i + 1) - 1) + 6 by omega]
          show lastB P _ = _
          unfold lastB
          rw [(bridge_div _).1, (bridge_div _).2, show Lb P (i + 1) - 1 + 1 = Lb P (i + 1) by omega,
            hrm]
          have hv' : Lb P (i + 1) < nBits P := by have := hp'.1; simp only [Stk.Valid] at this; omega
          have := remover_spec P hP hv'
          rw [ite_eq_left ⟨rfl, fun h => by rw [h] at this; omega⟩]
        have := hp'.2.2
        omega
      omega
    · intro h
      refine ⟨by simp [Stk.kind], hp', ?_⟩
      simp only [lowBit]
      have hri : remover P (n' / 7) ≤ i := by
        apply Classical.byContradiction; intro h'
        have := Lb_mono P (show i + 1 ≤ remover P (n' / 7) by omega)
        omega
      have := splitLine_le P hri
      omega
  -- the count of the stacks of `B`'s left of the end of the branch
  have hEleft : cntLeft L (lowerBot P i e 7 - 1) .b (lbX P i + 808 * remAt P i - 98) =
      (expK P (lowerBot P i e 7 - 1) .b).countP
        (fun S => decide (StkLt S (.b (7 * Lb P (i + 1) - 1)))) := by
    apply cntLeft_eq_count D I.row .b
    intro r'' hr'' hc'' hk''
    have hreg := T.cell_mem hr'' (Int.le_refl _) (by have := T.width_pos hr''; omega) hc''
    rw [← lb_cell_iff hP hi' (by omega) (by omega) hreg, Inv.lower_iff hP T I hr'' hc'']
    have hk2 := (I.row.rank r'' hr'' hc'').kind
    rw [hk''] at hk2
    obtain ⟨n', hn'⟩ := Stk.kind_b hk2
    have hp'' := (I.row.rank r'' hr'' hc'').present
    rw [hn'] at hp'' ⊢
    rw [hlow n' hp'']
    simp only [StkLt, decide_eq_true_eq]
  -- the stacks of `B`'s from the marker `3` of `j` to the end of the branch
  have hall : ∀ n', 7 * j + 3 ≤ n' → n' < 7 * Lb P (i + 1) - 1 →
      Present P (.b n') (lowerBot P i e 7 - 1) := by
    intro n' h1 h2
    have hq' : n' % 7 < 7 := Nat.mod_lt _ (by omega)
    have hj' : n' / 7 < Lb P (i + 1) := by omega
    have hsl' : LSlot P i (n' / 7 - Lb P i) (n' % 7) :=
      ⟨hi', by omega, by omega, by intro h6; omega⟩
    have hsk : slotStk (Lb P i + (n' / 7 - Lb P i)) (n' % 7) = .b n' := by
      unfold slotStk; rw [ite_eq_right (by omega)]; congr 1; omega
    obtain ⟨hv', hl'⟩ := last_lslot hP hsl'
    rw [hsk] at hv' hl'
    have hrm : remover P (n' / 7) = i := remover_eq P hi' (by omega) hj'
    have hf := first_lt_split_b hP hv'
    rw [hrm] at hf
    refine ⟨hv', by omega, ?_⟩
    rw [hl']
    have hxa' := xi_add P (Lb P i) (n' / 7 - Lb P i) (nPlus P i)
    have hb' := slot_bounds (n' % 7) (by omega)
    have := lbot_after (P := P) (i := i) (e := e) (e' := n' / 7 - Lb P i) (q' := n' % 7)
      (by omega) (by
        have : n' % 7 ≥ 3 ∨ n' / 7 > j := by omega
        rcases this with h | h
        · have : n' / 7 - Lb P i = e ∨ n' / 7 - Lb P i > e := by omega
          rcases this with h' | h'
          · rw [h']
            have : n' % 7 = 3 ∨ n' % 7 = 4 ∨ n' % 7 = 5 ∨ n' % 7 = 6 := by omega
            rcases this with h3 | h3 | h3 | h3 <;> rw [h3] <;> simp [slotOff, slotWidth] <;> omega
          · have := hb'.1; have : 0 < slotWidth (n' % 7) := by
              rcases hb'.2.2.2.2.2.2.2 with h | h <;> omega
            omega
        · have := hb'.1; have : 0 < slotWidth (n' % 7) := by
            rcases hb'.2.2.2.2.2.2.2 with h | h <;> omega
          omega)
    omega
  have hcount := count_b_between (P := P) (y := lowerBot P i e 7 - 1) (a := 7 * j + 3)
    (b := 7 * Lb P (i + 1) - 1) (by omega) (by omega) hall
  have hsplit := countP_or (expK P (lowerBot P i e 7 - 1) .b)
    (fun S => StkLt S (.b (7 * Lb P (i + 1) - 1))) (fun S => StkLt S (.b (7 * j + 3)))
    (fun S => (StkLt (.b (7 * j + 3)) S ∨ S = .b (7 * j + 3)) ∧ StkLt S (.b (7 * Lb P (i + 1) - 1)))
    (by
      intro S
      cases S with
      | b n' => simp only [StkLt, Stk.b.injEq]; omega
      | c j' => simp [StkLt]
      | a k' => simp [StkLt])
    (by
      intro S
      cases S with
      | b n' => simp only [StkLt, Stk.b.injEq]; omega
      | c j' => simp [StkLt]
      | a k' => simp [StkLt])
  have hcB : cntLeft L (lowerBot P i e 7 - 1) .b (lbX P i + 808 * remAt P i - 98) =
      cntLeft L (lowerBot P i e 7 - 1) .b (r.x + 122) +
        cntBetween L (lowerBot P i e 7 - 1) .b (r.x + 122) (r.x + 122 + n) := by
    rw [show lbX P i + 808 * remAt P i - 98 = r.x + 122 + n by unfold lbX; push_cast at hm; omega]
    exact cntLeft_add L _ .b (by omega)
  have hcnt3 : cntLeft L (lowerBot P i e 7 - 1) .b (r.x + 122) =
      (expK P (lowerBot P i e 7 - 1) .b).countP (fun S => decide (StkLt S (.b (7 * j + 3)))) := by
    have e1 : (expK P (lowerBot P i e 7 - 1) .b).countP
        (fun S => decide ((StkLt (.b (7 * j + 3)) S ∨ S = .b (7 * j + 3)) ∧
          StkLt S (.b (7 * Lb P (i + 1) - 1)))) =
        (expK P (lowerBot P i e 7 - 1) .b).countP
        (fun S => decide (StkLt (.b (7 * j + 3)) S ∨ S = .b (7 * j + 3)) &&
          decide (StkLt S (.b (7 * Lb P (i + 1) - 1)))) := by
      apply List.countP_congr; intro S _; simp
    omega
  -- the markers `2` and `3` of `j`
  have hp3 := hall (7 * j + 3) (Nat.le_refl _) (by omega)
  obtain ⟨r3, hr3, hc3, -, hl3⟩ := I.row.ex D (K := .b) (mem_expK.mpr ⟨rfl, hp3⟩)
  have hp2 : Present P (.b (7 * j + 2)) (lowerBot P i e 7 - 1) :=
    marker_present_of_storage hP (q := 2) (by omega) hp
  obtain ⟨r2, hr2, hc2, -, hl2⟩ := I.row.ex D (K := .b) (mem_expK.mpr ⟨rfl, hp2⟩)
  have hk3 : kindOf r3 = .b := by rw [← (I.row.rank r3 hr3 hc3).kind, hl3]; rfl
  have hk2 : kindOf r2 = .b := by rw [← (I.row.rank r2 hr2 hc2).kind, hl2]; rfl
  have rk3 := I.row.rank r3 hr3 hc3
  have rk2 := I.row.rank r2 hr2 hc2
  unfold RankOK at rk3 rk2
  rw [hk3, hl3] at rk3
  rw [hk2, hl2] at rk2
  have i3 := idx_count (expK_sorted P _ .b) rk3
  have i23 := (idx_lt_iff (expK_sorted P _ .b) rk2 rk3).mpr (by simp only [StkLt]; omega)
  have hx3 : r.x + 122 ≤ r3.x := by
    apply Classical.byContradiction; intro h
    have := cntLeft_lt hr3 hc3 hk3 (show r3.x < r.x + 122 by omega)
    omega
  have hx2 : r2.x < r.x := by
    have hne : r2 ≠ r := by
      intro h; subst h; rw [hl2] at hl; simp at hl
    rcases D.disj r2 hr2 r hr _ hc2 hc hne with h | h
    · have := T.width_pos hr2; omega
    · exfalso
      have := cntLeft_mono L (lowerBot P i e 7 - 1) .b (show r.x + 122 ≤ r2.x by omega)
      omega
  -- the other markers by their order
  have hk' : kindOf r' = .b := by rw [← (I.row.rank r' hr' hc').kind, hl']; rfl
  have ord : ∀ s ∈ L, s.Covers (lowerBot P i e 7 - 1) → kindOf s = .b → ∀ n1,
      labOf P L s = .b n1 → ∀ n2, labOf P L r' = .b n2 → (s.x < r'.x ↔ n1 < n2) := by
    intro s hs hcs hks n1 h1 n2 h2
    rw [RankOK.lt_iff D hs hr' hcs hc' (by rw [hks, hk']) (I.row.rank s hs hcs)
      (I.row.rank r' hr' hc'), h1, h2]
    rfl
  constructor
  · intro hq2
    rcases Nat.lt_or_ge q 2 with h | h
    · have h1 : ¬ (r2.x < r'.x) := fun h' => by
        have := (ord r2 hr2 hc2 hk2 _ hl2 _ hl').mp h'; omega
      have hne : r' ≠ r2 := by intro he; subst he; rw [hl2] at hl'; simp at hl'; omega
      rcases D.disj r' hr' r2 hr2 _ hc' hc2 hne with h' | h'
      · have := T.width_pos hr'; omega
      · have := T.width_pos hr2; omega
    · have hq' : q = 2 := by omega
      subst hq'
      have := RankOK.eq_of_lab D hr' hr2 hc' hc2 (I.row.rank r' hr' hc') (I.row.rank r2 hr2 hc2)
        (by rw [hl', hl2])
      subst this
      exact hx2
  · intro hq3
    rcases Nat.lt_or_ge 3 q with h | h
    · have := (ord r3 hr3 hc3 hk3 _ hl3 _ hl').mpr (by omega)
      omega
    · have hq' : q = 3 := by omega
      subst hq'
      have := RankOK.eq_of_lab D hr' hr3 hc' hc3 (I.row.rank r' hr' hc') (I.row.rank r3 hr3 hc3)
        (by rw [hl', hl3])
      subst this
      omega

end

end Tiling.Rect3
