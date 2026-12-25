module

public import Tiling.Rect3.FollowEvB2
import Lean.Elab.Tactic.Omega

/-!
# The balance at the bottom of the slot of a stack of `B`'s (continued)

On the bottom line `t` of the slot of a stack `S` of `B`'s in a lower branch, the block of `t`
that contains the slot begins at the column left of the slot and ends inside the lower branch.
Its rectangles in row `t - 1` form a run, so by the lemma on widths exactly one rectangle `B`
ends there without a rectangle `B` beginning; this rectangle belongs to `S`. The storage stacks
of the lower branch go on below `t` (`ev_bbot`).
-/

@[expose] public section

namespace Tiling.Rect3

open Tiling

section

variable {P : Plan} {i e q : Nat} {t : Int}

/-- A storage stack of a lower branch does not end on the bottom line of the slot of a stack of
`B`'s. -/
theorem storage_not_last (hP : Valid P) (hs : LSlot P i e q) (hq7 : q < 7)
    (ht : lowerBot P i e q = t) {j : Nat} (hS : IsLower P (t - 1) (.c j)) :
    last P (.c j) ≠ t := by
  obtain ⟨l1, l2⟩ := bbot_lines hs hq7 ht
  obtain ⟨_, ⟨hv, _, hp2⟩, h3⟩ := hS
  simp only [lowBit] at h3
  have hrs := remover_spec P hP hv
  have hlast := last_storage P hP hv
  have hii : remover P j = i := by
    refine lower_step_unique h3 ?_ l1 (by omega)
    rw [hlast] at hp2
    omega
  rw [hii] at hlast
  have hbot : lowerBot P i e q = (base P i + 84) * 2938 + 1356 * (Lb P i + e) + dq q := by
    rw [lowerBot_eq]; unfold slotBot; rw [ite_eq_right (by omega)]
  have hd := dq_values q hq7
  intro hl
  rw [hlast] at hl
  rw [hbot] at ht
  clear hrs hp2 h3 l1 l2 hbot
  rcases hd with h | h | h | h | h | h | h <;> rw [h] at ht <;> omega

end

/-- **The balance at the bottom of the slot of a stack of `B`'s**, and the rectangle of the
stack in the row above the line lies in the block of the slot. -/
theorem ev_bbot {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {i e q : Nat} (hs : LSlot P i e q)
    (hq7 : q < 7) (ht : lowerBot P i e q = t) {a b z : Int} (hb : IsBlock P L t a b)
    (hz : a < z ∧ z < b) (hz1 : xi P (Lb P i + e) (nPlus P i) + slotOff q ≤ z)
    (hz2 : z < xi P (Lb P i + e) (nPlus P i) + slotOff q + 98) :
    Balanced P L (home P) t a b ∧
      ∀ r ∈ L, r.Covers (t - 1) → labOf P L r = .b (7 * (Lb P i + e) + q) → a < r.x ∧ r.x < b := by
  obtain ⟨l1, l2⟩ := bbot_lines hs hq7 ht
  have hs' := hs
  obtain ⟨hi, he, hq, h6⟩ := hs'
  obtain ⟨s, hsd⟩ : ∃ s, s = xi P (Lb P i + e) (nPlus P i) + slotOff q := ⟨_, rfl⟩
  have hw : slotWidth q = 98 := by unfold slotWidth; rw [ite_eq_right (by omega)]
  have hb8 := slot_bounds q hq
  have hxa := xi_add P (Lb P i) e (nPlus P i)
  have hlbx : lbX P i = xi P (Lb P i) (nPlus P i) := rfl
  -- the right end of the lower branch
  obtain ⟨E, hE⟩ : ∃ E, E = lbX P i + 808 * remAt P i - 98 := ⟨_, rfl⟩
  have hsE : s + 98 ≤ E := by
    by_cases h6' : q = 6
    · have := h6 h6'; omega
    · have := hb8.2.2.1 h6'; omega
  have hlbs : lbX P i ≤ s := by omega
  have hslot : ∀ x, s ≤ x → x < s + 98 → region P (x, t - 1) ∧ ¬ region P (x, t) := by
    intro x h1 h2
    constructor
    · exact (lower_slot_iff (x := x) (y := t - 1) hP hs (by omega) (by omega) l1
        (by omega)).mpr (by omega)
    · rw [lower_slot_iff (x := x) (y := t) hP hs (by omega) (by omega) (by omega) l2]
      omega
  have hEhole : ∀ y, (y = t - 1 ∨ y = t) → ¬ region P (E, y) := by
    intro y hy h
    have r0 := lower_rows hi (y := y) (by omega) (by omega)
    rcases zone h with ⟨hl, _⟩ | ⟨_, h1, _⟩ | ⟨hu, h1⟩
    · obtain ⟨i', e', q', hi', he', hq', h6', hx1', hx2', hy1', hy2'⟩ := hl
      have hf := lower_facts (x := E) (y := y) hi' he' hq' h6' hx1' hx2' hy1' hy2'
      have hii : i = i' := lower_step_unique (by omega) (by omega) hy1' hf.2.2.2.2
      subst hii
      omega
    · omega
    · obtain ⟨i', -, -, hi', -, -, -, -, -, -, hy2'⟩ := hu
      have hm := main_of_lower_upper hP hi' (show splitLine P i ≤ y by omega) hy2'
      have := mainL_lt_mainR hP hm.1 hm.2
      omega
  -- the block is the run from the slot to at most the end of the lower branch
  have hsepS : Sep P L t (s - 1) := Or.inr ⟨bbot_left hP hs hq7 ht (Or.inl rfl) (by omega),
    bbot_left hP hs hq7 ht (Or.inr rfl) (by omega)⟩
  have hsepE : Sep P L t E := Or.inr ⟨hEhole _ (Or.inl rfl), hEhole _ (Or.inr rfl)⟩
  have nonsep_slot : ∀ x, s ≤ x → x < s + 98 → ¬ Sep P L t x := by
    intro x h1 h2 hsep
    rcases hsep with ⟨c, hc, _, c2, c3, c4⟩ | ⟨n1, _⟩
    · exact (hslot x h1 h2).2 (T.cell_mem hc c3 c4 c2)
    · exact n1 (hslot x h1 h2).1
  have ha : a = s - 1 := by
    rcases Int.lt_trichotomy a (s - 1) with h | h | h
    · exact absurd hsepS (hb.2.2.2 (s - 1) h (by omega))
    · exact h
    · exact absurd hb.1 (nonsep_slot a (by omega) (by omega))
  subst ha
  have hbE : b ≤ E := by
    apply Classical.byContradiction
    intro h
    exact hb.2.2.2 E (by omega) (by omega) hsepE
  have hbs : s + 98 ≤ b := by
    apply Classical.byContradiction
    intro h
    exact nonsep_slot b (by omega) (by omega) hb.2.1
  -- the cells of the block
  have hcells : ∀ x, s - 1 < x → x < b → region P (x, t - 1) ∧
      (region P (x, t) ↔ ¬ (s ≤ x ∧ x < s + 98)) := by
    intro x h1 h2
    by_cases hx : x < s + 98
    · have := hslot x (by omega) hx
      exact ⟨this.1, ⟨fun h => absurd h this.2, fun h => absurd ⟨by omega, hx⟩ h⟩⟩
    · obtain ⟨e', q', hs', hx1, hx2⟩ := lb_slot_of hi (show lbX P i ≤ x by omega) (by omega)
      have hne : lowerBot P i e' q' ≠ t := by
        intro hbot
        have hr3 := remAt_le P i
        have hinj := lowerBot_inj (P := P) (i := i) hs'.2.2.1 hq (by have := hs'.2.1; omega)
          (by omega) (hbot.trans ht.symm)
        obtain ⟨rfl, rfl⟩ := hinj
        omega
      have i1 := lower_slot_iff hP hs' hx1 hx2 l1 (by omega)
      have i2 := lower_slot_iff hP hs' hx1 hx2 (by omega) l2
      have hns := hb.2.2.2 x (by omega) h2
      have hr : region P (x, t - 1) ∨ region P (x, t) := by
        apply Classical.byContradiction
        intro hn
        exact hns (Or.inr ⟨fun h => hn (Or.inl h), fun h => hn (Or.inr h)⟩)
      have hboth : t < lowerBot P i e' q' := by
        rcases hr with h | h
        · have := i1.mp h; omega
        · exact i2.mp h
      exact ⟨i1.mpr (by omega), ⟨fun _ h => by omega, fun _ => i2.mpr hboth⟩⟩
  obtain ⟨hone, hwid⟩ := run_block hP T D I hb (o1 := s) (o2 := s + 98) ⟨by omega, by omega, hbs⟩
    (fun x h1 h2 => (hcells x h1 h2).1) (fun x h1 h2 => (hcells x h1 h2).2)
  unfold wsum at hwid
  have hw1 := widths_one (cntBetween L (t - 1) .a (s - 1 + 1) b)
    (cntBetween L (t - 1) .b (s - 1 + 1) b) (cntBetween L (t - 1) .c (s - 1 + 1) b)
    (cntBetween L t .a (s - 1 + 1) b) (cntBetween L t .b (s - 1 + 1) b + 1)
    (cntBetween L t .c (s - 1 + 1) b) (by omega) (hone .a) (hone .b) (hone .c)
  -- the rectangles of row `t - 1` in the block belong to stacks of the lower branch
  have low : ∀ r ∈ L, r.Covers (t - 1) → s ≤ r.x → r.x < b →
      IsLower P (t - 1) (labOf P L r) := by
    intro r hr hc hx1 hx2
    obtain ⟨e', q', hs', y1, y2⟩ := lb_slot_of hi (show lbX P i ≤ r.x by omega) (by omega)
    exact lab_lower' hP I hr hc (Int.le_refl _) (by have := T.width_pos hr; omega)
      ⟨i, e', q', hi, hs'.2.1, hs'.2.2.1, hs'.2.2.2, y1, y2, l1,
        (lower_slot_iff hP hs' y1 y2 l1 (by omega)).mp (hcells r.x (by omega) hx2).1⟩
  have nleft : ∀ r ∈ L, r.Covers (t - 1) → r.y + r.h = t → r.x ≠ s - 1 :=
    fun r hr hc he' hx =>
      block_left T hb (Or.inl rfl) hr hc hx (fun h => by unfold PRect.Covers at h; omega)
  -- the ending rectangle `B`
  have hpos : 0 < cntBetween L (t - 1) .b (s - 1 + 1) b := by omega
  unfold cntBetween at hpos
  obtain ⟨rB, hrB, prB⟩ := List.countP_pos_iff.mp hpos
  simp only [decide_eq_true_eq] at prB
  obtain ⟨cB1, kB, xB1, xB2⟩ := prB
  have eB : rB.y + rB.h = t := block_ends D hb hrB cB1 (by omega) xB2
  have hlow := low rB hrB cB1 (by omega) xB2
  have hkB : (labOf P L rB).kind = .b := by rw [(I.row.rank rB hrB cB1).kind, kB]
  have hlabB : labOf P L rB = .b (7 * (Lb P i + e) + q) := by
    have hl := line_end T I hrB cB1 eB
    revert hlow hkB hl
    generalize labOf P L rB = S
    intro hlow hkB hl
    cases S with
    | b n =>
      simp only [Stk.kind, Kd.height] at hl
      rw [lower_line_only_b hP hs hq7 ht hlow hl]
    | c j => simp [Stk.kind] at hkB
    | a k => simp [Stk.kind] at hkB
  have hlast : last P (.b (7 * (Lb P i + e) + q)) = t := by
    have h := (last_lslot hP hs).2
    unfold slotStk at h
    rw [ite_eq_right (by omega)] at h
    rw [h, ht]
  have hrB_uniq : ∀ r ∈ L, r.Covers (t - 1) → labOf P L r = .b (7 * (Lb P i + e) + q) →
      r = rB := fun r hr hc hl => RankOK.eq_of_lab D hr hrB hc cB1 (I.row.rank r hr hc)
        (I.row.rank rB hrB cB1) (by rw [hl, hlabB])
  refine ⟨?_, fun r hr hc hl => by rw [hrB_uniq r hr hc hl]; omega⟩
  -- the balance
  have hN : ∀ K, cN P (home P) t K (s - 1) b = 0 := by
    intro K
    unfold cN
    rw [List.countP_eq_zero]
    intro S hS h
    simp only [decide_eq_true_eq] at h
    have := homes_right_of_lower hP hi l1 l2 (mem_allStk.mp hS).2 h.1
    omega
  intro K
  rw [hN K, cB_block T D hb K, Nat.add_zero]
  cases K with
  | a =>
    -- no rectangle of a lower branch is a signal
    have h0 : cE P L t .a (s - 1) b = 0 := by
      unfold cE
      rw [List.countP_eq_zero]
      intro r hr h
      simp only [decide_eq_true_eq] at h
      obtain ⟨hc, he', hk, _, hx1, hx2⟩ := h
      have := nleft r hr hc he'
      have hkk : (labOf P L r).kind = .a := by rw [(I.row.rank r hr hc).kind, hk]
      exact (low r hr hc (by omega) hx2).1 hkk
    have h1 : cntBetween L (t - 1) .a (s - 1 + 1) b = 0 := by
      unfold cntBetween
      rw [List.countP_eq_zero]
      intro r hr h
      simp only [decide_eq_true_eq] at h
      obtain ⟨hc, hk, hx1, hx2⟩ := h
      have hkk : (labOf P L r).kind = .a := by rw [(I.row.rank r hr hc).kind, hk]
      exact (low r hr hc (by omega) hx2).1 hkk
    rw [h0]
    omega
  | b =>
    -- the one ending rectangle `B` belongs to the stack that ends
    have h0 : cE P L t .b (s - 1) b = 0 := by
      unfold cE
      rw [List.countP_eq_zero]
      intro r hr h
      simp only [decide_eq_true_eq] at h
      obtain ⟨hc, he', hk, hl, hx1, hx2⟩ := h
      have := nleft r hr hc he'
      have hone' := hone .b
      unfold cntBetween at hone'
      have hrr : r = rB := eq_of_countP_le_one D.nodup hone' hr hrB
        (by simp only [decide_eq_true_eq]; exact ⟨hc, hk, by omega, hx2⟩)
        (by simp only [decide_eq_true_eq]; exact ⟨cB1, kB, xB1, xB2⟩)
      subst hrr
      rw [hlabB, hlast] at hl
      exact hl rfl
    have := hone .b
    rw [h0]
    omega
  | c =>
    -- the storage stacks go on
    rw [hw1.2.2, ← cEnd_block T D hb .c]
    unfold cE
    apply List.countP_congr
    intro r hr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨c1, c2, c3, c5, c6⟩
      refine ⟨c1, c2, c3, ?_, c5, c6⟩
      have := nleft r hr c1 c2
      have hlow' := low r hr c1 (by omega) c6
      have hkk : (labOf P L r).kind = .c := by rw [(I.row.rank r hr c1).kind, c3]
      revert hlow' hkk
      generalize labOf P L r = S
      intro hlow' hkk
      cases S with
      | c j => exact storage_not_last hP hs hq7 ht hlow'
      | b n => simp [Stk.kind] at hkk
      | a k => simp [Stk.kind] at hkk
    · rintro ⟨c1, c2, c3, _, c5, c6⟩
      exact ⟨c1, c2, c3, c5, c6⟩

end Tiling.Rect3
