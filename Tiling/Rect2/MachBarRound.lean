module

public import Tiling.Rect2.MachBarW4b
import Lean.Elab.Tactic.Omega

/-!
# A bar and a second rectangle: one round of the machine

`barStepW m r s` computes the windows `0` to `4` one after the other and then writes the new
data part (`resetF`): the cells that are not removed, and the flag at the position `1`, which is
set if it was set or the round rejects. A round keeps the length of the word and is computed in
polynomial time (`polyTime_barStepW`). `barStepW_spec` describes its result on a word with the
layout: the cells of the result are the cells of the input outside the window `4`, and the
flag records a rejection: no short row, a cell, and no selected tile inside the component.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-- The new data part at the position `j`, read on the word after the windows. -/
def ResetW (w : Word) (L j : Nat) : Prop :=
  (j = 1 ∧ (w[1]? = some true ∨ (¬ WBit w L 0 2 0 0 0 ∧
    (∃ x, x < L + 1 ∧ ∃ y, y < L + 1 ∧ InSW w L x y) ∧ ¬ WBit w L 4 1 0 0 0))) ∨
  (∃ x, x < L + 1 ∧ ∃ y, y < L + 1 ∧ j = 2 * pair x y ∧ InSW w L x y ∧ ¬ WBit w L 4 0 x y 0)

/-- **The formula of the new data part**, in the variables `j` and `L`. -/
def resetF : Fm 2 :=
  .or (.and (Fm.eq (.var 0) (.const 1))
      (.or (Fm.one (.const 1))
        (.and (notWinF 0 (.var 1) (.const 2) (.const 0) (.const 0) (.const 0))
          (.and (Fm.ex2 (.add (.var 1) (.const 1)) (inSF (.var 3) (.var 1) (.var 0)))
            (notWinF 4 (.var 1) (.const 1) (.const 0) (.const 0) (.const 0))))))
    (Fm.ex2 (.add (.var 1) (.const 1))
      (.and (Fm.eq (.var 2) (.mul (.const 2) (pairE (.var 1) (.var 0))))
        (.and (inSF (.var 3) (.var 1) (.var 0)) (notWinF 4 (.var 3) (.const 0) (.var 1) (.var 0)
          (.const 0)))))

theorem eval_resetF (w : Word) (L j : Nat) :
    resetF.eval w (extend j (fun _ => L)) ↔ ResetW w L j := by
  simp only [resetF, ResetW, Fm.eval_or, Fm.eval_and, Fm.eval_eq, Fm.eval_one, Fm.eval_ex2,
    eval_inSF, eval_notWinF, eval_pairE, NumExpr.eval, extend_zero, extend_at_one, extend_at_two,
    extend_at_three]

/-- **One round of the machine for the bar `m × 1` and the slab `r × s`.** -/
def barStepW (m r s : Nat) (v : Word) : Word :=
  resetW 5 resetF (winFix 5 4 (w4Body m r s) (winFix 5 3 w3Body (winFix 5 2 (w2Body m s)
    (winFix 5 1 w1Body (winFix 5 0 (w0Body m r) v)))))

theorem polyTime_barStepW (m r s : Nat) : PolyTime (barStepW m r s) := by
  have h : PolyTime (fun v => resetW 5 resetF (winFix 5 4 (w4Body m r s) (winFix 5 3 w3Body
      (winFix 5 2 (w2Body m s) (winFix 5 1 w1Body (winFix 5 0 (w0Body m r) v)))))) :=
    polyTime_comp (polyTime_resetW _ _) (polyTime_comp (polyTime_winFix _ _ _)
      (polyTime_comp (polyTime_winFix _ _ _) (polyTime_comp (polyTime_winFix _ _ _)
        (polyTime_comp (polyTime_winFix _ _ _) (polyTime_winFix _ _ _)))))
  exact h

theorem length_barStepW (m r s : Nat) (v : Word) : (barStepW m r s v).length = v.length := by
  unfold barStepW winFix
  rw [length_resetW, length_growFix, length_growFix, length_growFix, length_growFix,
    length_growFix]

/-- A window that is not changed keeps its bits. -/
theorem keep_wbit {u w : Word} {L k : Nat} (hag : Agree (InWin L k) u w) {k' : Nat} (hk : k' ≠ k)
    {T : Nat → Nat → Nat → Nat → Prop}
    (h : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit u L k' a b c d ↔ T a b c d)) :
    ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit w L k' a b c d ↔ T a b c d) :=
  fun a b c d ha hb hc hd => (hag.wbit (inWin_ne (inWin_wpos ha hb hc hd) (Ne.symm hk))).trans
    (h a b c d ha hb hc hd)

/-- A window that is empty and not changed stays empty. -/
theorem keep_zero {u w : Word} {L k : Nat} (hag : Agree (InWin L k) u w) {k' : Nat} (hk : k' ≠ k)
    (h : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit u L k' a b c d) :
    ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit w L k' a b c d :=
  fun a b c d ha hb hc hd hw => h a b c d ha hb hc hd
    ((hag.wbit (inWin_ne (inWin_wpos ha hb hc hd) (Ne.symm hk))).mp hw)

/-- **The result of a round.** On a word with the layout whose data part shows `D`, a round
gives a word with the layout; its cells are the cells of `D` that are not removed, and its flag
is set if it was set or the round rejects. -/
theorem barStepW_spec {m r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r) {v : Word} {L : Nat}
    (hlaid : Laid 5 L v) (hL : 2 ≤ L) (hmsL : m + s ≤ L) :
    Laid 5 L (barStepW m r s v) ∧
    (∀ x y : Nat, InSW (barStepW m r s v) L x y ↔
      InSW v L x y ∧ ¬ T4 m r s (dataCells v L) L 0 x y 0) ∧
    ((barStepW m r s v)[1]? = some true ↔ v[1]? = some true ∨
      (¬ HasShortS m r (dataCells v L) ∧ (∃ c, dataCells v L c) ∧
        ¬ SelS m r s (dataCells v L) L false 0 0)) := by
  have hR : ReadsSet v L (dataCells v L) := readsSet_data (by rw [hlaid.1]; omega)
  have hpos : PosCells (dataCells v L) := posCells_wordCells _
  have hz : ∀ k a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit v L k a b c d :=
    fun _ _ _ _ _ _ _ _ _ => hlaid.zero
  have nd : ∀ k j, j < L → ¬ InWin L k j := fun _ _ hj => not_inWin_of_lt hj
  -- window 0
  obtain ⟨ag0, ex0⟩ := w0_exact (K := 5) (by omega) m r hlaid hR hpos
  generalize hv1 : winFix 5 0 (w0Body m r) v = v1 at ag0 ex0
  have hl1 : v1.length = L + 5 * quads L := ag0.1.trans hlaid.1
  have hR1 := hR.of_agree ag0 (nd 0)
  -- window 1
  obtain ⟨ag1, ex1⟩ := w1_exact (K := 5) (by omega) m r hl1 (keep_zero ag0 (by omega) (hz 1))
    hR1 hpos ex0
  generalize hv2 : winFix 5 1 w1Body v1 = v2 at ag1 ex1
  have hl2 : v2.length = L + 5 * quads L := ag1.1.trans hl1
  have hR2 := hR1.of_agree ag1 (nd 1)
  have e0₂ := keep_wbit ag1 (by omega) ex0
  -- window 2
  obtain ⟨ag2, ex2⟩ := w2_exact (K := 5) (by omega) hm hs hl2
    (keep_zero ag1 (by omega) (keep_zero ag0 (by omega) (hz 2))) hR2 hpos hmsL
    (fun x y hx hy => by
      rw [e0₂ 0 x y 0 (by omega) hx hy (by omega)]
      unfold T0
      constructor
      · rintro ⟨_, ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩
        · exact h
        · omega
        · omega
      · intro h; exact ⟨rfl, Or.inl ⟨rfl, h⟩⟩)
    (fun x y hx hy => by
      rw [ex1 0 x y 0 (by omega) hx hy (by omega)]
      unfold T1
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨rfl, rfl, h⟩⟩)
  generalize hv3 : winFix 5 2 (w2Body m s) v2 = v3 at ag2 ex2
  have hl3 : v3.length = L + 5 * quads L := ag2.1.trans hl2
  -- window 3
  obtain ⟨ag3, ex3⟩ := w3_exact (K := 5) (m := m) (s := s) (by omega) (by omega) hl3
    (keep_zero ag2 (by omega) (keep_zero ag1 (by omega) (keep_zero ag0 (by omega) (hz 3)))) ex2
  generalize hv4 : winFix 5 3 w3Body v3 = v4 at ag3 ex3
  have hl4 : v4.length = L + 5 * quads L := ag3.1.trans hl3
  have hR4 := ((hR2.of_agree ag2 (nd 2)).of_agree ag3 (nd 3))
  -- window 4
  obtain ⟨ag4, ex4⟩ := w4_exact (K := 5) (m := m) (r := r) (s := s) (by omega) hm hs hr hl4
    (keep_zero ag3 (by omega) (keep_zero ag2 (by omega) (keep_zero ag1 (by omega)
      (keep_zero ag0 (by omega) (hz 4))))) hR4 hpos hL hmsL
    (keep_wbit ag3 (by omega) (keep_wbit ag2 (by omega) e0₂))
    (keep_wbit ag3 (by omega) (keep_wbit ag2 (by omega) ex1))
    (keep_wbit ag3 (by omega) ex2) ex3
  generalize hv5 : winFix 5 4 (w4Body m r s) v4 = v5 at ag4 ex4
  have hl5 : v5.length = L + 5 * quads L := ag4.1.trans hl4
  have hR5 := hR4.of_agree ag4 (nd 4)
  have hout : barStepW m r s v = resetW 5 resetF v5 := by
    rw [← hv5, ← hv4, ← hv3, ← hv2, ← hv1]; rfl
  rw [hout]
  -- facts of the last word
  have f0 := keep_wbit ag4 (by omega) (keep_wbit ag3 (by omega) (keep_wbit ag2 (by omega) e0₂))
  have bit1 : v5[1]? = v[1]? := by
    rw [ag4.getElem (nd 4 1 (by omega)), ag3.getElem (nd 3 1 (by omega)),
      ag2.getElem (nd 2 1 (by omega)), ag1.getElem (nd 1 1 (by omega)),
      ag0.getElem (nd 0 1 (by omega))]
  have hhs : WBit v5 L 0 2 0 0 0 ↔ HasShortS m r (dataCells v L) := by
    rw [f0 2 0 0 0 (by omega) (by omega) (by omega) (by omega)]
    unfold T0 HasShortS
    constructor
    · rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h⟩⟩
      · omega
      · omega
      · exact h
    · intro h; exact ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl, h⟩)⟩
  have hsel : WBit v5 L 4 1 0 0 0 ↔ SelS m r s (dataCells v L) L false 0 0 := by
    rw [ex4 1 0 0 0 (by omega) (by omega) (by omega) (by omega)]
    unfold T4
    constructor
    · rintro (⟨h, _⟩ | ⟨_, _, _, _, h⟩)
      · omega
      · exact h
    · intro h; exact Or.inr ⟨rfl, rfl, rfl, rfl, h⟩
  have hcells : (∃ x, x < L + 1 ∧ ∃ y, y < L + 1 ∧ InSW v5 L x y) ↔ ∃ c, dataCells v L c := by
    constructor
    · rintro ⟨x, _, y, _, h⟩; exact ⟨_, (hR5 x y).mp h⟩
    · rintro ⟨c, hc⟩
      obtain ⟨x, y, rfl, _, _, hx, hy⟩ := hR.bound hpos hc
      exact ⟨x, by omega, y, by omega, (hR5 x y).mpr hc⟩
  refine ⟨laid_resetW 5 resetF hl5, fun x y => ?_, ?_⟩
  · unfold InSW
    rw [resetW_bit 5 resetF hl5, eval_resetF]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      rcases h5 with ⟨he, _⟩ | ⟨x', hx', y', hy', he, hin, hn⟩
      · have := pair_ge x y; omega
      · obtain ⟨rfl, rfl⟩ := pair_inj (Nat.eq_of_mul_eq_mul_left (by omega) he)
        refine ⟨(hR x y).mpr ((hR5 x y).mp hin), fun hT => hn ?_⟩
        exact (ex4 0 x y 0 (by omega) (by omega) (by omega) (by omega)).mpr hT
    · rintro ⟨⟨h1, h2, h3, h4⟩, hT⟩
      have hin : InSW v L x y := ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, h3, h3, Or.inr ⟨x, by have := pair_ge x y; omega, y,
        by have := pair_ge x y; omega, rfl, (hR5 x y).mpr ((hR x y).mp hin), fun hw => hT ?_⟩⟩
      exact (ex4 0 x y 0 (by omega) (by have := pair_ge x y; omega)
        (by have := pair_ge x y; omega) (by omega)).mp hw
  · rw [resetW_bit 5 resetF hl5, eval_resetF]
    unfold ResetW
    rw [bit1, hhs, hsel, hcells]
    constructor
    · rintro ⟨_, ⟨_, h⟩ | ⟨x, _, y, _, he, _⟩⟩
      · exact h
      · omega
    · intro h; exact ⟨by omega, Or.inl ⟨rfl, h⟩⟩

end Tiling.Rect2
