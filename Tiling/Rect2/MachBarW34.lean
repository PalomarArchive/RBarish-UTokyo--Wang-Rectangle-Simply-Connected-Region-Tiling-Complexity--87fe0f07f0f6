module

public import Tiling.Rect2.MachBarW2b
import Lean.Elab.Tactic.Omega

/-!
# A bar and a second rectangle: the time of the greatest height and the removed cells

* Window `3`: `(0, i, 0, 0)` if some time up to `L` has a longer label than the time `i`, or a
  label of the same length at an earlier time (`w3_exact`). The other times are the time of the
  greatest height (`IsTop`).
* Window `4`: `(0, x, y, 0)` if the round removes the cell `(x, y)`: the row of the least short
  cell, if there is a short row; otherwise the tile selected at the point of the walk at the
  time of the greatest height, if it lies in the component. `(1, 0, 0, 0)` if the selected tile is
  defined and lies in the component (`w4_exact`).

The selected tile is read from the code `c` of the last syllable of the label and from the side
of the point on which the cells of the component lie (`SelBranchW`, `selBranchW_iff`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## The last syllable -/

theorem last_of_codeAt {m s : Nat} {g : FP m s} {e c : Nat} (he : g.len = e + 1)
    (hc : codeAt g e = some c) :
    g.last = some (if c < m then (true, c) else (false, c - m)) := by
  obtain ⟨w, hw⟩ := g
  unfold FP.len at he
  unfold codeAt at hc
  unfold FP.last
  dsimp only at he hc ⊢
  cases w with
  | nil => simp at he
  | cons x rest =>
    simp only [List.length_cons] at he
    rw [show e = rest.length by omega, reverse_cons_getElem?_length] at hc
    simp only [Option.map_some, Option.some.injEq] at hc
    obtain ⟨h1, h2, _, _⟩ := hw
    obtain ⟨b, x2⟩ := x
    simp only [List.head?_cons, Option.some.injEq]
    cases b
    · simp only [sylCode, per] at hc h1 h2
      rw [ite_eq_right (by simp at hc; omega)]
      simp at hc
      exact Prod.ext rfl (by dsimp only; omega)
    · simp only [sylCode, per] at hc h1 h2
      simp at hc
      rw [ite_eq_left (by omega)]
      exact Prod.ext rfl (by dsimp only; omega)

/-- The side of a point of the walk on which the cells of the component lie. -/
noncomputable def inNEB (C : Cell → Prop) (p : Cell) : Bool := by
  classical exact decide (C p)

theorem inNEB_iff (C : Cell → Prop) (p : Cell) : inNEB C p = true ↔ C p := by
  classical
  unfold inNEB
  exact decide_eq_true_iff

/-- The tile selected at the time `i`. -/
noncomputable def selQ (m r s : Nat) (D : Cell → Prop) (c₀ : Cell) (i : Nat) :
    Option (Nat × Nat × Cell) :=
  selTile r (inNEB (comp D c₀) (bwalk (comp D c₀) c₀ i)) (bwalk (comp D c₀) c₀ i).1
    (bwalk (comp D c₀) c₀ i).2 (blab m s (comp D c₀) c₀ i)

/-! ## The selected tile on words -/

/-- The cells of the rectangle `wd × ht` at `(ax, ay)` are in the window `1`. -/
def InsideW (w : Word) (L ax ay wd ht : Nat) : Prop :=
  ∀ t, t < wd → ∀ t', t' < ht → ax + t ≤ L ∧ ay + t' ≤ L ∧ WBit w L 1 0 (ax + t) (ay + t') 0

/-- The four forms of the selected tile at the point `(vx, vy)` with the code `c` of the last
syllable: the rectangle `wd × ht` at `(ax, ay)` satisfies `P`. -/
def SelBranchW (m r s : Nat) (w : Word) (L vx vy c : Nat) (P : Nat → Nat → Nat → Nat → Prop) :
    Prop :=
  (WBit w L 1 0 vx vy 0 ∧ c < m ∧ c ≤ vx ∧ P (vx - c) vy m 1) ∨
  (¬ WBit w L 1 0 vx vy 0 ∧ c < m ∧ c ≤ vx ∧ 1 ≤ vy ∧ P (vx - c) (vy - 1) m 1) ∨
  (WBit w L 1 0 vx vy 0 ∧ m < c ∧ c - m ≤ vy ∧ P vx (vy - (c - m)) r s) ∨
  (¬ WBit w L 1 0 vx vy 0 ∧ m < c ∧ r ≤ vx ∧ c - m ≤ vy ∧ P (vx - r) (vy - (c - m)) r s)

theorem insideW_iff {w : Word} {L : Nat} {C : Cell → Prop}
    (hC : ∀ x y : Nat, x ≤ L → y ≤ L → (WBit w L 1 0 x y 0 ↔ C ((x : Int), (y : Int))))
    (hCL : ∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) (ax ay wd ht : Nat) :
    InsideW w L ax ay wd ht ↔ ∀ c, Covers (wd, ht, ((ax : Int), (ay : Int))) c → C c := by
  constructor
  · intro h c hc
    unfold Covers InRect at hc
    dsimp only at hc
    obtain ⟨h1, h2, h3⟩ := h (c.1 - ax).toNat (by omega) (c.2 - ay).toNat (by omega)
    have := (hC _ _ h1 h2).mp h3
    rwa [show ((((ax + (c.1 - ax).toNat : Nat) : Int), ((ay + (c.2 - ay).toNat : Nat) : Int)) :
      Cell) = c from Prod.ext (by dsimp only; omega) (by dsimp only; omega)] at this
  · intro h t ht t' ht'
    have hc := h (((ax + t : Nat) : Int), ((ay + t' : Nat) : Int)) (by
      unfold Covers InRect; dsimp only; omega)
    have := hCL _ hc
    dsimp only at this
    exact ⟨by omega, by omega, (hC _ _ (by omega) (by omega)).mpr hc⟩

/-- **The selected tile on words.** Let the window `1` show the set `C` of cells with positive
coordinates below `L`, let `g` have `e + 1` syllables, the last one with the code `c`, and let
the condition `X` on rectangles hold only for rectangles inside `C` when it holds for natural
anchors. Then the branch of the selected tile with the property `InsideW ∧ X` exists exactly if
the selected tile is defined, lies in `C`, and satisfies `X`. -/
theorem selBranchW_iff {m r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r) {w : Word} {L : Nat}
    {C : Cell → Prop}
    (hC : ∀ x y : Nat, x ≤ L → y ≤ L → (WBit w L 1 0 x y 0 ↔ C ((x : Int), (y : Int))))
    (hCL : ∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) {g : FP m s} {e c vx vy : Nat}
    (he : g.len = e + 1) (hc : codeAt g e = some c) (hvx : vx ≤ L) (hvy : vy ≤ L)
    (X : Nat → Nat → Nat → Nat → Prop) :
    SelBranchW m r s w L vx vy c (fun ax ay wd ht => InsideW w L ax ay wd ht ∧ X ax ay wd ht) ↔
      ∃ Q, selTile r (inNEB C ((vx : Int), (vy : Int))) (vx : Int) (vy : Int) g = some Q ∧
        (∀ c', Covers Q c' → C c') ∧ X Q.2.2.1.toNat Q.2.2.2.toNat Q.1 Q.2.1 := by
  have hcb := codeAt_bound hc
  have hlast := last_of_codeAt he hc
  have hins := insideW_iff hC hCL
  have hinNE := inNEB_iff C ((vx : Int), (vy : Int))
  have hv := hC vx vy hvx hvy
  unfold selTile
  rw [hlast]
  unfold SelBranchW
  -- a rectangle inside `C` has an anchor with positive coordinates
  have anc : ∀ (wd ht : Nat) (p : Cell), 0 < wd → 0 < ht →
      (∀ c', Covers (wd, ht, p) c' → C c') → 1 ≤ p.1 ∧ 1 ≤ p.2 := fun wd ht p h1 h2 h => by
    have := hCL p (h p (by unfold Covers InRect; dsimp only; omega))
    omega
  by_cases hcm : c < m
  · rw [ite_eq_left hcm]
    dsimp only
    by_cases hin : C ((vx : Int), (vy : Int))
    · have hb : inNEB C ((vx : Int), (vy : Int)) = true := hinNE.mpr hin
      rw [hb]
      simp only [ite_true, Option.some.injEq, exists_eq_left']
      constructor
      · rintro (⟨_, _, hcv, hI, hX⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩)
        · rw [hins] at hI
          refine ⟨by rwa [show ((vx - c : Nat) : Int) = (vx : Int) - c by omega] at hI, ?_⟩
          rwa [show ((vx : Int) - c).toNat = vx - c by omega, show ((vy : Int)).toNat = vy by omega]
        · exact absurd (hv.mpr hin) h
        · omega
        · exact absurd (hv.mpr hin) h
      · rintro ⟨hI, hX⟩
        have ha := anc m 1 _ (by omega) (by omega) hI
        dsimp only at ha hX
        refine Or.inl ⟨hv.mpr hin, hcm, by omega, ?_, ?_⟩
        · rw [hins, show ((vx - c : Nat) : Int) = (vx : Int) - c by omega]; exact hI
        · rwa [show ((vx : Int) - c).toNat = vx - c by omega,
            show ((vy : Int)).toNat = vy by omega] at hX
    · have hb : inNEB C ((vx : Int), (vy : Int)) = false := by
        cases h : inNEB C ((vx : Int), (vy : Int))
        · rfl
        · exact absurd (hinNE.mp h) hin
      rw [hb]
      simp only [Bool.false_eq_true, ite_false, Option.some.injEq, exists_eq_left']
      constructor
      · rintro (⟨h, _⟩ | ⟨_, _, hcv, hvy1, hI, hX⟩ | ⟨h, _⟩ | ⟨_, h, _⟩)
        · exact absurd (hv.mp h) hin
        · rw [hins] at hI
          refine ⟨by rwa [show ((vx - c : Nat) : Int) = (vx : Int) - c by omega,
            show ((vy - 1 : Nat) : Int) = (vy : Int) - 1 by omega] at hI, ?_⟩
          rwa [show ((vx : Int) - c).toNat = vx - c by omega,
            show ((vy : Int) - 1).toNat = vy - 1 by omega]
        · exact absurd (hv.mp h) hin
        · omega
      · rintro ⟨hI, hX⟩
        have ha := anc m 1 _ (by omega) (by omega) hI
        dsimp only at ha hX
        refine Or.inr (Or.inl ⟨fun h => hin (hv.mp h), hcm, by omega, by omega, ?_, ?_⟩)
        · rw [hins, show ((vx - c : Nat) : Int) = (vx : Int) - c by omega,
            show ((vy - 1 : Nat) : Int) = (vy : Int) - 1 by omega]; exact hI
        · rwa [show ((vx : Int) - c).toNat = vx - c by omega,
            show ((vy : Int) - 1).toNat = vy - 1 by omega] at hX
  · rw [ite_eq_right hcm]
    dsimp only
    have hmc : m < c := by omega
    by_cases hin : C ((vx : Int), (vy : Int))
    · have hb : inNEB C ((vx : Int), (vy : Int)) = true := hinNE.mpr hin
      rw [hb]
      simp only [ite_true, Option.some.injEq, exists_eq_left']
      constructor
      · rintro (⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, _, hcv, hI, hX⟩ | ⟨h, _⟩)
        · omega
        · exact absurd (hv.mpr hin) h
        · rw [hins] at hI
          refine ⟨by rwa [show ((vy - (c - m) : Nat) : Int) = (vy : Int) - ((c - m : Nat) : Int)
            by omega] at hI, ?_⟩
          rwa [show ((vx : Int)).toNat = vx by omega,
            show ((vy : Int) - ((c - m : Nat) : Int)).toNat = vy - (c - m) by omega]
        · exact absurd (hv.mpr hin) h
      · rintro ⟨hI, hX⟩
        have ha := anc r s _ (by omega) (by omega) hI
        dsimp only at ha hX
        refine Or.inr (Or.inr (Or.inl ⟨hv.mpr hin, hmc, by omega, ?_, ?_⟩))
        · rw [hins, show ((vy - (c - m) : Nat) : Int) = (vy : Int) - ((c - m : Nat) : Int)
            by omega]; exact hI
        · rwa [show ((vx : Int)).toNat = vx by omega,
            show ((vy : Int) - ((c - m : Nat) : Int)).toNat = vy - (c - m) by omega] at hX
    · have hb : inNEB C ((vx : Int), (vy : Int)) = false := by
        cases h : inNEB C ((vx : Int), (vy : Int))
        · rfl
        · exact absurd (hinNE.mp h) hin
      rw [hb]
      simp only [Bool.false_eq_true, ite_false, Option.some.injEq, exists_eq_left']
      constructor
      · rintro (⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, _, hrv, hcv, hI, hX⟩)
        · exact absurd (hv.mp h) hin
        · omega
        · exact absurd (hv.mp h) hin
        · rw [hins] at hI
          refine ⟨by rwa [show ((vx - r : Nat) : Int) = (vx : Int) - r by omega,
            show ((vy - (c - m) : Nat) : Int) = (vy : Int) - ((c - m : Nat) : Int) by omega] at hI,
            ?_⟩
          rwa [show ((vx : Int) - r).toNat = vx - r by omega,
            show ((vy : Int) - ((c - m : Nat) : Int)).toNat = vy - (c - m) by omega]
      · rintro ⟨hI, hX⟩
        have ha := anc r s _ (by omega) (by omega) hI
        dsimp only at ha hX
        refine Or.inr (Or.inr (Or.inr ⟨fun h => hin (hv.mp h), hmc, by omega, by omega, ?_, ?_⟩))
        · rw [hins, show ((vx - r : Nat) : Int) = (vx : Int) - r by omega,
            show ((vy - (c - m) : Nat) : Int) = (vy : Int) - ((c - m : Nat) : Int) by omega]
          exact hI
        · rwa [show ((vx : Int) - r).toNat = vx - r by omega,
            show ((vy : Int) - ((c - m : Nat) : Int)).toNat = vy - (c - m) by omega] at hX

end Tiling.Rect2
