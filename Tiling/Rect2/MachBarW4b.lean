module

public import Tiling.Rect2.MachBarW4
import Lean.Elab.Tactic.Omega

/-!
# A bar and a second rectangle: the window of the removed cells is exact

`w4_exact`: after its fixed point, the window `4` holds `(0, x, y, 0)` exactly for the cells
`(x, y)` that the round removes (the row of the least short cell if there is a short row,
otherwise the selected tile if it lies in the component) and `(1, 0, 0, 0)` exactly if the
selected tile is defined and lies in the component.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-- `D` has a cell in a short row. -/
def HasShortS (m r : Nat) (D : Cell → Prop) : Prop := ∃ e, D e ∧ ShortCell m r D e

/-- The cell `(x, y)` lies in the row of the least short cell. -/
def RemShortS (m r : Nat) (D : Cell → Prop) (x y : Nat) : Prop :=
  HasShortS m r D ∧ ∃ c', IsLeastShort m r D c' ∧ ∃ v, v < r ∧ 1 ≤ v ∧
    IsRow D c'.1 c'.2 (v * m) ∧ rowSet c'.1 c'.2 (v * m) ((x : Int), (y : Int))

/-- The tile selected at the time of the greatest height is defined and lies in the component
of the least cell, and contains `(x, y)` if `rem`. -/
def SelS (m r s : Nat) (D : Cell → Prop) (L : Nat) (rem : Bool) (x y : Nat) : Prop :=
  ∃ c₀, IsLeastCell D c₀ ∧ ∃ i, IsTop (blab m s (comp D c₀) c₀) L i ∧ ∃ Q,
    selQ m r s D c₀ i = some Q ∧ (∀ c, Covers Q c → comp D c₀ c) ∧
    (rem = true → Q.2.2.1.toNat ≤ x ∧ x < Q.2.2.1.toNat + Q.1 ∧ Q.2.2.2.toNat ≤ y ∧
      y < Q.2.2.2.toNat + Q.2.1)

/-- The meaning of the window `4`. -/
def T4 (m r s : Nat) (D : Cell → Prop) (L a b c d : Nat) : Prop :=
  (a = 0 ∧ d = 0 ∧ (RemShortS m r D b c ∨ (¬ HasShortS m r D ∧ SelS m r s D L true b c))) ∨
  (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ SelS m r s D L false 0 0)

section exact

variable {m r s : Nat} {w : Word} {L : Nat} {D : Cell → Prop}

theorem remShortW_iff (hR : ReadsSet w L D) (hpos : PosCells D)
    (h0 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit w L 0 a b c d ↔ T0 m r D a b c d))
    (hL1 : 2 ≤ L) (x y : Nat) : RemShortW m r w L x y ↔ RemShortS m r D x y := by
  have hhs : WBit w L 0 2 0 0 0 ↔ HasShortS m r D := by
    rw [h0 2 0 0 0 (by omega) (by omega) (by omega) (by omega)]
    unfold T0 HasShortS
    constructor
    · rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h⟩⟩
      · omega
      · omega
      · exact h
    · intro h; exact ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl, h⟩)⟩
  have hnls : ∀ x' y' : Nat, x' ≤ L → y' ≤ L → (¬ WBit w L 0 1 x' y' 0 ↔
      ∀ d, D d → ShortCell m r D d → ¬ Before d ((x' : Int), (y' : Int))) := by
    intro x' y' hx hy
    rw [h0 1 x' y' 0 (by omega) hx hy (by omega)]
    unfold T0
    constructor
    · intro h d hd hs hb
      exact h ⟨rfl, Or.inr (Or.inl ⟨rfl, d, hd, hs, hb⟩)⟩
    · rintro h ⟨_, ⟨h1, _⟩ | ⟨_, d, hd, hs, hb⟩ | ⟨h1, _⟩⟩
      · omega
      · exact h d hd hs hb
      · omega
  unfold RemShortW RemShortS
  rw [hhs]
  constructor
  · rintro ⟨hh, x', hx', y', hy', hin, hsh, hnl, v, hv, hv1, hrow, hyy, h1, h2⟩
    have hD := (hR x' y').mp hin
    have hb := (hpos _ hD)
    dsimp only at hb
    refine ⟨hh, _, ⟨hD, (shortW_iff hR hpos x' y').mp hsh,
      (hnls x' y' (by omega) (by omega)).mp hnl⟩, v, hv, hv1,
      (rowW_iff hR (by omega) y' (v * m)).mp hrow, ?_⟩
    unfold rowSet; dsimp only; omega
  · rintro ⟨hh, c', ⟨hD, hsh, hnl⟩, v, hv, hv1, hrow, hset⟩
    obtain ⟨x', y', rfl, hx1, _, hx', hy'⟩ := hR.bound hpos hD
    unfold rowSet at hset
    dsimp only at hset hrow
    refine ⟨hh, x', by omega, y', by omega, (hR x' y').mpr hD, (shortW_iff hR hpos x' y').mpr hsh,
      (hnls x' y' (by omega) (by omega)).mpr hnl, v, hv, hv1, (rowW_iff hR hx1 y' (v * m)).mpr hrow,
      by omega, by omega, by omega⟩

theorem selW_iff (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r) (hR : ReadsSet w L D) (hpos : PosCells D)
    (hL1 : 1 ≤ L) (hmsL : m + s ≤ L)
    (h1 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit w L 1 a b c d ↔ T1 D a b c d))
    (h2 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit w L 2 a b c d ↔ T2 m s D a b c d))
    (h3 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit w L 3 a b c d ↔ T3 m s D L a b c d))
    (rem : Bool) (x y : Nat) : SelW m r s w L rem x y ↔ SelS m r s D L rem x y := by
  -- the cells of the component on the word
  have readC : ∀ {c₀}, IsLeastCell D c₀ → ∀ x y : Nat, x ≤ L → y ≤ L →
      (WBit w L 1 0 x y 0 ↔ comp D c₀ ((x : Int), (y : Int))) := by
    intro c₀ hc₀ x y hx hy
    rw [h1 0 x y 0 (by omega) hx hy (by omega)]
    constructor
    · rintro ⟨_, _, c₁, hc₁, h⟩; rwa [hc₀.unique hc₁]
    · exact fun h => ⟨rfl, rfl, c₀, hc₀, h⟩
  have hCL : ∀ {c₀}, ∀ c, comp D c₀ c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L := by
    intro c₀ c hc
    obtain ⟨x, y, rfl, h1, h2, h3, h4⟩ := hR.bound hpos (comp_mem hc)
    dsimp only; omega
  have walkI : ∀ {c₀}, IsLeastCell D c₀ → ∀ i vx vy : Nat, i ≤ L → vx ≤ L → vy ≤ L →
      (WBit w L 2 0 i vx vy ↔ bwalk (comp D c₀) c₀ i = ((vx : Int), (vy : Int))) := by
    intro c₀ hc₀ i vx vy hi hx hy
    rw [h2 0 i vx vy (by omega) hi hx hy]
    constructor
    · rintro ⟨c₁, hc₁, ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩
      · rwa [hc₀.unique hc₁]
      · omega
      · omega
    · exact fun h => ⟨c₀, hc₀, Or.inl ⟨rfl, h⟩⟩
  have labI : ∀ {c₀}, IsLeastCell D c₀ → ∀ i k c : Nat, i ≤ L → k ≤ L → c ≤ L →
      (WBit w L 2 2 i k c ↔ codeAt (blab m s (comp D c₀) c₀ i) k = some c) := by
    intro c₀ hc₀ i k c hi hk hc
    rw [h2 2 i k c (by omega) hi hk hc]
    constructor
    · rintro ⟨c₁, hc₁, ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩⟩
      · omega
      · omega
      · rwa [hc₀.unique hc₁]
    · exact fun h => ⟨c₀, hc₀, Or.inr (Or.inr ⟨rfl, h⟩)⟩
  have topI : ∀ {c₀}, IsLeastCell D c₀ → ∀ i : Nat, i ≤ L →
      (¬ WBit w L 3 0 i 0 0 ↔ IsTop (blab m s (comp D c₀) c₀) L i) := by
    intro c₀ hc₀ i hi
    rw [h3 0 i 0 0 (by omega) hi (by omega) (by omega)]
    exact top_iff hc₀ hi
  have sel := fun {c₀} (hc₀ : IsLeastCell D c₀) {g : FP m s} {e c vx vy : Nat}
    (he : g.len = e + 1) (hc : codeAt g e = some c) (hvx : vx ≤ L) (hvy : vy ≤ L) =>
    selBranchW_iff (r := r) hm hs hr (readC hc₀) hCL he hc hvx hvy
      (fun ax ay wd ht => rem = true → ax ≤ x ∧ x < ax + wd ∧ ay ≤ y ∧ y < ay + ht)
  constructor
  · rintro ⟨i, hi, htop, e, he, hdep, c, hc, hlab, vx, hvx, vy, hvy, hwalk, hbr⟩
    obtain ⟨c₀, hc₀, hlen⟩ := (dep_iff hL1 h2 (by omega) (by omega)).mp hdep
    have hcode := (labI hc₀ i e c (by omega) (by omega) (by omega)).mp hlab
    have hw := (walkI hc₀ i vx vy (by omega) (by omega) (by omega)).mp hwalk
    obtain ⟨Q, hQ, hQC, hX⟩ := (sel hc₀ hlen hcode (by omega) (by omega)).mp hbr
    refine ⟨c₀, hc₀, i, (topI hc₀ i (by omega)).mp htop, Q, ?_, hQC, hX⟩
    unfold selQ
    rw [hw]
    exact hQ
  · rintro ⟨c₀, hc₀, i, htop, Q, hQ, hQC, hX⟩
    have hi := htop.1
    have hlenle := len_blab_le (m := m) (s := s) (comp D c₀) c₀ i
    obtain ⟨vx, vy, hw, _, hvx, _, hvy⟩ := bwalk_coords (L := L) hR hpos hc₀ i
    unfold selQ at hQ
    rw [hw] at hQ
    -- the label has a syllable
    obtain ⟨e, he⟩ : ∃ e, (blab m s (comp D c₀) c₀ i).len = e + 1 := by
      cases hl : (blab m s (comp D c₀) c₀ i).len with
      | zero =>
        have : (blab m s (comp D c₀) c₀ i).last = none := by
          unfold FP.last; unfold FP.len at hl
          rw [List.length_eq_zero_iff.mp hl]; rfl
        unfold selTile at hQ
        rw [this] at hQ
        cases hQ
      | succ e => exact ⟨e, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, codeAt (blab m s (comp D c₀) c₀ i) e = some c := by
      unfold codeAt
      have : e < (blab m s (comp D c₀) c₀ i).word.reverse.length := by
        rw [List.length_reverse]; unfold FP.len at he; omega
      rw [List.getElem?_eq_getElem this]
      exact ⟨_, rfl⟩
    have hcb := codeAt_bound hc
    refine ⟨i, by omega, (topI hc₀ i hi).mpr htop, e, by omega,
      (dep_iff hL1 h2 hi (by omega)).mpr ⟨c₀, hc₀, he⟩, c, by omega,
      (labI hc₀ i e c hi (by omega) (by omega)).mpr hc, vx, by omega, vy, by omega,
      (walkI hc₀ i vx vy hi hvx hvy).mpr hw, ?_⟩
    exact (sel hc₀ he hc hvx hvy).mpr ⟨Q, hQ, hQC, hX⟩

/-- **The window `4` after its fixed point.** -/
theorem w4_exact {K : Nat} (hK : 4 < K) (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r) {v : Word}
    (hlen : v.length = L + K * quads L)
    (hz : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit v L 4 a b c d)
    (hR : ReadsSet v L D) (hpos : PosCells D) (hL1 : 2 ≤ L) (hmsL : m + s ≤ L)
    (h0 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit v L 0 a b c d ↔ T0 m r D a b c d))
    (h1 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit v L 1 a b c d ↔ T1 D a b c d))
    (h2 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit v L 2 a b c d ↔ T2 m s D a b c d))
    (h3 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit v L 3 a b c d ↔ T3 m s D L a b c d)) :
    Agree (InWin L 4) v (winFix K 4 (w4Body m r s) v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (winFix K 4 (w4Body m r s) v) L 4 a b c d ↔ T4 m r s D L a b c d) := by
  have tr : ∀ w, Agree (InWin L 4) v w → ∀ k, k < 4 → ∀ a b c d, a ≤ L → b ≤ L → c ≤ L →
      d ≤ L → (WBit w L k a b c d ↔ WBit v L k a b c d) := fun w hag k hk a b c d ha hb hc hd =>
    hag.wbit (inWin_ne (inWin_wpos ha hb hc hd) (by omega))
  have key : ∀ w, Agree (InWin L 4) v w → ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
      (W4RuleW m r s w L a b c d ↔ T4 m r s D L a b c d) := by
    intro w hag a b c d ha hb hc hd
    have hRw := hR.of_agree hag (fun j hj => not_inWin_of_lt hj)
    have g0 := fun a b c d ha hb hc hd => (tr w hag 0 (by omega) a b c d ha hb hc hd).trans
      (h0 a b c d ha hb hc hd)
    have g1 := fun a b c d ha hb hc hd => (tr w hag 1 (by omega) a b c d ha hb hc hd).trans
      (h1 a b c d ha hb hc hd)
    have g2 := fun a b c d ha hb hc hd => (tr w hag 2 (by omega) a b c d ha hb hc hd).trans
      (h2 a b c d ha hb hc hd)
    have g3 := fun a b c d ha hb hc hd => (tr w hag 3 (by omega) a b c d ha hb hc hd).trans
      (h3 a b c d ha hb hc hd)
    have hhs : WBit w L 0 2 0 0 0 ↔ HasShortS m r D := by
      rw [g0 2 0 0 0 (by omega) (by omega) (by omega) (by omega)]
      unfold T0 HasShortS
      constructor
      · rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h⟩⟩
        · omega
        · omega
        · exact h
      · intro h; exact ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl, h⟩)⟩
    unfold W4RuleW T4
    rw [remShortW_iff hRw hpos g0 hL1, hhs,
      selW_iff hm hs hr hRw hpos (by omega) hmsL g1 g2 g3 true b c,
      selW_iff hm hs hr hRw hpos (by omega) hmsL g1 g2 g3 false 0 0]
  refine winFix_exact hK (w4Body m r s) hlen hz (T4 m r s D L) ?_ ?_
  · intro w hag _ a b c d ha hb hc hd hbody
    rw [eval_w4Body] at hbody
    exact (key w hag a b c d ha hb hc hd).mp hbody
  · intro w hag hcl a b c d ha hb hc hd hT
    exact hcl a b c d ha hb hc hd ((eval_w4Body m r s w L a b c d).mpr
      ((key w hag a b c d ha hb hc hd).mpr hT))

end exact

end Tiling.Rect2
