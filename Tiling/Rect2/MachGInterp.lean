module

public import Tiling.Rect2.MachGSemF
import Lean.Elab.Tactic.Omega

/-!
# The first ten windows satisfy the hypotheses of the analysis of a copy

For the component `C` of the least cell `c₀`, the chosen time `t` and the start point `(xs, ys)`
of the second walk, the relations of the first ten windows (`FRof`) satisfy the hypotheses
`CopyH` of the copy of the search of the frame `fd` of the round (`front_copyH`): the virtual
tiles are `m × n`, `r × s` for the frames `0` and `2`, and `s × r`, `n × m` for the frames `1`
and `3`. The chosen edge in the frame has a virtual cell below it and none above it
(`frame_edge`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Reading the window of the frame -/

theorem tf_tag0 {m n r s : Nat} {C : Cell → Prop} {c₀ o : Cell} {t L b c d : Nat} :
    TF m n r s C c₀ o t L 0 b c d ↔ d = 0 ∧ ∃ x y : Nat, C ((x : Int), (y : Int)) ∧
      CellMap (stepDir (bwalk C c₀ t) (bwalk C c₀ (t + 1))) L x y b c := by
  unfold TF
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact h
    · omega
    · omega
    · omega
    · omega
  · intro h; exact Or.inl ⟨rfl, h⟩

theorem tf_tag1 {m n r s : Nat} {C : Cell → Prop} {c₀ o : Cell} {t L b c d : Nat} :
    TF m n r s C c₀ o t L 1 b c d ↔ ∃ x y : Nat, bwalk C c₀ b = ((x : Int), (y : Int)) ∧
      PtMap (stepDir (bwalk C c₀ t) (bwalk C c₀ (t + 1))) L x y c d := by
  unfold TF
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · omega
    · exact h
    · omega
    · omega
    · omega
  · intro h; exact Or.inr (Or.inl ⟨rfl, h⟩)

/-! ## The chosen edge in the frame -/

/-- **The chosen edge in the frame.** The left end `(xt, yt)` of the chosen edge in the frame
has the virtual ordinate of the start point of the second walk, a virtual cell below it and
none above it. -/
theorem frame_edge {C : Cell → Prop} {c₀ : Cell} {L t xs ys xE yE : Nat}
    (hbd : ∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) (ho : Topo.BoundaryPoint C c₀)
    (exy : bwalk C c₀ t = ((xs : Int), (ys : Int)))
    (eE : bwalk C c₀ (timeE C c₀ t) = ((xE : Int), (yE : Int)))
    (hxs : 1 ≤ xs ∧ xs ≤ L) (hys : 1 ≤ ys ∧ ys ≤ L) :
    ptY (frameD C c₀ t) L xE yE = ptY (frameD C c₀ t) L xs ys ∧
      1 ≤ ptY (frameD C c₀ t) L xE yE ∧
      (∃ x₀ y₀ : Nat, C ((x₀ : Int), (y₀ : Int)) ∧ CellMap (frameD C c₀ t) L x₀ y₀
        (ptX (frameD C c₀ t) xE yE) (ptY (frameD C c₀ t) L xE yE - 1)) ∧
      ¬ (∃ x₀ y₀ : Nat, C ((x₀ : Int), (y₀ : Int)) ∧ CellMap (frameD C c₀ t) L x₀ y₀
        (ptX (frameD C c₀ t) xE yE) (ptY (frameD C c₀ t) L xE yE)) := by
  have hd := dirP_stepDir ho t
  have hb := (bwalk_bEdge ho t).2
  have hfd : frameD C c₀ t = stepDir (bwalk C c₀ t) (bwalk C c₀ (t + 1)) := rfl
  have htE : timeE C c₀ t = if frameD C c₀ t = 2 ∨ frameD C c₀ t = 3 then t + 1 else t := rfl
  rw [← hfd] at hd
  rw [htE] at eE
  generalize hq : bwalk C c₀ (t + 1) = q at hd hb
  generalize frameD C c₀ t = fd at hd eE ⊢
  rw [exy] at hd hb
  have cellOf : ∀ x y : Nat, C ((x : Int), (y : Int)) → 1 ≤ x ∧ x < L ∧ 1 ≤ y ∧ y < L :=
    fun x y h => by have := hbd _ h; dsimp only at this; omega
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- a step to the east: the component above in the original, below in the frame
    rw [ite_eq_right (by omega), exy] at eE
    obtain ⟨rfl, rfl⟩ := natCell_inj eE
    have hb' : C ((xs : Int), (ys : Int)) ∧ ¬ C ((xs : Int), (ys : Int) - 1) := by
      rcases hb with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · have := congrArg Prod.fst h; dsimp only at this; omega
      · have := congrArg Prod.fst h; dsimp only at this; omega
      · have := congrArg Prod.fst h; dsimp only at this; omega
    simp only [ptX, ptY, show ¬ ((0 : Nat) = 1 ∨ (0 : Nat) = 3) by omega,
      show ¬ ((0 : Nat) = 2) by omega, ite_false, ite_true]
    refine ⟨trivial, by omega, ⟨xs, ys, hb'.1, Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)⟩, ?_⟩
    rintro ⟨x₀, y₀, hc, h⟩
    rcases h with ⟨h, _⟩ | ⟨_, e1, e2⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · omega
    · subst e1
      have := cellOf _ _ hc
      exact hb'.2 (by rw [show ((ys : Int) - 1) = ((y₀ : Nat) : Int) by omega]; exact hc)
    · omega
    · omega
  · -- a step to the north: the component to the west
    rw [ite_eq_right (by omega), exy] at eE
    obtain ⟨rfl, rfl⟩ := natCell_inj eE
    have hb' : C ((xs : Int) - 1, (ys : Int)) ∧ ¬ C ((xs : Int), (ys : Int)) := by
      rcases hb with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · have := congrArg Prod.fst h; dsimp only at this; omega
      · exact h
      · have := congrArg Prod.snd h; dsimp only at this; omega
      · have := congrArg Prod.snd h; dsimp only at this; omega
    simp only [ptX, ptY, show ¬ ((1 : Nat) = 2) by omega, show ¬ ((1 : Nat) = 0) by omega,
      ite_false, ite_true]
    refine ⟨trivial, by omega, ⟨xs - 1, ys, by
      rw [show (((xs - 1 : Nat) : Int)) = (xs : Int) - 1 by omega]; exact hb'.1,
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))⟩, ?_⟩
    rintro ⟨x₀, y₀, hc, h⟩
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, e1, e2⟩ | ⟨h, _⟩
    · omega
    · omega
    · subst e1 e2
      exact hb'.2 hc
    · omega
  · -- a step to the west: the component below
    rw [ite_eq_left (by omega), hq] at eE
    have e1 := congrArg Prod.fst eE
    have e2 := congrArg Prod.snd eE
    dsimp only at e1 e2
    have hxE : xE + 1 = xs := by omega
    have hyE : yE = ys := by omega
    have hb' : C ((xs : Int) - 1, (ys : Int) - 1) ∧ ¬ C ((xs : Int) - 1, (ys : Int)) := by
      rcases hb with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · have := congrArg Prod.fst h; dsimp only at this; omega
      · have := congrArg Prod.fst h; dsimp only at this; omega
      · exact h
      · have := congrArg Prod.fst h; dsimp only at this; omega
    simp only [ptX, ptY, show ¬ ((2 : Nat) = 1 ∨ (2 : Nat) = 3) by omega, ite_false, ite_true]
    refine ⟨by omega, by omega, ⟨xE, yE - 1, by
      rw [show (((yE - 1 : Nat) : Int)) = (ys : Int) - 1 by omega,
        show (xE : Int) = (xs : Int) - 1 by omega]; exact hb'.1,
      Or.inl ⟨rfl, rfl, rfl⟩⟩, ?_⟩
    rintro ⟨x₀, y₀, hc, h⟩
    rcases h with ⟨_, e3, e4⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · subst e3 e4
      exact hb'.2 (by rw [show (xs : Int) - 1 = (xE : Int) by omega,
        show (ys : Int) = (yE : Int) by omega]; exact hc)
    · omega
    · omega
    · omega
  · -- a step to the south: the component to the east
    rw [ite_eq_left (by omega), hq] at eE
    have e1 := congrArg Prod.fst eE
    have e2 := congrArg Prod.snd eE
    dsimp only at e1 e2
    have hxE : xE = xs := by omega
    have hyE : yE + 1 = ys := by omega
    subst hxE
    have hb' : C ((xE : Int), (ys : Int) - 1) ∧ ¬ C ((xE : Int) - 1, (ys : Int) - 1) := by
      rcases hb with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · have := congrArg Prod.fst h; dsimp only at this; omega
      · have := congrArg Prod.snd h; dsimp only at this; omega
      · have := congrArg Prod.fst h; dsimp only at this; omega
      · exact h
    rw [show ptX 3 xE yE = yE from rfl, show ptY 3 L xE yE = L + 1 - xE from rfl,
      show ptY 3 L xE ys = L + 1 - xE from rfl]
    have hxL := hxs.2
    refine ⟨rfl, by omega, ⟨xE, yE, by
      rw [show (yE : Int) = (ys : Int) - 1 by omega]
      exact hb'.1, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by omega⟩))⟩, ?_⟩
    rintro ⟨x₀, y₀, hc, h⟩
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, e3, e4⟩
    · omega
    · omega
    · omega
    · have hx0 : x₀ + 1 = xE := by omega
      have hy0 : y₀ + 1 = ys := by omega
      exact hb'.2 (by rw [show (xE : Int) - 1 = (x₀ : Int) by omega,
        show (ys : Int) - 1 = (y₀ : Int) by omega]; exact hc)

end Tiling.Rect2
