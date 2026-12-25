module

public import Tiling.Rect2.MachGSpec
public import Tiling.Rect2.MachGPre
public import Tiling.Rect2.MachGChain
import Lean.Elab.Tactic.Omega

/-!
# The search of a copy on sets: runs and reachable left ends

Facts on the relations of one copy of the search, for the relations `FR` of the first ten
windows that satisfy the hypotheses `CopyH` (virtual cells inside `[1, L)²`, one point of the
second walk at a time, the codes of the window of the frame are the codes `vk`, one chosen point
`(xt, yt)` and one start abscissa `X`, one low exponent `e < mm`):

* least closed relations are bounded and are fixed points (`LFP.bound`, `LFP.unfold`);
* the runs read from codes are unique and go down strictly (`RunsC.unique`, `RunsC.lt_of_lt`);
* a reachable left end is not bad, is low, and its color is determined by the codes
  (`reach_inv`, `reach_low`, `reach_color`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Least closed relations -/

theorem LFP.bound {L : Nat} {R : Rel4 → Rel4} {a b c d : Nat} (h : LFP L R a b c d) :
    a ≤ L ∧ b ≤ L ∧ c ≤ L ∧ d ≤ L :=
  h (fun a b c d => a ≤ L ∧ b ≤ L ∧ c ≤ L ∧ d ≤ L) (fun _ _ _ _ ha hb hc hd _ => ⟨ha, hb, hc, hd⟩)

/-- **The least closed relation is a fixed point.** -/
theorem LFP.unfold {L : Nat} {R : Rel4 → Rel4} (hR : MonoR R) {a b c d : Nat}
    (h : LFP L R a b c d) : R (Bnd L (LFP L R)) a b c d := by
  have key : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
      R (Bnd L (fun a b c d => R (Bnd L (LFP L R)) a b c d)) a b c d →
      R (Bnd L (LFP L R)) a b c d := by
    intro a b c d _ _ _ _ hRS
    exact hR _ _ (fun a b c d ⟨ha, hb, hc, hd, h'⟩ =>
      ⟨ha, hb, hc, hd, LFP.closed hR ha hb hc hd h'⟩) a b c d hRS
  exact LFP.induct key h

/-! ## Runs read from codes -/

theorem runLy_unique {rr nn ss cd y y' z : Nat} (hns : Nat.Coprime nn ss)
    (h : RunLy rr nn ss cd y z) (h' : RunLy rr nn ss cd y' z) : y = y' := by
  obtain ⟨L, hL0, hLn, ⟨q, _, hq⟩, e⟩ := h
  obtain ⟨L', hL0', hLn', ⟨q', _, hq'⟩, e'⟩ := h'
  suffices hLL : L = L' by subst hLL; omega
  -- `nn` divides `ss (L - L')`, hence `L - L'`
  have hd : (nn : Int) ∣ (ss : Int) * ((L : Int) - (L' : Int)) := by
    refine ⟨(q : Int) - (q' : Int), ?_⟩
    have e1 : ((ss * L : Nat) : Int) + ((cd - rr : Nat) : Int) = ((q * nn : Nat) : Int) := by
      rw [← Int.natCast_add, hq]
    have e2 : ((ss * L' : Nat) : Int) + ((cd - rr : Nat) : Int) = ((q' * nn : Nat) : Int) := by
      rw [← Int.natCast_add, hq']
    rw [Int.natCast_mul, Int.natCast_mul] at e1 e2
    rw [Int.mul_sub, Int.mul_sub, Int.mul_comm (nn : Int) (q : Int),
      Int.mul_comm (nn : Int) (q' : Int)]
    omega
  have := dvd_of_coprime_mul (Nat.Coprime.symm hns) hd
  rcases Nat.lt_trichotomy L L' with hlt | heq | hgt
  · obtain ⟨u, hu⟩ := this
    have hneg : (L : Int) - (L' : Int) < 0 := by omega
    have h1 : -((L : Int) - (L' : Int)) = (nn : Int) * (-u) := by rw [hu, Int.mul_neg]
    have h2 := Int.le_of_dvd (by omega) ⟨-u, h1⟩
    omega
  · exact heq
  · obtain ⟨u, hu⟩ := this
    have h2 := Int.le_of_dvd (by omega) ⟨u, hu⟩
    omega

theorem runLy_lt {rr nn ss cd y z : Nat} (hss : 1 ≤ ss) (h : RunLy rr nn ss cd y z) : y < z := by
  obtain ⟨L, hL0, _, _, e⟩ := h
  have : 1 ≤ ss * L := Nat.mul_pos hss hL0
  omega

/-- The runs at a position are unique. -/
theorem RunsC.unique {vk : Nat → Option Nat} {rr nn ss yt j y y' : Nat}
    (hns : Nat.Coprime nn ss) (h : RunsC vk rr nn ss yt j y) (h' : RunsC vk rr nn ss yt j y') :
    y = y' := by
  induction h generalizing y' with
  | base0 cd y h1 h2 h3 =>
    cases h' with
    | base0 cd' y' h1' h2' h3' =>
      rw [h1] at h1'
      cases h1'
      exact runLy_unique hns h3 h3'
  | base1 c0 cd y h0 h0' h1 h2 h3 =>
    cases h' with
    | base1 c0' cd' y' g0 g0' g1 g2 g3 =>
      rw [h1] at g1
      cases g1
      exact runLy_unique hns h3 g3
  | step j y₁ c1 cd y hp h1 h1' h2 h2' h3 ih =>
    cases h' with
    | step j' y₁' c1' cd' y' hp' g1 g1' g2 g2' g3 =>
      have e1 := ih hp'
      subst e1
      rw [h2] at g2
      cases g2
      exact runLy_unique hns h3 g3

/-- The positions of the runs all have the parity given by the kind of the first code. -/
theorem RunsC.parity {vk : Nat → Option Nat} {rr nn ss yt j y : Nat}
    (h : RunsC vk rr nn ss yt j y) :
    (j % 2 = 0 ∧ ∃ cd, vk 0 = some cd ∧ rr < cd) ∨
      (j % 2 = 1 ∧ ∃ c0, vk 0 = some c0 ∧ c0 < rr) := by
  induction h with
  | base0 cd y h1 h2 _ => exact Or.inl ⟨rfl, cd, h1, h2⟩
  | base1 c0 _ _ h0 h0' _ _ _ => exact Or.inr ⟨rfl, c0, h0, h0'⟩
  | step j y' c1 cd y _ _ _ _ _ _ ih =>
    rcases ih with ⟨hj, h⟩ | ⟨hj, h⟩
    · exact Or.inl ⟨by omega, h⟩
    · exact Or.inr ⟨by omega, h⟩

theorem RunsC.same_parity {vk : Nat → Option Nat} {rr nn ss yt j j' y y' : Nat}
    (h : RunsC vk rr nn ss yt j y) (h' : RunsC vk rr nn ss yt j' y') : j % 2 = j' % 2 := by
  rcases h.parity with ⟨hj, cd, e, hc⟩ | ⟨hj, cd, e, hc⟩ <;>
    rcases h'.parity with ⟨hj', cd', e', hc'⟩ | ⟨hj', cd', e', hc'⟩
  · omega
  · rw [e] at e'; cases e'; omega
  · rw [e] at e'; cases e'; omega
  · omega

/-- **The runs go down strictly.** -/
theorem RunsC.lt_of_lt {vk : Nat → Option Nat} {rr nn ss yt j j' y y' : Nat}
    (hns : Nat.Coprime nn ss) (hss : 1 ≤ ss) (h : RunsC vk rr nn ss yt j y)
    (h' : RunsC vk rr nn ss yt j' y') (hjj : j < j') : y' < y := by
  have hpar := h.same_parity h'
  induction h' generalizing j y with
  | base0 => omega
  | base1 => omega
  | step j₁ y₁ c1 cd y₂ hp _ _ _ _ hR ih =>
    have hlt := runLy_lt hss hR
    rcases Nat.lt_trichotomy j j₁ with hl | he | hg
    · have := ih h hl (by omega)
      omega
    · subst he
      have := RunsC.unique hns h hp
      omega
    · omega

/-- The position `j` of a run determines its bottom, and the bottoms determine the positions. -/
theorem RunsC.pos_unique {vk : Nat → Option Nat} {rr nn ss yt j j' y : Nat}
    (hns : Nat.Coprime nn ss) (hss : 1 ≤ ss) (h : RunsC vk rr nn ss yt j y)
    (h' : RunsC vk rr nn ss yt j' y) : j = j' := by
  rcases Nat.lt_trichotomy j j' with hl | he | hg
  · have := RunsC.lt_of_lt hns hss h h' hl; omega
  · exact he
  · have := RunsC.lt_of_lt hns hss h' h hg; omega

/-- A run at a position `j ≥ 2` lies below a run at `j - 2`. -/
theorem RunsC.prev {vk : Nat → Option Nat} {rr nn ss yt j y : Nat}
    (h : RunsC vk rr nn ss yt j y) (hj : 2 ≤ j) :
    ∃ y' c1 cd, RunsC vk rr nn ss yt (j - 2) y' ∧ vk (j - 1) = some c1 ∧ c1 < rr ∧
      vk j = some cd ∧ rr < cd ∧ RunLy rr nn ss cd y y' := by
  cases h with
  | base0 => omega
  | base1 => omega
  | step j₁ y₁ c1 cd _ hp h1 h1' h2 h2' h3 =>
    refine ⟨y₁, c1, cd, ?_, ?_, h1', ?_, h2', h3⟩
    · rw [show j₁ + 2 - 2 = j₁ by omega]; exact hp
    · rw [show j₁ + 2 - 1 = j₁ + 1 by omega]; exact h1
    · exact h2

/-- A run at a position `j ≤ 1` lies below the chosen edge. -/
theorem RunsC.first {vk : Nat → Option Nat} {rr nn ss yt j y : Nat}
    (h : RunsC vk rr nn ss yt j y) (hj : j ≤ 1) :
    ∃ cd, vk j = some cd ∧ rr < cd ∧ RunLy rr nn ss cd y yt ∧
      (j = 0 ∨ (j = 1 ∧ ∃ c0, vk 0 = some c0 ∧ c0 < rr)) := by
  cases h with
  | base0 cd _ h1 h2 h3 => exact ⟨cd, h1, h2, h3, Or.inl rfl⟩
  | base1 c0 cd _ h0 h0' h1 h2 h3 => exact ⟨cd, h1, h2, h3, Or.inr ⟨rfl, c0, h0, h0'⟩⟩
  | step => omega

end Tiling.Rect2
