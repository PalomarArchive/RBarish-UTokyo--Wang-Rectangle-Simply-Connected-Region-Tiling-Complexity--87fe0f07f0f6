module

public import Tiling.Wang4.HtRowsF
import Lean.Elab.Tactic.Omega

/-!
# The palette `{1, 2, 4, 9}` is in P

The algorithm pads the input with `2 |u|² + 5` zeros and computes the stage of the
propagation of upper bounds (`solveBody`) for the system of the heights of the free cells
(`rowCons`), whose rules are the formula `rowRuleF` (`eval_rowRuleF`). A word is a
yes-instance exactly if its set of cells is a region, its frame is well formed, and every cell
passes the test `rowOkF`: its boundary edges have the frame colors `0` and `1`, a forced cell
has the frame color `0` on its other boundary sides, and the stage has no fact `(v, 0)` at the
cuts of a free cell (`wangTiling_inP_palette_1_2_4_9`).

The correctness rests on the reduction to the free cells (`exists_tiling_iff_free`), the
heights of a tiling (`exists_rowOK_free`), the tiling read from heights
(`isWangTiling_of_rowOK`), the system in natural coordinates (`rowCons_holds_iff`), and the
stage (`solve_iff`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo Tiling.Poly Complexity Complexity.StackTableauEmitter

section Rules

variable {m : Nat}

/-- The rule of `b ≤ a` at a south boundary edge. -/
def ruleP1 (n x y w : NumExpr m) : Fm m :=
  .and (freeF n x y) (.and (notFreeF n x (.add y (.const 1)))
    (.ex (.add w (.const 1)) (factF n.lift (.sub x.lift (.const 1)) y.lift (.var 0))))

/-- The rule of `d ≤ a + 1` for the cell below. -/
def ruleP2 (n x y w : NumExpr m) : Fm m :=
  .and (.le (.const 1) y) (.and (freeF n x (.sub y (.const 1))) (.and (freeF n x y)
    (.ex w (factF n.lift (.sub x.lift (.const 1)) (.sub y.lift (.const 1)) (.var 0)))))

/-- The rule of the parity at a west boundary edge. -/
def ruleP3 (n x y w : NumExpr m) : Fm m :=
  .and (freeF n (.add x (.const 1)) y) (.and (notFreeF n x y)
    (.and (.le (.add w (.const 1)) n) (.and (factF n x y (.add w (.const 1)))
      (.or (.and (frF n (.add x (.const 1)) y x y .west 0) (parF (.add w x) true))
        (.and (frF n (.add x (.const 1)) y x y .west 1)
          (parF (.add (.add w x) (.const 1)) true))))))

/-- The rule of the parity at an east boundary edge. -/
def ruleP4 (n x y w : NumExpr m) : Fm m :=
  .and (freeF n x y) (.and (notFreeF n (.add x (.const 1)) y)
    (.and (.le (.add w (.const 1)) n) (.and (factF n x y (.add w (.const 1)))
      (.or (.and (frF n x y (.add x (.const 1)) y .east 0) (parF (.add w x) true))
        (.and (frF n x y (.add x (.const 1)) y .east 1)
          (parF (.add (.add w x) (.const 1)) true))))))

/-- The rule of the parity at a north boundary edge of color `1`. -/
def ruleP5 (n x y w : NumExpr m) : Fm m :=
  .and (freeF n (.add x (.const 1)) y) (.and (notFreeF n (.add x (.const 1)) (.sub y (.const 1)))
    (.and (frF n (.add x (.const 1)) y (.add x (.const 1)) (.sub y (.const 1)) .north 1)
      (.and (.le (.add w (.const 1)) n) (.and (factF n x y (.add w (.const 1)))
        (parF (.add (.add w x) (.const 1)) true)))))

/-- The rule of `b ≤ max a c`. -/
def ruleP6 (n x y w : NumExpr m) : Fm m :=
  .and (freeF n x y) (.and (freeF n x (.add y (.const 1)))
    (.and (factF n (.sub x (.const 1)) y w) (factF n (.sub x (.const 1)) (.add y (.const 1)) w)))

/-- The rule of `a ≤ b`. -/
def ruleP7 (n x y w : NumExpr m) : Fm m :=
  .and (freeF n (.add x (.const 1)) y) (factF n (.add x (.const 1)) y w)

/-- The rule of `b ≤ a + 1`. -/
def ruleP8 (n x y w : NumExpr m) : Fm m :=
  .and (freeF n x y) (.ex w (factF n.lift (.sub x.lift (.const 1)) y.lift (.var 0)))

/-- The rule of the parity of a step. -/
def ruleP9 (n x y w : NumExpr m) : Fm m :=
  .and (freeF n x y) (.and (factF n (.sub x (.const 1)) y w)
    (parF (.add (.sub w (.const 1)) (.sub x (.const 1))) true))

/-- The rules of the system of the heights, as a formula. -/
def rowRuleF (n x y w : NumExpr m) : Fm m :=
  .or (ruleP1 n x y w) (.or (ruleP2 n x y w) (.or (ruleP3 n x y w) (.or (ruleP4 n x y w)
    (.or (ruleP5 n x y w) (.or (ruleP6 n x y w) (.or (ruleP7 n x y w) (.or (ruleP8 n x y w)
      (ruleP9 n x y w))))))))

end Rules

section Eval

variable {u W : Word} {n : Nat} {m : Nat}

theorem freeN_lt (hfree : FreeN (wordCells u) (frameOfWord u) X Y) :
    1 ≤ X ∧ 1 ≤ Y ∧ X < u.length ∧ Y < u.length := by
  have := wordCells_bound u _ hfree.1
  simp only at this
  omega

theorem frN_le_one (hbin : ∀ c, wordCells u c → FrameBin (wordCells u) (frameOfWord u) c)
    {X Y : Nat} (hc : wordCells u ((X : Int), (Y : Int))) {d : Side}
    (hnf : ¬ Free (wordCells u) (frameOfWord u) (neighbor ((X : Int), (Y : Int)) d)) :
    frN (wordCells u) (frameOfWord u) X Y d ≤ 1 := by
  unfold frN
  by_cases hf : Forced (wordCells u) (frameOfWord u) (neighbor ((X : Int), (Y : Int)) d)
  · rw [freeFrame_of_forced hf]; omega
  · rw [freeFrame_of_not_forced hf]
    exact hbin _ hc d (fun h => hnf ⟨h, hf⟩)

/-- **The rules of the system as a formula.** -/
theorem eval_rowRuleF (hR : Reads u W n) (hF : FrameOK u)
    (hbin : ∀ c, wordCells u c → FrameBin (wordCells u) (frameOfWord u) c)
    (nE x y w : NumExpr m) (env : Env m) (hn : nE.eval env = n) (hw : w.eval env ≤ n) :
    (rowRuleF nE x y w).eval W env ↔
      RowRule (wordCells u) (frameOfWord u) (FactW W n) (x.eval env) (y.eval env)
        (w.eval env) := by
  have hlen := hR.len
  -- shorthands
  generalize hxv : x.eval env = xv
  generalize hyv : y.eval env = yv
  generalize hwv : w.eval env = wv
  rw [hwv] at hw
  have fr := fun (X Y : NumExpr m) => eval_freeF hR hF nE X Y env hn
  have nfr := fun (X Y : NumExpr m) => eval_notFreeF hR hF nE X Y env hn
  unfold rowRuleF RowRule
  simp only [Fm.eval_or]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_
    (or_congr ?_ (or_congr ?_ ?_)))))))
  · -- the south boundary
    unfold ruleP1
    simp only [Fm.eval_and, fr, nfr, Fm.eval_ex, eval_factF, NumExpr.eval, NumExpr.eval_lift,
      extend_zero, hn, hxv, hyv, hwv]
    constructor
    · rintro ⟨h1, h2, w₀, hw₀, hb⟩
      have := freeN_lt h1
      exact ⟨h1, h2, w₀, by omega, by omega, by omega, by omega, hb⟩
    · rintro ⟨h1, h2, w₀, hw₀, -, -, -, hb⟩
      exact ⟨h1, h2, w₀, by omega, hb⟩
  · -- the cell above
    unfold ruleP2
    simp only [Fm.eval_and, Fm.eval_le, fr, Fm.eval_ex, eval_factF, NumExpr.eval,
      NumExpr.eval_lift, extend_zero, hn, hxv, hyv, hwv]
    constructor
    · rintro ⟨h0, h1, h2, w₀, hw₀, hb⟩
      have := freeN_lt h1
      exact ⟨h0, h1, h2, w₀, by omega, by omega, by omega, by omega, hb⟩
    · rintro ⟨h0, h1, h2, w₀, hw₀, -, -, -, hb⟩
      exact ⟨h0, h1, h2, w₀, by omega, hb⟩
  · -- the west boundary
    unfold ruleP3
    simp only [Fm.eval_and, Fm.eval_or, Fm.eval_le, fr, nfr, eval_factF, eval_parF,
      NumExpr.eval, hn, hxv, hyv, hwv]
    constructor
    · rintro ⟨h1, h2, h3, hb, hp⟩
      have hl := freeN_lt h1
      have hnb : neighbor (((xv + 1 : Nat) : Int), (yv : Int)) .west = ((xv : Int), (yv : Int)) := by
        simp only [neighbor, Prod.mk.injEq, and_true]; omega
      have e0 := eval_frF hR hF nE (.add x (.const 1)) y x y .west 0 env hn
      have e1 := eval_frF hR hF nE (.add x (.const 1)) y x y .west 1 env hn
      simp only [NumExpr.eval, hxv, hyv] at e0 e1
      rw [e0 h1.1 hnb h2, e1 h1.1 hnb h2] at hp
      refine ⟨h1, h2, ⟨by omega, by omega, h3, hb⟩, ?_⟩
      rcases hp with ⟨hf, hp⟩ | ⟨hf, hp⟩
      · rw [hf, Nat.add_zero, ← oddB_add]; exact hp
      · rw [hf, ← oddB_add, ← Nat.add_assoc]; exact hp
    · rintro ⟨h1, h2, ⟨-, -, h3, hb⟩, hp⟩
      have hnb : neighbor (((xv + 1 : Nat) : Int), (yv : Int)) .west = ((xv : Int), (yv : Int)) := by
        simp only [neighbor, Prod.mk.injEq, and_true]; omega
      have e0 := eval_frF hR hF nE (.add x (.const 1)) y x y .west 0 env hn
      have e1 := eval_frF hR hF nE (.add x (.const 1)) y x y .west 1 env hn
      simp only [NumExpr.eval, hxv, hyv] at e0 e1
      rw [e0 h1.1 hnb h2, e1 h1.1 hnb h2]
      have hle := frN_le_one hbin h1.1 (by rw [hnb]; exact h2)
      refine ⟨h1, h2, h3, hb, ?_⟩
      rw [← oddB_add] at hp
      by_cases h0 : frN (wordCells u) (frameOfWord u) (xv + 1) yv .west = 0
      · rw [h0, Nat.add_zero] at hp
        exact Or.inl ⟨h0, hp⟩
      · have h1' : frN (wordCells u) (frameOfWord u) (xv + 1) yv .west = 1 := by omega
        rw [h1', ← Nat.add_assoc] at hp
        exact Or.inr ⟨h1', hp⟩
  · -- the east boundary
    unfold ruleP4
    simp only [Fm.eval_and, Fm.eval_or, Fm.eval_le, fr, nfr, eval_factF, eval_parF,
      NumExpr.eval, hn, hxv, hyv, hwv]
    constructor
    · rintro ⟨h1, h2, h3, hb, hp⟩
      have hl := freeN_lt h1
      have hnb : neighbor ((xv : Int), (yv : Int)) .east = (((xv + 1 : Nat) : Int), (yv : Int)) := by
        simp only [neighbor, Prod.mk.injEq, and_true]; omega
      have e0 := eval_frF hR hF nE x y (.add x (.const 1)) y .east 0 env hn
      have e1 := eval_frF hR hF nE x y (.add x (.const 1)) y .east 1 env hn
      simp only [NumExpr.eval, hxv, hyv] at e0 e1
      rw [e0 h1.1 hnb h2, e1 h1.1 hnb h2] at hp
      refine ⟨h1, h2, ⟨by omega, by omega, h3, hb⟩, ?_⟩
      rcases hp with ⟨hf, hp⟩ | ⟨hf, hp⟩
      · rw [hf, Nat.add_zero, ← oddB_add]; exact hp
      · rw [hf, ← oddB_add, ← Nat.add_assoc]; exact hp
    · rintro ⟨h1, h2, ⟨-, -, h3, hb⟩, hp⟩
      have hnb : neighbor ((xv : Int), (yv : Int)) .east = (((xv + 1 : Nat) : Int), (yv : Int)) := by
        simp only [neighbor, Prod.mk.injEq, and_true]; omega
      have e0 := eval_frF hR hF nE x y (.add x (.const 1)) y .east 0 env hn
      have e1 := eval_frF hR hF nE x y (.add x (.const 1)) y .east 1 env hn
      simp only [NumExpr.eval, hxv, hyv] at e0 e1
      rw [e0 h1.1 hnb h2, e1 h1.1 hnb h2]
      have hle := frN_le_one hbin h1.1 (by rw [hnb]; exact h2)
      refine ⟨h1, h2, h3, hb, ?_⟩
      rw [← oddB_add] at hp
      by_cases h0 : frN (wordCells u) (frameOfWord u) xv yv .east = 0
      · rw [h0, Nat.add_zero] at hp
        exact Or.inl ⟨h0, hp⟩
      · have h1' : frN (wordCells u) (frameOfWord u) xv yv .east = 1 := by omega
        rw [h1', ← Nat.add_assoc] at hp
        exact Or.inr ⟨h1', hp⟩
  · -- the north boundary
    unfold ruleP5
    simp only [Fm.eval_and, Fm.eval_le, fr, nfr, eval_factF, eval_parF, NumExpr.eval, hn, hxv,
      hyv, hwv]
    have key : ∀ (h1 : FreeN (wordCells u) (frameOfWord u) (xv + 1) yv)
        (h2 : ¬ FreeN (wordCells u) (frameOfWord u) (xv + 1) (yv - 1)),
        (frF nE (.add x (.const 1)) y (.add x (.const 1)) (.sub y (.const 1)) .north 1).eval W env ↔
          frN (wordCells u) (frameOfWord u) (xv + 1) yv .north = 1 := by
      intro h1 h2
      have hl := freeN_lt h1
      have hnb : neighbor (((xv + 1 : Nat) : Int), (yv : Int)) .north =
          (((xv + 1 : Nat) : Int), ((yv - 1 : Nat) : Int)) := by
        simp only [neighbor, Prod.mk.injEq, true_and]; omega
      have e1 := eval_frF hR hF nE (.add x (.const 1)) y (.add x (.const 1)) (.sub y (.const 1))
        .north 1 env hn
      simp only [NumExpr.eval, hxv, hyv] at e1
      exact e1 h1.1 hnb h2
    constructor
    · rintro ⟨h1, h2, h3, h4, hb, hp⟩
      have hl := freeN_lt h1
      rw [key h1 h2] at h3
      refine ⟨h1, h2, h3, ⟨by omega, by omega, h4, hb⟩, ?_⟩
      rw [← oddB_add, ← Nat.add_assoc]; exact hp
    · rintro ⟨h1, h2, h3, ⟨-, -, h4, hb⟩, hp⟩
      rw [key h1 h2]
      refine ⟨h1, h2, h3, h4, hb, ?_⟩
      rw [← oddB_add, ← Nat.add_assoc] at hp; exact hp
  · -- `b ≤ max a c`
    unfold ruleP6
    simp only [Fm.eval_and, fr, eval_factF, NumExpr.eval, hn, hxv, hyv, hwv]
    constructor
    · rintro ⟨h1, h2, hb1, hb2⟩
      have := freeN_lt h1
      have := freeN_lt h2
      exact ⟨h1, h2, ⟨by omega, by omega, hw, hb1⟩, ⟨by omega, by omega, hw, hb2⟩⟩
    · rintro ⟨h1, h2, ⟨-, -, -, hb1⟩, ⟨-, -, -, hb2⟩⟩
      exact ⟨h1, h2, hb1, hb2⟩
  · -- `a ≤ b`
    unfold ruleP7
    simp only [Fm.eval_and, fr, eval_factF, NumExpr.eval, hn, hxv, hyv, hwv]
    constructor
    · rintro ⟨h1, hb⟩
      have := freeN_lt h1
      exact ⟨h1, by omega, by omega, hw, hb⟩
    · rintro ⟨h1, -, -, -, hb⟩
      exact ⟨h1, hb⟩
  · -- `b ≤ a + 1`
    unfold ruleP8
    simp only [Fm.eval_and, fr, Fm.eval_ex, eval_factF, NumExpr.eval, NumExpr.eval_lift,
      extend_zero, hn, hxv, hyv, hwv]
    constructor
    · rintro ⟨h1, w₀, hw₀, hb⟩
      have := freeN_lt h1
      exact ⟨h1, w₀, by omega, by omega, by omega, by omega, hb⟩
    · rintro ⟨h1, w₀, hw₀, -, -, -, hb⟩
      exact ⟨h1, w₀, by omega, hb⟩
  · -- the parity of a step
    unfold ruleP9
    simp only [Fm.eval_and, fr, eval_factF, eval_parF, NumExpr.eval, hn, hxv, hyv, hwv]
    constructor
    · rintro ⟨h1, hb, hp⟩
      have := freeN_lt h1
      exact ⟨h1, ⟨by omega, by omega, hw, hb⟩, (oddB_add _ _).mp hp⟩
    · rintro ⟨h1, ⟨-, -, -, hb⟩, hp⟩
      exact ⟨h1, hb, (oddB_add _ _).mpr hp⟩

end Eval

end Tiling.Wang4
