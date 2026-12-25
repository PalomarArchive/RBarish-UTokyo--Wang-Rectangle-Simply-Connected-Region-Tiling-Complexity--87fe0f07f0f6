module

public import Tiling.Poly.Stage
public import Tiling.Grid.Cert
import Lean.Elab.Tactic.Omega

/-!
# Reading the cells of a word in formulas

A word `u` describes a set of cells by the bits at the positions `2 pair x y`. Formulas that
are evaluated on a longer word `w` that starts with `u` read these bits with a guard on the
position, since the letters of `w` behind `u` belong to other data. This file provides the
formulas `inSF`, `outSF` and `sameF` (a cell belongs to the set, does not belong to it, two cells
are of the same kind), their meaning on arbitrary words, and their meaning on a word that
starts with `u` in terms of `cellBit u`.
-/

@[expose] public section

namespace Tiling.Poly

open Complexity Complexity.StackTableauEmitter

/-- The numeric expression of the pairing of two numbers. -/
def pairE {m : Nat} (x y : NumExpr m) : NumExpr m := .add (.mul (.add x y) (.add x y)) x

@[simp] theorem eval_pairE {m : Nat} (x y : NumExpr m) (env : Env m) :
    (pairE x y).eval env = pair (x.eval env) (y.eval env) := rfl

/-! ## The kind of a cell -/

/-- The cell `(x, y)` belongs to the set that the first `n` bits of `w` describe. -/
def InSW (w : Word) (n x y : Nat) : Prop :=
  1 ≤ x ∧ 1 ≤ y ∧ 2 * pair x y < n ∧ w[2 * pair x y]? = some true

/-- The cell `(x, y)` does not belong to the set that the first `n` bits of `w` describe. -/
def OutSW (w : Word) (n x y : Nat) : Prop :=
  x = 0 ∨ y = 0 ∨ n ≤ 2 * pair x y ∨ w[2 * pair x y]? ≠ some true

/-- The cells `(x, y)` and `(x', y')` are of the same kind. -/
def SameW (w : Word) (n x y x' y' : Nat) : Prop :=
  (InSW w n x y ∧ InSW w n x' y') ∨ (OutSW w n x y ∧ OutSW w n x' y')

theorem outSW_iff_not (w : Word) (n x y : Nat) : OutSW w n x y ↔ ¬ InSW w n x y := by
  unfold OutSW InSW
  constructor
  · rintro (h | h | h | h) ⟨h1, h2, h3, h4⟩
    · omega
    · omega
    · omega
    · exact h h4
  · intro h
    by_cases h1 : x = 0
    · exact Or.inl h1
    · by_cases h2 : y = 0
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : n ≤ 2 * pair x y
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr (fun h4 => h ⟨by omega, by omega, by omega, h4⟩)))

/-- The formula of `InSW`. -/
def inSF {m : Nat} (n x y : NumExpr m) : Fm m :=
  .and (.le (.const 1) x) (.and (.le (.const 1) y)
    (.and (Fm.lt (.mul (.const 2) (pairE x y)) n) (Fm.one (.mul (.const 2) (pairE x y)))))

/-- The formula of `OutSW`. -/
def outSF {m : Nat} (n x y : NumExpr m) : Fm m :=
  .or (Fm.eq x (.const 0)) (.or (Fm.eq y (.const 0))
    (.or (.le n (.mul (.const 2) (pairE x y))) (Fm.notOne (.mul (.const 2) (pairE x y)))))

/-- The formula of `SameW`. -/
def sameF {m : Nat} (n x y x' y' : NumExpr m) : Fm m :=
  .or (.and (inSF n x y) (inSF n x' y')) (.and (outSF n x y) (outSF n x' y'))

@[simp] theorem eval_inSF {m : Nat} (w : Word) (n x y : NumExpr m) (env : Env m) :
    (inSF n x y).eval w env ↔ InSW w (n.eval env) (x.eval env) (y.eval env) := by
  simp only [inSF, InSW, Fm.eval_and, Fm.eval_le, Fm.eval_lt, Fm.eval_one, NumExpr.eval,
    eval_pairE]

@[simp] theorem eval_outSF {m : Nat} (w : Word) (n x y : NumExpr m) (env : Env m) :
    (outSF n x y).eval w env ↔ OutSW w (n.eval env) (x.eval env) (y.eval env) := by
  simp only [outSF, OutSW, Fm.eval_or, Fm.eval_le, Fm.eval_eq, Fm.eval_notOne, NumExpr.eval,
    eval_pairE]

@[simp] theorem eval_sameF {m : Nat} (w : Word) (n x y x' y' : NumExpr m) (env : Env m) :
    (sameF n x y x' y').eval w env ↔
      SameW w (n.eval env) (x.eval env) (y.eval env) (x'.eval env) (y'.eval env) := by
  simp only [sameF, SameW, Fm.eval_or, Fm.eval_and, eval_inSF, eval_outSF]

/-! ## Words that start with the input -/

theorem Extends.inSW {u w : Word} (h : Extends u w) (x y : Nat) :
    InSW w u.length x y ↔ cellBit u x y = true := by
  unfold InSW cellBit
  rw [decide_eq_true_iff, h.one_iff]

theorem Extends.outSW {u w : Word} (h : Extends u w) (x y : Nat) :
    OutSW w u.length x y ↔ cellBit u x y = false := by
  rw [outSW_iff_not, h.inSW]
  cases cellBit u x y <;> simp

theorem Extends.sameW {u w : Word} (h : Extends u w) (x y x' y' : Nat) :
    SameW w u.length x y x' y' ↔ cellBit u x y = cellBit u x' y' := by
  unfold SameW
  rw [h.inSW, h.inSW, h.outSW, h.outSW]
  cases cellBit u x y <;> cases cellBit u x' y' <;> simp

end Tiling.Poly
