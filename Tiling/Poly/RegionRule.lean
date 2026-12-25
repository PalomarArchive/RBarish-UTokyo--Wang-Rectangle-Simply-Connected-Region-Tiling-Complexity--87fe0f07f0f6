module

public import Tiling.Poly.Relation
public import Tiling.Poly.Cells
import Lean.Elab.Tactic.Omega

/-!
# The rule of the region test

The region test extends the input `u`, of length `n`, by a relation between four numbers at most
`n`: the quadruple `(a, b, c, d)` says that the cell `(c, d)` of the box `[0, n]²` has been
reached from the cell `(a, b)` through cells of the kind of `(a, b)`, where the kind of a cell
is whether it belongs to the set that `u` describes.

This file contains the formulas and their meaning on arbitrary words:

* `reachBody`: a quadruple `(a, b, a, b)` is added, and a quadruple `(a, b, c, d)` is added if
  a neighbor of `(c, d)` in the box, of the kind of `(c, d)`, has been reached from `(a, b)`;
* `missF`: some quadruple `(a, b, c, d)` with cells of the same kind is absent;
* `someCellF`: the set of the word has a cell.
-/

@[expose] public section

namespace Tiling.Poly

open Complexity Complexity.StackTableauEmitter

/-! ## The rule -/

/-- The premise of the rule for the quadruple `(a, b, c, d)`: the two cells are equal, or one
of the four neighbors of `(c, d)` lies in the box, is of the kind of `(c, d)`, and has been
reached from `(a, b)`. -/
def RuleW (w : Word) (n a b c d : Nat) : Prop :=
  (a = c ∧ b = d) ∨
  (c + 1 ≤ n ∧ SameW w n (c + 1) d c d ∧ CBit w n a b (c + 1) d) ∨
  (1 ≤ c ∧ SameW w n (c - 1) d c d ∧ CBit w n a b (c - 1) d) ∨
  (d + 1 ≤ n ∧ SameW w n c (d + 1) c d ∧ CBit w n a b c (d + 1)) ∨
  (1 ≤ d ∧ SameW w n c (d - 1) c d ∧ CBit w n a b c (d - 1))

/-- The neighbor `(c', d')` is of the kind of `(c, d)` and has been reached from `(a, b)`. -/
def stepF {m : Nat} (n a b c d c' d' : NumExpr m) : Fm m :=
  .and (sameF n c' d' c d) (Fm.one (cposE n a b c' d'))

/-- The formula of `RuleW`. -/
def ruleF {m : Nat} (n a b c d : NumExpr m) : Fm m :=
  .or (.and (Fm.eq a c) (Fm.eq b d))
  (.or (.and (.le (.add c (.const 1)) n) (stepF n a b c d (.add c (.const 1)) d))
  (.or (.and (.le (.const 1) c) (stepF n a b c d (.sub c (.const 1)) d))
  (.or (.and (.le (.add d (.const 1)) n) (stepF n a b c d c (.add d (.const 1))))
       (.and (.le (.const 1) d) (stepF n a b c d c (.sub d (.const 1)))))))

@[simp] theorem eval_ruleF {m : Nat} (w : Word) (n a b c d : NumExpr m) (env : Env m) :
    (ruleF n a b c d).eval w env ↔
      RuleW w (n.eval env) (a.eval env) (b.eval env) (c.eval env) (d.eval env) := by
  simp only [ruleF, stepF, RuleW, CBit, Fm.eval_or, Fm.eval_and, Fm.eval_eq, Fm.eval_le,
    Fm.eval_one, eval_sameF, eval_cposE, NumExpr.eval]

/-- **The rule of the closure**, in the variables `d`, `c`, `b`, `a` and `n`. -/
def reachBody : Fm 5 := ruleF (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)

theorem eval_reachBody (w : Word) (n a b c d : Nat) :
    reachBody.eval w (extend d (extend c (extend b (extend a (fun _ => n))))) ↔
      RuleW w n a b c d := by
  simp only [reachBody, eval_ruleF, NumExpr.eval, extend_zero, extend_at_one, extend_at_two,
    extend_at_three, extend_at_four]

/-- Some quadruple of two cells of the same kind is absent. -/
def missF : Fm 2 :=
  Fm.exLen quadsM (.var 1)
    (Fm.ex4 (.add (.var 0) (.const 1))
      (.and (sameF (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
        (Fm.notOne (cposE (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))

theorem eval_missF (w : Word) (j n : Nat) :
    missF.eval w (extend j (fun _ => n + quads n)) ↔
      ∃ a, a < n + 1 ∧ ∃ b, b < n + 1 ∧ ∃ c, c < n + 1 ∧ ∃ d, d < n + 1 ∧
        SameW w n a b c d ∧ ¬ CBit w n a b c d := by
  rw [missF, Fm.eval_exLen monoSize_quadsM (n := n) (h := rfl)]
  simp only [CBit, Fm.eval_and, Fm.eval_ex4, Fm.eval_notOne, eval_cposE, eval_sameF,
    NumExpr.eval, extend_zero, extend_at_one, extend_at_two, extend_at_three, extend_at_four,
    ne_eq]

/-- The set of the word has a cell. -/
def someCellF : Fm 2 :=
  Fm.ex2 (.var 1) (.and (.le (.const 1) (.var 1)) (.and (.le (.const 1) (.var 0))
    (Fm.one (.mul (.const 2) (pairE (.var 1) (.var 0))))))

theorem eval_someCellF (u : Word) (j len : Nat) :
    someCellF.eval u (extend j (fun _ => len)) ↔
      ∃ x, x < len ∧ ∃ y, y < len ∧ 1 ≤ x ∧ 1 ≤ y ∧ u[2 * pair x y]? = some true := by
  simp only [someCellF, Fm.eval_ex2, Fm.eval_and, Fm.eval_le, Fm.eval_one, eval_pairE,
    NumExpr.eval, extend_zero, extend_at_one]

end Tiling.Poly
