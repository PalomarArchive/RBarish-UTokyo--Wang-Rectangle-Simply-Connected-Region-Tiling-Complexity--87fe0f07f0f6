module

public import Tiling.Poly.Stage
public import Tiling.Poly.Logic
import Lean.Elab.Tactic.Omega

/-!
# Examples of rounds, fixed points and stages

Small instances of rounds, inflationary fixed points and stages that are evaluated by the
kernel, and three languages that are in P by one formula each.
-/

@[expose] public section

namespace Tiling.Poly

open Complexity Complexity.StackTableauEmitter

/-! ## Rounds -/

/-- A round that copies the word. -/
example : parStep (.var 0) (Fm.one (.var 0)) [true, false, true] = [true, false, true] := by
  decide

/-- A round with a quantifier: the bit `j` says whether some bit in front of `j` is a one. -/
example : parStep (.var 0) (.ex (.var 0) (Fm.one (.var 0))) [false, true, false, false] =
    [false, false, true, true] := by
  decide

/-- A round that writes the word twice: the bit `j` is the bit `j` or the bit `j - n`. -/
example : parStep (.mul (.const 2) (.var 0))
    (.or (Fm.one (.var 0)) (.and (.le (.var 1) (.var 0)) (Fm.one (.sub (.var 0) (.var 1)))))
    [true, false, false] = [true, false, false, true, false, false] := by
  decide

/-- A round that tests the bits for `0`: the complement of the word. -/
example : parStep (.var 0) (Fm.bit (.var 0) false) [true, false, true] = [false, true, false] := by
  decide

/-! ## Fixed points -/

/-- The rule "the bit to the left is a one". -/
def rightF : Fm 2 := .and (.le (.const 1) (.var 0)) (Fm.one (.sub (.var 0) (.const 1)))

/-- One round moves the ones one step to the right. -/
example : grow rightF [false, true, false, false] = [false, true, true, false] := by decide

/-- The fixed point fills the word to the right of the first one. -/
example : growFix rightF [false, true, false, false] = [false, true, true, true] := by decide

/-! ## A stage: the vertices that are reached from the vertex `0` -/

/-- The rule of reachability in a graph with `m` vertices that is given by the `m²` bits of
its adjacency matrix: the vertex `k` is reached if it is the vertex `0`, or if some reached
vertex `i` has an edge to `k`. The bitmap has size `m²`; its first `m` bits are used. -/
def pathPsi : Fm 2 :=
  .ex (.add (.var 1) (.const 1)) (.and (Fm.eq (.var 2) (.mul (.var 0) (.var 0)))
    (.and (Fm.lt (.var 1) (.var 0)) (.or (Fm.eq (.var 1) (.const 0))
      (.ex (.var 0) (.and (Fm.one (.add (.var 3) (.var 0)))
        (Fm.one (.add (.mul (.var 0) (.var 1)) (.var 2))))))))

/-- The graph with two vertices and the edge `0 → 1`: both vertices are reached. -/
example : stage (.var 0) pathPsi [false, true, false, false] =
    [false, true, false, false, true, true, false, false] := by
  decide +kernel

/-- The graph with two vertices and the edge `1 → 0`: the vertex `1` is not reached. -/
example : stage (.var 0) pathPsi [false, false, true, false] =
    [false, false, true, false, true, false, false, false] := by
  decide +kernel

/-- The graph with the edges `0 → 1` and `1 → 2`: all three vertices are reached. -/
example : stage (.var 0) pathPsi [false, true, false, false, false, true, false, false, false] =
    [false, true, false, false, false, true, false, false, false,
     true, true, true, false, false, false, false, false, false] := by
  decide +kernel

/-! ## Languages in P by one formula -/

/-- The words that contain a one form a language in P. -/
example : InP (fun w : Word => ∃ j : Nat, w[j]? = some true) := by
  apply inP_of_formula (.ex (.var 1) (Fm.one (.var 0)))
  intro w
  simp only [Fm.eval_ex, Fm.eval_one, NumExpr.eval, extend_zero, extend_at_one]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, (List.getElem?_eq_some_iff.mp hj).1, hj⟩
  · rintro ⟨j, _, hj⟩
    exact ⟨j, hj⟩

/-- The words of even length form a language in P. -/
example : InP (fun w : Word => ∃ k, w.length = 2 * k) := by
  apply inP_of_formula
    (.ex (.add (.var 1) (.const 1)) (Fm.eq (.var 2) (.mul (.const 2) (.var 0))))
  intro w
  simp only [Fm.eval_ex, Fm.eval_eq, NumExpr.eval, extend_zero, extend_at_one, extend_at_two]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by omega, hk⟩
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩

/-- The words that consist of ones form a language in P. -/
example : InP (fun w : Word => ∀ j, j < w.length → w[j]? = some true) :=
  inP_of_forall_formula (.var 0) (Fm.one (.var 0)) (fun w => by
    simp only [Fm.eval_one, NumExpr.eval, extend_zero])

end Tiling.Poly
