module

public import Tiling.Poly.Round
import Lean.Elab.Tactic.Omega

/-!
# Negation, universal statements, and case distinctions

Formulas have only existential quantifiers, and a negation is available where it does not
cross a quantifier:

* `Fm.neg` negates a formula without quantifiers (`Fm.eval_neg`);
* a universal statement over a formula is decided in polynomial time
  (`inP_of_forall_formula`): one round computes the truth values, and a formula tests the
  result for a zero;
* a formula can be evaluated on the value of a polynomial-time function
  (`inP_of_formula_comp`), so that the bits computed by earlier rounds can be tested for `0`.

The file also proves that a case distinction on a language in P between two polynomial-time
functions is computed in polynomial time (`polyTime_ite`).
-/

@[expose] public section

namespace Tiling.Poly

open Complexity Complexity.StackTableauEmitter

namespace Fm

/-- The formula has no quantifier. -/
def qf : {n : Nat} → Fm n → Bool
  | _, .tt => true
  | _, .ff => true
  | _, .inp _ _ _ _ => true
  | _, .le _ _ => true
  | _, .and f g => f.qf && g.qf
  | _, .or f g => f.qf && g.qf
  | _, .ex _ _ => false

/-- The negation of a formula without quantifiers. (A quantifier is replaced by `ff`.) -/
def neg : {n : Nat} → Fm n → Fm n
  | _, .tt => .ff
  | _, .ff => .tt
  | _, .inp pos a b c => .inp pos (!a) (!b) (!c)
  | _, .le x y => .le (.add y (.const 1)) x
  | _, .and f g => .or f.neg g.neg
  | _, .or f g => .and f.neg g.neg
  | _, .ex _ _ => .ff

theorem inpVal_not (u : List Bool) (p : Nat) (a b c : Bool) :
    inpVal u p (!a) (!b) (!c) = !inpVal u p a b c := by
  unfold inpVal
  split <;> rfl

/-- **Negation of a formula without quantifiers.** -/
theorem eval_neg : ∀ {n : Nat} (φ : Fm n) (u : List Bool) (env : Env n), φ.qf = true →
    ((neg φ).eval u env ↔ ¬ φ.eval u env)
  | _, .tt, _, _, _ => by simp [neg]
  | _, .ff, _, _, _ => by simp [neg]
  | _, .inp pos a b c, u, env, _ => by
    simp only [neg, eval_inp, inpVal_not]
    cases inpVal u (pos.eval env) a b c <;> simp
  | _, .le x y, u, env, _ => by
    simp only [neg, eval_le, NumExpr.eval]
    omega
  | _, .and f g, u, env, h => by
    simp only [qf, Bool.and_eq_true] at h
    simp only [neg, eval_or, eval_and, eval_neg f u env h.1, eval_neg g u env h.2]
    exact Classical.not_and_iff_not_or_not.symm
  | _, .or f g, u, env, h => by
    simp only [qf, Bool.and_eq_true] at h
    simp only [neg, eval_or, eval_and, eval_neg f u env h.1, eval_neg g u env h.2]
    exact not_or.symm
  | _, .ex _ _, _, _, h => by simp [qf] at h

end Fm

/-! ## Formulas on computed words -/

/-- **A formula on the value of a polynomial-time function.** If the members of `L` are the
words `u` such that `φ` holds on `f u`, where `f` is computed in polynomial time, then `L` is in
P. -/
theorem inP_of_formula_comp {L : Language} {f : Word → Word} (hf : PolyTime f) (φ : Fm 2)
    (hL : ∀ u, L u ↔ φ.eval (f u) (extend 0 (fun _ => (f u).length))) : InP L :=
  InP.congr (InP.comp (inP_of_formula φ (fun _ => Iff.rfl)) hf) (fun u => (hL u).symm)

/-- The words that contain a zero form a language in P. -/
theorem inP_hasZero : InP (fun w : Word => ∃ j, j < w.length ∧ w[j]? ≠ some true) := by
  apply inP_of_formula (.ex (.var 1) (Fm.notOne (.var 0)))
  intro w
  simp only [Fm.eval_ex, Fm.eval_notOne, NumExpr.eval, extend_zero, extend_at_one]

/-- **A universal statement over a formula.** If the members of `L` are the words `u` such
that `φ` holds at `(j, |u|)` for all `j < N |u|`, then `L` is in P. -/
theorem inP_of_forall_formula {L : Language} (N : NumExpr 1) (φ : Fm 2)
    (hL : ∀ u, L u ↔ ∀ j, j < N.eval (fun _ => u.length) →
      φ.eval u (extend j (fun _ => u.length))) : InP L := by
  apply InP.congr (InP.compl (InP.comp inP_hasZero (polyTime_parStep N φ)))
  intro u
  rw [hL u, length_parStep]
  constructor
  · intro hno j hj
    apply Classical.byContradiction
    intro hφ
    apply hno
    refine ⟨j, hj, fun h => ?_⟩
    exact hφ ((parStep_eq_true N φ u j).mp h).2
  · rintro hall ⟨j, hj, hne⟩
    exact hne ((parStep_eq_true N φ u j).mpr ⟨hj, hall j hj⟩)

/-! ## Case distinctions -/

/-- **A case distinction on a language in P** between two polynomial-time functions is
computed in polynomial time. -/
theorem polyTime_ite {L : Language} [DecidablePred L] (hL : InP L) {f g : Word → Word}
    (hf : PolyTime f) (hg : PolyTime g) : PolyTime (fun x => if L x then f x else g x) := by
  have h1 : PolyTime (fun x => (gateT true).run ([decide (L x)] ++ f x)) :=
    polyTime_transducer _ (polyTime_append (polyTime_decide hL) hf)
  have h2 : PolyTime (fun x => (gateT false).run ([decide (L x)] ++ g x)) :=
    polyTime_transducer _ (polyTime_append (polyTime_decide hL) hg)
  apply polyTime_congr _ (polyTime_append h1 h2)
  intro x
  by_cases hx : L x <;> simp [hx]

end Tiling.Poly
