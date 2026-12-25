module

public import Tiling.Wang4.HtSolve
public import Tiling.Wang4.WordCheck
import Lean.Elab.Tactic.Omega

/-!
# The propagation of upper bounds as the stage of a relation

The facts of the propagation of upper bounds (see `RuleStep` and `Derive`) for variables that
are pairs of natural numbers are stored as the quadruples `(x, y, w, 0)` of the stage of a
relation behind a word `v`: the quadruple says that every solution has a value smaller than `w`
at the variable `(x, y)`. The domain of the values is `[0, |v| - 1]`.

The rule of the stage (`solveBody`) consists of the start facts `(x, y, |v|, 0)`, the upward
closure, and a formula `ruleF` for the rules of the constraints, which is given for each system.

* `facts_sound`: if `ruleF` derives only what the rules of the constraints derive, every
  solution with values below `|v|` respects all facts of the stage.
* `solve_iff`: if moreover `ruleF` derives on the stage all that the rules of the constraints
  derive at the variables of the system, the system has a solution with values below `|v|`
  exactly if the stage has no fact `(x, y, 0, 0)` at a variable `(x, y)`.

The file also provides the test of a condition on every cell after a stage behind the input
padded by a polynomial number of zeros (`inP_of_cellCheckM`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Facts -/

/-- The facts of a word read below the guard `n`: the quadruples `(x, y, w, 0)` with
coordinates at most `n`. -/
def FactW (W : Word) (n : Nat) (p : Nat × Nat) (w : Nat) : Prop :=
  p.1 ≤ n ∧ p.2 ≤ n ∧ w ≤ n ∧ CBit W n p.1 p.2 w 0

/-- The formula of the bit of the fact `(x, y, w, 0)`. -/
def factF {m : Nat} (n x y w : NumExpr m) : Fm m := Fm.one (cposE n x y w (.const 0))

@[simp] theorem eval_factF {m : Nat} (W : Word) (n x y w : NumExpr m) (env : Env m) :
    (factF n x y w).eval W env ↔
      CBit W (n.eval env) (x.eval env) (y.eval env) (w.eval env) 0 := by
  simp only [factF, Fm.eval_one, eval_cposE, NumExpr.eval]
  rfl

/-- The formula of the absence of the bit of the fact `(x, y, w, 0)`. -/
def noFactF {m : Nat} (n x y w : NumExpr m) : Fm m := Fm.notOne (cposE n x y w (.const 0))

@[simp] theorem eval_noFactF {m : Nat} (W : Word) (n x y w : NumExpr m) (env : Env m) :
    (noFactF n x y w).eval W env ↔
      ¬ CBit W (n.eval env) (x.eval env) (y.eval env) (w.eval env) 0 := by
  simp only [noFactF, Fm.eval_notOne, eval_cposE, NumExpr.eval]
  rfl

/-! ## The rule of the stage -/

/-- The rule of the propagation of upper bounds with the rules `ruleF` of the constraints. Its
variables are the phase (variable `0`, always `0`), the bound `w` (`1`), the coordinates `y`
(`2`) and `x` (`3`) of the variable, and the guard `n` (`4`); the domain is `[0, n - 1]`. -/
def solveBody (ruleF : Fm 5) : Fm 5 :=
  .and (Fm.eq (.var 0) (.const 0))
    (.or (Fm.eq (.var 1) (.var 4))
      (.or (.ex (.add (.var 1) (.const 1)) (factF (.var 5) (.var 4) (.var 3) (.var 0)))
        ruleF))

/-- The environment of the rule of a stage at the quadruple `(x, y, w, d)`. -/
abbrev solveEnv (n x y w d : Nat) : Env 5 :=
  extend d (extend w (extend y (extend x (fun _ => n))))

theorem eval_solveBody (ruleF : Fm 5) (W : Word) (n x y w d : Nat) :
    (solveBody ruleF).eval W (solveEnv n x y w d) ↔
      d = 0 ∧ (w = n ∨ (∃ w₀, w₀ < w + 1 ∧ CBit W n x y w₀ 0) ∨
        ruleF.eval W (solveEnv n x y w d)) := by
  simp only [solveBody, Fm.eval_and, Fm.eval_eq, Fm.eval_or, Fm.eval_ex, eval_factF,
    NumExpr.eval, extend_zero, extend_at_one, extend_at_two, extend_at_three, extend_at_four,
    extend_at_five]

/-! ## Soundness and the largest solution -/

section

variable (ruleF : Fm 5) (v : Word) (C : Con (Nat × Nat) → Prop)

/-- **Soundness of the stage.** If `ruleF` derives only facts that the rules of the
constraints of `C` derive, every solution of `C` with values below `|v|` respects all facts of
the stage. -/
theorem facts_sound
    (hrule : ∀ W, Staged quadsM v W → ∀ x y w, x ≤ v.length → y ≤ v.length → w ≤ v.length →
      ruleF.eval W (solveEnv v.length x y w 0) → RuleStep C (FactW W v.length) (x, y) w)
    {g : Nat × Nat → Nat} (hg : ∀ c, C c → c.Holds g) (hgn : ∀ p, g p < v.length)
    {x y w : Nat} (hx : x ≤ v.length) (hy : y ≤ v.length) (hw : w ≤ v.length)
    (h : CBit (relStage (solveBody ruleF) v) v.length x y w 0) : g (x, y) < w := by
  have key := relStage_induction (solveBody ruleF) v (fun a b c d => d = 0 → g (a, b) < c)
    (by
      intro W hW hs a b c d ha hb hc hd hbody
      rw [eval_solveBody] at hbody
      obtain ⟨rfl, hcase⟩ := hbody
      intro _
      rcases hcase with rfl | ⟨w₀, hw₀, hbit⟩ | hr
      · exact hgn _
      · have := hs a b w₀ 0 ha hb (by omega) (Nat.zero_le _) hbit rfl
        omega
      · refine ruleStep_sound hg (fun p w' hp => ?_) (hrule W hW a b c ha hb hc hr)
        obtain ⟨h1, h2, h3, h4⟩ := hp
        exact hs p.1 p.2 w' 0 h1 h2 h3 (Nat.zero_le _) h4 rfl)
    hx hy hw (Nat.zero_le _) h
  exact key rfl

/-- **The stage decides the system.** Let the variables `Var` of the system `C` have
coordinates at most `|v|`, let `ruleF` derive only what the rules of `C` derive, and let it
derive on the stage all that the rules of `C` derive at the variables. Then `C` has a solution
with values below `|v|` exactly if the stage has no fact `(x, y, 0, 0)` at a variable. -/
theorem solve_iff (hn : 1 ≤ v.length) (Var : Nat × Nat → Prop)
    (hVar : ∀ p, Var p → p.1 ≤ v.length ∧ p.2 ≤ v.length)
    (hvar : ∀ c, C c → ∀ p, c.Mem p → Var p)
    (hrule : ∀ W, Staged quadsM v W → ∀ x y w, x ≤ v.length → y ≤ v.length → w ≤ v.length →
      ruleF.eval W (solveEnv v.length x y w 0) → RuleStep C (FactW W v.length) (x, y) w)
    (hrule' : ∀ x y w, Var (x, y) → w ≤ v.length →
      RuleStep C (FactW (relStage (solveBody ruleF) v) v.length) (x, y) w →
      ruleF.eval (relStage (solveBody ruleF) v) (solveEnv v.length x y w 0)) :
    (∃ g : Nat × Nat → Nat, (∀ p, g p < v.length) ∧ ∀ c, C c → c.Holds g) ↔
      ∀ p, Var p → ¬ CBit (relStage (solveBody ruleF) v) v.length p.1 p.2 0 0 := by
  constructor
  · rintro ⟨g, hgn, hg⟩ p hp hbit
    obtain ⟨h1, h2⟩ := hVar p hp
    have := facts_sound ruleF v C hrule hg hgn h1 h2 (Nat.zero_le _) hbit
    omega
  · intro h0
    obtain ⟨g, hgD, hg⟩ := exists_solution (D := v.length - 1)
      (A := FactW (relStage (solveBody ruleF) v) v.length) Var hvar
      (by
        intro p w hp hw hder
        obtain ⟨h1, h2⟩ := hVar p hp
        refine ⟨h1, h2, by omega, ?_⟩
        apply relStage_closed (solveBody ruleF) v h1 h2 (by omega) (Nat.zero_le _)
        rw [eval_solveBody]
        refine ⟨rfl, ?_⟩
        rcases hder with hw' | ⟨w₀, hle, hf⟩ | hr
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl ⟨w₀, by omega, hf.2.2.2⟩)
        · exact Or.inr (Or.inr (hrule' p.1 p.2 w hp (by omega) hr)))
      (fun p hp hf => h0 p hp hf.2.2.2)
    exact ⟨g, fun p => by have := hgD p; omega, hg⟩

end

/-! ## A condition on every cell, after a stage behind a padded input -/

/-- The word `u`, padded with `M |u|` zeros, followed by the bitmap of the relation that is
the closure of the rule `body`. -/
def relWordM (M : NumExpr 1) (body : Fm 5) (u : Word) : Word := relStage body (pad M u)

theorem polyTime_relWordM (M : NumExpr 1) (body : Fm 5) : PolyTime (relWordM M body) := by
  have h : PolyTime (fun u => relStage body (pad M u)) :=
    polyTime_comp (polyTime_relStage body) (polyTime_pad _)
  exact h

/-- The word of a stage reads the input. -/
theorem reads_relWordM (M : NumExpr 1) (body : Fm 5) (u : Word) :
    Reads u (relWordM M body u) (pad M u).length :=
  reads_pad _ u (staged_relStage body _).extends

/-- **A condition on every cell is decided in polynomial time.** If the yes-instances are the
words `u` such that every cell of `u` satisfies the formula `ok` on the word of the stage of a
relation (behind `u` padded with `M |u|` zeros), the language is in P. -/
theorem inP_of_cellCheckM (M : NumExpr 1) (body : Fm 5) (ok : Fm 3) {P : Word → Prop}
    (hP : ∀ u, P u ↔ ∀ x y : Nat, x ≤ (pad M u).length → y ≤ (pad M u).length →
      InSW (relWordM M body u) (pad M u).length x y →
      ok.eval (relWordM M body u) (extend y (extend x (fun _ => (pad M u).length)))) :
    InP P := by
  have hL : InP (fun w : Word => ∀ j, j < w.length →
      (cellCheckF ok).eval w (extend j (fun _ => w.length))) :=
    inP_of_forall_formula (.var 0) (cellCheckF ok) (fun _ => Iff.rfl)
  refine InP.congr (InP.comp hL (polyTime_relWordM M body)) (fun u => ?_)
  rw [hP u]
  generalize hv : pad M u = v
  have hw : relWordM M body u = relStage body v := by rw [← hv]; rfl
  rw [hw]
  generalize hn : v.length = n
  have hlen : (relStage body v).length = n + quadsM.eval (fun _ => n) := by
    rw [length_relStage, hn]; rfl
  have hq := le_quads n
  have key : ∀ j, (cellCheckF ok).eval (relStage body v)
      (extend j (fun _ => (relStage body v).length)) ↔
      ((n + 1) * (n + 1) ≤ j ∨ ∃ x, x < n + 1 ∧ ∃ y, y < n + 1 ∧ j = idx2 (n + 1) x y ∧
        (OutSW (relStage body v) n x y ∨
          ok.eval (relStage body v) (extend y (extend x (fun _ => n))))) := by
    intro j
    unfold cellCheckF
    rw [Fm.eval_exLen monoSize_quadsM _ _ _ _
      (by simp only [NumExpr.eval, extend_at_one]; exact hlen)]
    simp only [Fm.eval_or, Fm.eval_le, Fm.eval_ex2, Fm.eval_and, Fm.eval_eq, eval_idx2E,
      eval_outSF, Fm.eval_rename, extend_okRen, NumExpr.eval, extend_zero, extend_at_one,
      extend_at_two, extend_at_three]
  constructor
  · intro h x y hx hy hin
    have hj : idx2 (n + 1) x y < (n + 1) * (n + 1) := idx2_lt (by omega) (by omega)
    have hj' : idx2 (n + 1) x y < (relStage body v).length := by
      rw [hlen]
      show _ < n + quads n
      omega
    have := (key _).mp (h _ hj')
    rcases this with h1 | ⟨x', hx', y', hy', he, h2⟩
    · omega
    · obtain ⟨rfl, rfl⟩ := idx2_inj (W := n + 1) (a := x) (b := y) (a' := x') (b' := y')
        (by omega) hy' he
      rcases h2 with h2 | h2
      · exact absurd hin ((outSW_iff_not _ _ _ _).mp h2)
      · exact h2
  · intro h j _
    rw [key]
    by_cases hj : (n + 1) * (n + 1) ≤ j
    · exact Or.inl hj
    · obtain ⟨x, y, hx, hy, rfl⟩ := exists_idx2 (Nat.lt_of_not_le hj)
      refine Or.inr ⟨x, hx, y, hy, rfl, ?_⟩
      by_cases hin : InSW (relStage body v) n x y
      · exact Or.inr (h x y (by omega) (by omega) hin)
      · exact Or.inl ((outSW_iff_not _ _ _ _).mpr hin)

end Tiling.Wang4
