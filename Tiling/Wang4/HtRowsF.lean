module

public import Tiling.Wang4.HtRowCons
public import Tiling.Wang4.HtPotP
import Lean.Elab.Tactic.Omega

/-!
# The palette `{1, 2, 4, 9}`: formulas for the free cells and the rules

Formulas that read, in a word that shows the input `u`, the forced and the free cells
(`forcedF`, `freeF`, `notFreeF`), the frame of the free cells (`frF`), and the rules of the
propagation of upper bounds for the system of the heights (`rowRuleF`, `eval_rowRuleF`), for a
frame with the colors `0` and `1`.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo Tiling.Poly Complexity Complexity.StackTableauEmitter

section Formulas

variable {m : Nat}

/-- The formula of a forced cell. -/
def forcedF (n X Y : NumExpr m) : Fm m :=
  .and (inSF n X Y) (.and (outSF n X (.add Y (.const 1))) (markF n X Y .south (.const 1)))

/-- The formula of a free cell. -/
def freeF (n X Y : NumExpr m) : Fm m :=
  .and (inSF n X Y) (.or (inSF n X (.add Y (.const 1))) (notMarkF n X Y .south (.const 1)))

/-- The formula of a cell that is not free. -/
def notFreeF (n X Y : NumExpr m) : Fm m :=
  .or (outSF n X Y) (.and (outSF n X (.add Y (.const 1))) (markF n X Y .south (.const 1)))

/-- The formula: the side `d` of the cell `(X, Y)`, whose neighbor `(X', Y')` is not free, has
the color `f` in the frame of the free cells. -/
def frF (n X Y X' Y' : NumExpr m) (d : Side) (f : Nat) : Fm m :=
  .or (.and (forcedF n X' Y') (Fm.ofBool (f == 0)))
    (.and (outSF n X' Y') (markF n X Y d (.const f)))

end Formulas

section Semantics

variable {u W : Word} {n : Nat}

theorem cast_succ_pair (X Y : Nat) :
    (((X : Nat) : Int), ((Y + 1 : Nat) : Int)) = ((X : Int), (Y : Int) + 1) := by
  simp only [Prod.mk.injEq, true_and]
  omega

/-- A forced cell read in a word. -/
theorem forced_iff (hR : Reads u W n) (hF : FrameOK u) (X Y : Nat) :
    (InSW W n X Y ∧ OutSW W n X (Y + 1) ∧ MarkW W n X Y .south 1) ↔
      Forced (wordCells u) (frameOfWord u) ((X : Int), (Y : Int)) := by
  rw [hR.cell, outSW_iff_not, hR.cell, hR.mark, cast_succ_pair]
  unfold Forced
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    have hn : ¬ wordCells u (neighbor ((X : Int), (Y : Int)) .south) := by
      simp only [neighbor]; exact h2
    exact ((wordMarks_iff_frameOfWord hF h1 hn 1).mp h3).symm
  · rintro ⟨h1, h2, h3⟩
    have hn : ¬ wordCells u (neighbor ((X : Int), (Y : Int)) .south) := by
      simp only [neighbor]; exact h2
    exact ⟨h1, h2, (wordMarks_iff_frameOfWord hF h1 hn 1).mpr h3.symm⟩

theorem eval_forcedF {m : Nat} (hR : Reads u W n) (hF : FrameOK u) (nE X Y : NumExpr m)
    (env : Env m) (hn : nE.eval env = n) :
    (forcedF nE X Y).eval W env ↔
      Forced (wordCells u) (frameOfWord u) (((X.eval env : Nat) : Int), ((Y.eval env : Nat) : Int))
    := by
  simp only [forcedF, Fm.eval_and, eval_inSF, eval_outSF, eval_markF, NumExpr.eval, hn]
  exact forced_iff hR hF _ _

theorem eval_freeF {m : Nat} (hR : Reads u W n) (hF : FrameOK u) (nE X Y : NumExpr m)
    (env : Env m) (hn : nE.eval env = n) :
    (freeF nE X Y).eval W env ↔
      FreeN (wordCells u) (frameOfWord u) (X.eval env) (Y.eval env) := by
  simp only [freeF, Fm.eval_and, Fm.eval_or, eval_inSF, eval_notMarkF, NumExpr.eval, hn]
  unfold FreeN Free
  rw [← forced_iff hR hF, hR.cell]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun ⟨_, h3, h4⟩ => ?_⟩
    rcases h2 with h2 | h2
    · exact (outSW_iff_not _ _ _ _).mp h3 h2
    · exact h2 h4
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_cases h3 : InSW W n (X.eval env) (Y.eval env + 1)
    · exact Or.inl h3
    · exact Or.inr fun h4 => h2 ⟨h1, (outSW_iff_not _ _ _ _).mpr h3, h4⟩

theorem eval_notFreeF {m : Nat} (hR : Reads u W n) (hF : FrameOK u) (nE X Y : NumExpr m)
    (env : Env m) (hn : nE.eval env = n) :
    (notFreeF nE X Y).eval W env ↔
      ¬ FreeN (wordCells u) (frameOfWord u) (X.eval env) (Y.eval env) := by
  rw [← eval_freeF hR hF nE X Y env hn]
  simp only [notFreeF, freeF, Fm.eval_and, Fm.eval_or, eval_inSF, eval_outSF, eval_markF,
    eval_notMarkF, NumExpr.eval, hn, outSW_iff_not]
  constructor
  · rintro (h | ⟨h1, h2⟩) ⟨h3, h4⟩
    · exact h h3
    · rcases h4 with h4 | h4
      · exact h1 h4
      · exact h4 h2
  · intro h
    by_cases h3 : InSW W n (X.eval env) (Y.eval env)
    · by_cases h4 : InSW W n (X.eval env) (Y.eval env + 1)
      · exact absurd ⟨h3, Or.inl h4⟩ h
      · by_cases h5 : MarkW W n (X.eval env) (Y.eval env) .south 1
        · exact Or.inr ⟨h4, h5⟩
        · exact absurd ⟨h3, Or.inr h5⟩ h
    · exact Or.inl h3

/-- The frame of the free cells read in a word: the side `d` of the free cell `(X, Y)`, whose
neighbor `(X', Y')` is not free. -/
theorem eval_frF {m : Nat} (hR : Reads u W n) (hF : FrameOK u) (nE X Y X' Y' : NumExpr m)
    (d : Side) (f : Nat) (env : Env m) (hn : nE.eval env = n)
    (hc : wordCells u (((X.eval env : Nat) : Int), ((Y.eval env : Nat) : Int)))
    (hnb : neighbor (((X.eval env : Nat) : Int), ((Y.eval env : Nat) : Int)) d =
      (((X'.eval env : Nat) : Int), ((Y'.eval env : Nat) : Int)))
    (hnf : ¬ FreeN (wordCells u) (frameOfWord u) (X'.eval env) (Y'.eval env)) :
    (frF nE X Y X' Y' d f).eval W env ↔
      frN (wordCells u) (frameOfWord u) (X.eval env) (Y.eval env) d = f := by
  simp only [frF, Fm.eval_or, Fm.eval_and, Fm.eval_ofBool, beq_iff_eq, eval_outSF, eval_markF,
    NumExpr.eval, hn]
  rw [eval_forcedF hR hF nE X' Y' env hn]
  unfold frN
  by_cases hfo : Forced (wordCells u) (frameOfWord u)
      (((X'.eval env : Nat) : Int), ((Y'.eval env : Nat) : Int))
  · rw [freeFrame_of_forced (by rw [hnb]; exact hfo)]
    have : ¬ OutSW W n (X'.eval env) (Y'.eval env) := by
      rw [outSW_iff_not, hR.cell]
      exact fun h => h hfo.1
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h.symm
      · exact absurd h this
    · intro h
      exact Or.inl ⟨hfo, h.symm⟩
  · rw [freeFrame_of_not_forced (by rw [hnb]; exact hfo)]
    have hout : ¬ wordCells u (((X'.eval env : Nat) : Int), ((Y'.eval env : Nat) : Int)) :=
      fun h => hnf ⟨h, hfo⟩
    have hout' : ¬ wordCells u (neighbor (((X.eval env : Nat) : Int),
        ((Y.eval env : Nat) : Int)) d) := by rw [hnb]; exact hout
    rw [hR.mark, wordMarks_iff_frameOfWord hF hc hout' f]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h hfo
      · exact h.symm
    · intro h
      exact Or.inr ⟨(outSW_iff_not _ _ _ _).mpr ((not_congr (hR.cell _ _)).mpr hout), h.symm⟩

end Semantics

theorem oddB_add (a b : Nat) : oddB (a + b) = true ↔ oddB a ≠ oddB b := by
  unfold oddB
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;> simp [ha, hb] <;> omega

end Tiling.Wang4
