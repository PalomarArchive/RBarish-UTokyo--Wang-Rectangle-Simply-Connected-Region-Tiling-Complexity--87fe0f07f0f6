module

public import Tiling.Wang4.MsgAutForm
import Lean.Elab.Tactic.Omega

/-!
# Messages as layered automata: the rules as formulas

The rule of the stage of the algorithm of message automata (`autBody`) is a formula in the
variables `D`, `C`, `y`, `x` (the variables `0` to `3`) and `n` (the variable `4`): three
states below `n + 1` exist such that one of the rules of the facts holds. The rules are the
start and the steps of the checked prefixes, the end and the steps of the checked suffixes,
and for the north and the south side the start and the steps of the free prefixes, the end
and the steps of the free suffixes, and the transitions. Inside the three quantifiers the
variables are the three states (the variables `0` to `2`, the innermost first), then `D`, `C`,
`y`, `x` and `n` (the variables `3` to `7`). The meaning of the rule on a word is
`eval_autBody`.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## The rules read in a word -/

section Rules

variable (T : List WangTile) (w : Word) (n x y C D e1 e2 e3 : Nat)

/-- The rule of the start of a checked prefix. -/
def GpreStartW : Prop :=
  ∃ a, a ≤ 1 ∧ C = 0 ∧ D = a ∧ InSW w n x y ∧ OutSW w n (x - 1) y ∧ MarkW w n x y .west a

/-- The rule of a step of a checked prefix, through the cell `(x - 1, y)`, from the states
`(e1, e2)` to the states `(C, e3)`. -/
def GpreStepW : Prop :=
  ∃ t ∈ T, D = e3 * 16 + t.east ∧ InSW w n (x - 1) y ∧
    RBit w n (x - 1) y e1 (e2 * 16 + t.west) ∧ SideStepW w n .north (x - 1) y e1 t.north C ∧
    SideStepW w n .south (x - 1) y e2 t.south e3

/-- The rule of the end of a checked suffix. -/
def GsufEndW : Prop :=
  ∃ a, a ≤ 1 ∧ C = 0 ∧ D = kGsuf a ∧ OutSW w n x y ∧ InSW w n (x - 1) y ∧
    MarkW w n (x - 1) y .east a

/-- The rule of a step of a checked suffix, through the cell `(x, y)`, from the states
`(C, e1)` to the states `(e2, e3)`. -/
def GsufStepW : Prop :=
  ∃ t ∈ T, D = e1 * 16 + kGsuf t.west ∧ InSW w n x y ∧
    RBit w n (x + 1) y e2 (e3 * 16 + kGsuf t.east) ∧ SideStepW w n .north x y C t.north e2 ∧
    SideStepW w n .south x y e1 t.south e3

/-- The rule of the start of a free prefix of the side `v`, after the checked prefix with the
states `(e1, e2)`. -/
def FpreStartW (v : Side) : Prop :=
  ∃ a, a ≤ 1 ∧ D = kFpre v a ∧ qOn v e1 e2 = 0 ∧ C = qOn v.opposite e1 e2 ∧ InSW w n x y ∧
    InSW w n x (nbY v y) ∧ StartW w n v x y ∧ RBit w n x y e1 (e2 * 16 + a)

/-- The rule of a step of a free prefix of the side `v`, through the cell `(x - 1, y)`, from
the state `e1` to the state `C`. -/
def FpreStepW (v : Side) : Prop :=
  ∃ t ∈ T, D = kFpre v t.east ∧ InSW w n (x - 1) y ∧ InSW w n (x - 1) (nbY v y) ∧
    NotEndW w n v (x - 1) y ∧ RBit w n (x - 1) y e1 (kFpre v t.west) ∧
    SideStepW w n v.opposite (x - 1) y e1 (t.color v.opposite) C

/-- The rule of the end of a free suffix of the side `v`, before the checked suffix with the
states `(e1, e2)`. -/
def FsufEndW (v : Side) : Prop :=
  ∃ a, a ≤ 1 ∧ D = kFsuf v a ∧ qOn v e1 e2 = 0 ∧ C = qOn v.opposite e1 e2 ∧
    InSW w n (x - 1) y ∧ InSW w n (x - 1) (nbY v y) ∧ EndW w n v (x - 1) y ∧
    RBit w n x y e1 (e2 * 16 + kGsuf a)

/-- The rule of a step of a free suffix of the side `v`, through the cell `(x, y)`, from the
state `C` to the state `e1`. -/
def FsufStepW (v : Side) : Prop :=
  ∃ t ∈ T, D = kFsuf v t.west ∧ InSW w n x y ∧ InSW w n x (nbY v y) ∧
    RBit w n (x + 1) y e1 (kFsuf v t.east) ∧
    SideStepW w n v.opposite x y C (t.color v.opposite) e1

/-- The rule of a transition toward the side `v` on the column of the cell `(x, y)`, from the
state `C` to the state `e3`, where the scan goes from the state `e1` to the state `e2` on the
other side. -/
def TrW (v : Side) : Prop :=
  ∃ t ∈ T, D = e3 * 16 + kTr v (t.color v) ∧ InSW w n x y ∧ InSW w n x (nbY v y) ∧
    RBit w n x y e1 (kFpre v t.west) ∧ SideStepW w n v.opposite x y e1 (t.color v.opposite) e2 ∧
    RBit w n (x + 1) y e2 (kFsuf v t.east) ∧
    (StartW w n v x y ∧ C = 0 ∨ NotStartW w n v x y ∧ C = num t.west e1) ∧
    (EndW w n v x y ∧ e3 = 0 ∨ NotEndW w n v x y ∧ e3 = num t.east e2)

/-- The rules of the side `v`. -/
def VertW (v : Side) : Prop :=
  FpreStartW w n x y C D e1 e2 v ∨ FpreStepW T w n x y C D e1 v ∨
    FsufEndW w n x y C D e1 e2 v ∨ FsufStepW T w n x y C D e1 v ∨ TrW T w n x y C D e1 e2 e3 v

end Rules

/-! ## The formulas of the rules -/

/-- The variable of the third state. -/
abbrev vE3 : NumExpr 8 := .var 0
/-- The variable of the second state. -/
abbrev vE2 : NumExpr 8 := .var 1
/-- The variable of the first state. -/
abbrev vE1 : NumExpr 8 := .var 2
/-- The variable of the fourth number of the quadruple. -/
abbrev vD : NumExpr 8 := .var 3
/-- The variable of the third number of the quadruple. -/
abbrev vC : NumExpr 8 := .var 4
/-- The variable of the line. -/
abbrev vY : NumExpr 8 := .var 5
/-- The variable of the column. -/
abbrev vX : NumExpr 8 := .var 6
/-- The variable of the guard. -/
abbrev vN : NumExpr 8 := .var 7

/-- The formula of `GpreStartW`. -/
def gpreStartF : Fm 8 :=
  anyBit fun a =>
    .and (Fm.eq vC (.const 0)) (.and (Fm.eq vD (.const a)) (.and (inSF vN vX vY)
      (.and (outSF vN (.sub vX (.const 1)) vY) (markF vN vX vY .west (.const a)))))

/-- The formula of `GpreStepW`. -/
def gpreStepF (T : List WangTile) : Fm 8 :=
  anyTile T fun t =>
    .and (Fm.eq vD (.add (.mul vE3 (.const 16)) (.const t.east)))
      (.and (inSF vN (.sub vX (.const 1)) vY)
        (.and (rbitF vN (.sub vX (.const 1)) vY vE1 (.add (.mul vE2 (.const 16)) (.const t.west)))
          (.and (sideStepF .north vN (.sub vX (.const 1)) vY vE1 t.north vC)
            (sideStepF .south vN (.sub vX (.const 1)) vY vE2 t.south vE3))))

/-- The formula of `GsufEndW`. -/
def gsufEndF : Fm 8 :=
  anyBit fun a =>
    .and (Fm.eq vC (.const 0)) (.and (Fm.eq vD (.const (kGsuf a))) (.and (outSF vN vX vY)
      (.and (inSF vN (.sub vX (.const 1)) vY)
        (markF vN (.sub vX (.const 1)) vY .east (.const a)))))

/-- The formula of `GsufStepW`. -/
def gsufStepF (T : List WangTile) : Fm 8 :=
  anyTile T fun t =>
    .and (Fm.eq vD (.add (.mul vE1 (.const 16)) (.const (kGsuf t.west))))
      (.and (inSF vN vX vY)
        (.and (rbitF vN (.add vX (.const 1)) vY vE2
            (.add (.mul vE3 (.const 16)) (.const (kGsuf t.east))))
          (.and (sideStepF .north vN vX vY vC t.north vE2)
            (sideStepF .south vN vX vY vE1 t.south vE3))))

/-- The formula of `FpreStartW`. -/
def fpreStartF (v : Side) : Fm 8 :=
  anyBit fun a =>
    .and (Fm.eq vD (.const (kFpre v a))) (.and (Fm.eq (qOnE v vE1 vE2) (.const 0))
      (.and (Fm.eq vC (qOnE v.opposite vE1 vE2)) (.and (inSF vN vX vY)
        (.and (inSF vN vX (nbYE v vY)) (.and (startF v vN vX vY)
          (rbitF vN vX vY vE1 (.add (.mul vE2 (.const 16)) (.const a))))))))

/-- The formula of `FpreStepW`. -/
def fpreStepF (T : List WangTile) (v : Side) : Fm 8 :=
  anyTile T fun t =>
    .and (Fm.eq vD (.const (kFpre v t.east))) (.and (inSF vN (.sub vX (.const 1)) vY)
      (.and (inSF vN (.sub vX (.const 1)) (nbYE v vY))
        (.and (notEndF v vN (.sub vX (.const 1)) vY)
          (.and (rbitF vN (.sub vX (.const 1)) vY vE1 (.const (kFpre v t.west)))
            (sideStepF v.opposite vN (.sub vX (.const 1)) vY vE1 (t.color v.opposite) vC)))))

/-- The formula of `FsufEndW`. -/
def fsufEndF (v : Side) : Fm 8 :=
  anyBit fun a =>
    .and (Fm.eq vD (.const (kFsuf v a))) (.and (Fm.eq (qOnE v vE1 vE2) (.const 0))
      (.and (Fm.eq vC (qOnE v.opposite vE1 vE2)) (.and (inSF vN (.sub vX (.const 1)) vY)
        (.and (inSF vN (.sub vX (.const 1)) (nbYE v vY))
          (.and (endF v vN (.sub vX (.const 1)) vY)
            (rbitF vN vX vY vE1 (.add (.mul vE2 (.const 16)) (.const (kGsuf a)))))))))

/-- The formula of `FsufStepW`. -/
def fsufStepF (T : List WangTile) (v : Side) : Fm 8 :=
  anyTile T fun t =>
    .and (Fm.eq vD (.const (kFsuf v t.west))) (.and (inSF vN vX vY)
      (.and (inSF vN vX (nbYE v vY))
        (.and (rbitF vN (.add vX (.const 1)) vY vE1 (.const (kFsuf v t.east)))
          (sideStepF v.opposite vN vX vY vC (t.color v.opposite) vE1))))

/-- The formula of `TrW`. -/
def trF (T : List WangTile) (v : Side) : Fm 8 :=
  anyTile T fun t =>
    .and (Fm.eq vD (.add (.mul vE3 (.const 16)) (.const (kTr v (t.color v)))))
      (.and (inSF vN vX vY) (.and (inSF vN vX (nbYE v vY))
        (.and (rbitF vN vX vY vE1 (.const (kFpre v t.west)))
          (.and (sideStepF v.opposite vN vX vY vE1 (t.color v.opposite) vE2)
            (.and (rbitF vN (.add vX (.const 1)) vY vE2 (.const (kFsuf v t.east)))
              (.and (.or (.and (startF v vN vX vY) (Fm.eq vC (.const 0)))
                  (.and (notStartF v vN vX vY) (Fm.eq vC (numE t.west vE1))))
                (.or (.and (endF v vN vX vY) (Fm.eq vE3 (.const 0)))
                  (.and (notEndF v vN vX vY) (Fm.eq vE3 (numE t.east vE2))))))))))

/-- The formulas of the rules of the side `v`. -/
def vertF (T : List WangTile) (v : Side) : Fm 8 :=
  Fm.anyOf [fpreStartF v, fpreStepF T v, fsufEndF v, fsufStepF T v, trF T v]

/-- Three states below `n + 1`, for a formula in the variables `D`, `C`, `y`, `x` and `n`. -/
def ex3 (φ : Fm 8) : Fm 5 :=
  .ex (.add (.var 4) (.const 1)) (.ex (.add (.var 5) (.const 1))
    (.ex (.add (.var 6) (.const 1)) φ))

/-- **The rule of the stage of the algorithm of message automata.** -/
def autBody (T : List WangTile) : Fm 5 :=
  ex3 (Fm.anyOf [gpreStartF, gpreStepF T, gsufEndF, gsufStepF T, vertF T .north,
    vertF T .south])

/-! ## The meaning of the formulas -/

section Eval

variable (T : List WangTile) (w : Word) (n x y C D e1 e2 e3 : Nat)

/-- The environment of the rules. -/
abbrev env8 : Env 8 :=
  extend e3 (extend e2 (extend e1 (extend D (extend C (extend y (extend x (fun _ => n)))))))

theorem eval_gpreStartF :
    gpreStartF.eval w (env8 n x y C D e1 e2 e3) ↔ GpreStartW w n x y C D := by
  simp only [gpreStartF, GpreStartW, eval_anyBit, Fm.eval_and, Fm.eval_eq, eval_inSF,
    eval_outSF, eval_markF, NumExpr.eval, env8, extend_zero, extend_at_one, extend_at_two,
    extend_at_three, extend_at_four, extend_at_five, extend_at_six, extend_at_seven]

theorem eval_gpreStepF :
    (gpreStepF T).eval w (env8 n x y C D e1 e2 e3) ↔ GpreStepW T w n x y C D e1 e2 e3 := by
  simp only [gpreStepF, GpreStepW, eval_anyTile, Fm.eval_and, Fm.eval_eq, eval_inSF,
    eval_rbitF, eval_sideStepF, NumExpr.eval, env8, extend_zero, extend_at_one, extend_at_two,
    extend_at_three, extend_at_four, extend_at_five, extend_at_six, extend_at_seven]

theorem eval_gsufEndF :
    gsufEndF.eval w (env8 n x y C D e1 e2 e3) ↔ GsufEndW w n x y C D := by
  simp only [gsufEndF, GsufEndW, eval_anyBit, Fm.eval_and, Fm.eval_eq, eval_inSF,
    eval_outSF, eval_markF, NumExpr.eval, env8, extend_zero, extend_at_one, extend_at_two,
    extend_at_three, extend_at_four, extend_at_five, extend_at_six, extend_at_seven]

theorem eval_gsufStepF :
    (gsufStepF T).eval w (env8 n x y C D e1 e2 e3) ↔ GsufStepW T w n x y C D e1 e2 e3 := by
  simp only [gsufStepF, GsufStepW, eval_anyTile, Fm.eval_and, Fm.eval_eq, eval_inSF,
    eval_rbitF, eval_sideStepF, NumExpr.eval, env8, extend_zero, extend_at_one, extend_at_two,
    extend_at_three, extend_at_four, extend_at_five, extend_at_six, extend_at_seven]

theorem eval_fpreStartF (v : Side) :
    (fpreStartF v).eval w (env8 n x y C D e1 e2 e3) ↔ FpreStartW w n x y C D e1 e2 v := by
  simp only [fpreStartF, FpreStartW, eval_anyBit, Fm.eval_and, Fm.eval_eq, eval_inSF,
    eval_nbYE, eval_startF, eval_rbitF, eval_qOnE, NumExpr.eval, env8, extend_zero,
    extend_at_one, extend_at_two, extend_at_three, extend_at_four, extend_at_five,
    extend_at_six, extend_at_seven]

theorem eval_fpreStepF (v : Side) :
    (fpreStepF T v).eval w (env8 n x y C D e1 e2 e3) ↔ FpreStepW T w n x y C D e1 v := by
  simp only [fpreStepF, FpreStepW, eval_anyTile, Fm.eval_and, Fm.eval_eq, eval_inSF,
    eval_nbYE, eval_notEndF, eval_rbitF, eval_sideStepF, NumExpr.eval, env8, extend_zero,
    extend_at_one, extend_at_two, extend_at_three, extend_at_four, extend_at_five,
    extend_at_six, extend_at_seven]

theorem eval_fsufEndF (v : Side) :
    (fsufEndF v).eval w (env8 n x y C D e1 e2 e3) ↔ FsufEndW w n x y C D e1 e2 v := by
  simp only [fsufEndF, FsufEndW, eval_anyBit, Fm.eval_and, Fm.eval_eq, eval_inSF,
    eval_nbYE, eval_endF, eval_rbitF, eval_qOnE, NumExpr.eval, env8, extend_zero,
    extend_at_one, extend_at_two, extend_at_three, extend_at_four, extend_at_five,
    extend_at_six, extend_at_seven]

theorem eval_fsufStepF (v : Side) :
    (fsufStepF T v).eval w (env8 n x y C D e1 e2 e3) ↔ FsufStepW T w n x y C D e1 v := by
  simp only [fsufStepF, FsufStepW, eval_anyTile, Fm.eval_and, Fm.eval_eq, eval_inSF,
    eval_nbYE, eval_rbitF, eval_sideStepF, NumExpr.eval, env8, extend_zero, extend_at_one,
    extend_at_two, extend_at_three, extend_at_four, extend_at_five, extend_at_six,
    extend_at_seven]

theorem eval_trF (v : Side) :
    (trF T v).eval w (env8 n x y C D e1 e2 e3) ↔ TrW T w n x y C D e1 e2 e3 v := by
  simp only [trF, TrW, eval_anyTile, Fm.eval_and, Fm.eval_or, Fm.eval_eq, eval_inSF,
    eval_nbYE, eval_startF, eval_notStartF, eval_endF, eval_notEndF, eval_rbitF,
    eval_sideStepF, eval_numE, NumExpr.eval, env8, extend_zero, extend_at_one, extend_at_two,
    extend_at_three, extend_at_four, extend_at_five, extend_at_six, extend_at_seven]

theorem eval_vertF (v : Side) :
    (vertF T v).eval w (env8 n x y C D e1 e2 e3) ↔ VertW T w n x y C D e1 e2 e3 v := by
  simp only [vertF, VertW, Fm.eval_anyOf, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left]
  rw [eval_fpreStartF, eval_fpreStepF, eval_fsufEndF, eval_fsufStepF, eval_trF]

/-- **The meaning of the rule of the stage.** -/
theorem eval_autBody :
    (autBody T).eval w (extend D (extend C (extend y (extend x (fun _ => n))))) ↔
      ∃ e1, e1 < n + 1 ∧ ∃ e2, e2 < n + 1 ∧ ∃ e3, e3 < n + 1 ∧
        (GpreStartW w n x y C D ∨ GpreStepW T w n x y C D e1 e2 e3 ∨ GsufEndW w n x y C D ∨
          GsufStepW T w n x y C D e1 e2 e3 ∨ VertW T w n x y C D e1 e2 e3 .north ∨
          VertW T w n x y C D e1 e2 e3 .south) := by
  have key : ∀ e1 e2 e3 : Nat,
      (Fm.anyOf [gpreStartF, gpreStepF T, gsufEndF, gsufStepF T, vertF T .north,
        vertF T .south]).eval w (env8 n x y C D e1 e2 e3) ↔
      (GpreStartW w n x y C D ∨ GpreStepW T w n x y C D e1 e2 e3 ∨ GsufEndW w n x y C D ∨
          GsufStepW T w n x y C D e1 e2 e3 ∨ VertW T w n x y C D e1 e2 e3 .north ∨
          VertW T w n x y C D e1 e2 e3 .south) := by
    intro e1 e2 e3
    simp only [Fm.eval_anyOf, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left]
    rw [eval_gpreStartF, eval_gpreStepF, eval_gsufEndF, eval_gsufStepF, eval_vertF, eval_vertF]
  simp only [autBody, ex3, Fm.eval_ex, NumExpr.eval, extend_at_one, extend_at_two,
    extend_at_three, extend_at_four, extend_at_five, extend_at_six]
  constructor
  · rintro ⟨e1, h1, e2, h2, e3, h3, h⟩
    exact ⟨e1, h1, e2, h2, e3, h3, (key e1 e2 e3).mp h⟩
  · rintro ⟨e1, h1, e2, h2, e3, h3, h⟩
    exact ⟨e1, h1, e2, h2, e3, h3, (key e1 e2 e3).mpr h⟩

end Eval

end Tiling.Wang4
