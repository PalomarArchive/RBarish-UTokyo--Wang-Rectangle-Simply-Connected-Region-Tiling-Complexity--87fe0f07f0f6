module

public import Tiling.Wang4.MsgForm
import Lean.Elab.Tactic.Omega

/-!
# Messages of special-column words: the rules as formulas

The rule of the stage of the algorithm (`msgBody`) is a formula in the variables `kind`, `a`,
`y`, `x` (the variables `0` to `3`) and `n` (the variable `4`), a finite disjunction of the
rules of the facts: the start and the steps of the prefixes, the end and the steps of the
suffixes, and the messages `key` and `zero` of the north and the south side. Its meaning on a
word is the disjunction of the conditions `PreStartW`, `PreStepW`, `SufEndW`, `SufStepW`,
`KeyW` and `ZeroW` (`eval_msgBody`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo Tiling.Poly Complexity Complexity.StackTableauEmitter

section Formulas

variable {p : Nat}

/-- A disjunction over the two values of a flag. -/
def anyBool (f : Bool → Fm p) : Fm p := .or (f false) (f true)

theorem eval_anyBool (f : Bool → Fm p) (w : Word) (env : Env p) :
    (anyBool f).eval w env ↔ ∃ b, (f b).eval w env := by
  simp only [anyBool, Fm.eval_or]
  constructor
  · rintro (h | h)
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  · rintro ⟨b, h⟩
    cases b
    · exact Or.inl h
    · exact Or.inr h

/-- A disjunction over the tiles of a list. -/
def anyTile (T : List WangTile) (f : WangTile → Fm p) : Fm p :=
  Fm.anyOf ((List.range T.length).map fun j => f (tileAt T j))

theorem eval_anyTile (T : List WangTile) (f : WangTile → Fm p) (w : Word) (env : Env p) :
    (anyTile T f).eval w env ↔ ∃ t ∈ T, (f t).eval w env := by
  unfold anyTile
  rw [eval_anyOf_range]
  constructor
  · rintro ⟨j, hj, h⟩
    exact ⟨_, tileAt_mem hj, h⟩
  · rintro ⟨t, ht, h⟩
    obtain ⟨j, hj, rfl⟩ := exists_tileAt ht
    exact ⟨j, hj, h⟩

theorem eval_endF (w : Word) (v : Side) (n x y : NumExpr p) (env : Env p) :
    (endF v n x y).eval w env ↔ EndW w (n.eval env) v (x.eval env) (y.eval env) := by
  simp only [endF, EndW, Fm.eval_or, eval_outSF, eval_nbYE, NumExpr.eval]

end Formulas

/-! ## The rules read in a word -/

section Rules

variable (T : List WangTile) (γ : Nat) (w : Word) (n x y a k : Nat)

/-- The rule of the start of a prefix. -/
def PreStartW : Prop :=
  k = kPre false false ∧ InSW w n x y ∧ OutSW w n (x - 1) y ∧ MarkW w n x y .west a

/-- The rule of a step of a prefix, through the cell `(x - 1, y)`. -/
def PreStepW : Prop :=
  ∃ fN', ∃ fS', ∃ t ∈ T, ∃ fN, ∃ fS, k = kPre fN' fS' ∧ a = t.east ∧ InSW w n (x - 1) y ∧
    CBit w n (x - 1) y t.west (kPre fN fS) ∧ StepW γ w n .north (x - 1) y fN t.north fN' ∧
    StepW γ w n .south (x - 1) y fS t.south fS'

/-- The rule of the end of a suffix. -/
def SufEndW : Prop :=
  k = kSuf false false ∧ OutSW w n x y ∧ InSW w n (x - 1) y ∧ MarkW w n (x - 1) y .east a

/-- The rule of a step of a suffix, through the cell `(x, y)`. -/
def SufStepW : Prop :=
  ∃ fN, ∃ fS, ∃ t ∈ T, ∃ fN', ∃ fS', k = kSuf fN fS ∧ a = t.west ∧ InSW w n x y ∧
    CBit w n (x + 1) y t.east (kSuf fN' fS') ∧ StepW γ w n .north x y fN t.north fN' ∧
    StepW γ w n .south x y fS t.south fS'

/-- The rule of a message with the special column `x` on the side `v`. -/
def KeyW (v : Side) : Prop :=
  k = kKey v ∧ a = 0 ∧ InSW w n x y ∧ InSW w n x (nbY v y) ∧
    ∃ t ∈ T, ∃ fN, ∃ fS, ∃ fN', ∃ fS', (flagOn v fN fS = false ∧ t.color v = 1) ∧
      CBit w n x y t.west (kPre fN fS) ∧
      StepW γ w n v.opposite x y (flagOn v.opposite fN fS) (t.color v.opposite)
        (flagOn v.opposite fN' fS') ∧
      IfEndW w n v x y (flagOn v fN' fS') ∧ CBit w n (x + 1) y t.east (kSuf fN' fS')

/-- The rule of a message of zeros on the side `v`, at the last column `x`. -/
def ZeroW (v : Side) : Prop :=
  k = kZero v ∧ a = 0 ∧ InSW w n x y ∧ InSW w n x (nbY v y) ∧ EndW w n v x y ∧
    ∃ t ∈ T, ∃ fN, ∃ fS, ∃ fN', ∃ fS',
      (flagOn v fN fS = false ∧ t.color v = 0 ∧ flagOn v fN' fS' = false) ∧
      CBit w n x y t.west (kPre fN fS) ∧
      StepW γ w n v.opposite x y (flagOn v.opposite fN fS) (t.color v.opposite)
        (flagOn v.opposite fN' fS') ∧
      CBit w n (x + 1) y t.east (kSuf fN' fS')

end Rules

/-! ## The formulas of the rules -/

/-- The formula of `PreStartW`. -/
def preStartF : Fm 5 :=
  .and (Fm.eq (.var 0) (.const (kPre false false)))
    (.and (inSF (.var 4) (.var 3) (.var 2))
      (.and (outSF (.var 4) (.sub (.var 3) (.const 1)) (.var 2))
        (markF (.var 4) (.var 3) (.var 2) .west (.var 1))))

/-- The formula of `PreStepW`. -/
def preStepF (T : List WangTile) (γ : Nat) : Fm 5 :=
  anyBool fun fN' => anyBool fun fS' => anyTile T fun t => anyBool fun fN => anyBool fun fS =>
    .and (Fm.eq (.var 0) (.const (kPre fN' fS')))
      (.and (Fm.eq (.var 1) (.const t.east))
        (.and (inSF (.var 4) (.sub (.var 3) (.const 1)) (.var 2))
          (.and (cbitF (.var 4) (.sub (.var 3) (.const 1)) (.var 2) (.const t.west)
              (.const (kPre fN fS)))
            (.and (stepF γ .north (.var 4) (.sub (.var 3) (.const 1)) (.var 2) fN t.north fN')
              (stepF γ .south (.var 4) (.sub (.var 3) (.const 1)) (.var 2) fS t.south fS')))))

/-- The formula of `SufEndW`. -/
def sufEndF : Fm 5 :=
  .and (Fm.eq (.var 0) (.const (kSuf false false)))
    (.and (outSF (.var 4) (.var 3) (.var 2))
      (.and (inSF (.var 4) (.sub (.var 3) (.const 1)) (.var 2))
        (markF (.var 4) (.sub (.var 3) (.const 1)) (.var 2) .east (.var 1))))

/-- The formula of `SufStepW`. -/
def sufStepF (T : List WangTile) (γ : Nat) : Fm 5 :=
  anyBool fun fN => anyBool fun fS => anyTile T fun t => anyBool fun fN' => anyBool fun fS' =>
    .and (Fm.eq (.var 0) (.const (kSuf fN fS)))
      (.and (Fm.eq (.var 1) (.const t.west))
        (.and (inSF (.var 4) (.var 3) (.var 2))
          (.and (cbitF (.var 4) (.add (.var 3) (.const 1)) (.var 2) (.const t.east)
              (.const (kSuf fN' fS')))
            (.and (stepF γ .north (.var 4) (.var 3) (.var 2) fN t.north fN')
              (stepF γ .south (.var 4) (.var 3) (.var 2) fS t.south fS')))))

/-- The formula of `KeyW`. -/
def keyF (T : List WangTile) (γ : Nat) (v : Side) : Fm 5 :=
  .and (Fm.eq (.var 0) (.const (kKey v)))
    (.and (Fm.eq (.var 1) (.const 0))
      (.and (inSF (.var 4) (.var 3) (.var 2))
        (.and (inSF (.var 4) (.var 3) (nbYE v (.var 2)))
          (anyTile T fun t => anyBool fun fN => anyBool fun fS => anyBool fun fN' =>
            anyBool fun fS' =>
            .and (Fm.ofBool (flagOn v fN fS == false && t.color v == 1))
              (.and (cbitF (.var 4) (.var 3) (.var 2) (.const t.west) (.const (kPre fN fS)))
                (.and (stepF γ v.opposite (.var 4) (.var 3) (.var 2) (flagOn v.opposite fN fS)
                    (t.color v.opposite) (flagOn v.opposite fN' fS'))
                  (.and (ifEndF v (.var 4) (.var 3) (.var 2) (flagOn v fN' fS'))
                    (cbitF (.var 4) (.add (.var 3) (.const 1)) (.var 2) (.const t.east)
                      (.const (kSuf fN' fS'))))))))))

/-- The formula of `ZeroW`. -/
def zeroF (T : List WangTile) (γ : Nat) (v : Side) : Fm 5 :=
  .and (Fm.eq (.var 0) (.const (kZero v)))
    (.and (Fm.eq (.var 1) (.const 0))
      (.and (inSF (.var 4) (.var 3) (.var 2))
        (.and (inSF (.var 4) (.var 3) (nbYE v (.var 2)))
          (.and (endF v (.var 4) (.var 3) (.var 2))
            (anyTile T fun t => anyBool fun fN => anyBool fun fS => anyBool fun fN' =>
              anyBool fun fS' =>
              .and (Fm.ofBool (flagOn v fN fS == false && t.color v == 0 &&
                  flagOn v fN' fS' == false))
                (.and (cbitF (.var 4) (.var 3) (.var 2) (.const t.west) (.const (kPre fN fS)))
                  (.and (stepF γ v.opposite (.var 4) (.var 3) (.var 2)
                      (flagOn v.opposite fN fS) (t.color v.opposite) (flagOn v.opposite fN' fS'))
                    (cbitF (.var 4) (.add (.var 3) (.const 1)) (.var 2) (.const t.east)
                      (.const (kSuf fN' fS'))))))))))

/-- **The rule of the stage of the algorithm.** -/
def msgBody (T : List WangTile) (γ : Nat) : Fm 5 :=
  Fm.anyOf [preStartF, preStepF T γ, sufEndF, sufStepF T γ, keyF T γ .north, keyF T γ .south,
    zeroF T γ .north, zeroF T γ .south]

section Eval

variable (T : List WangTile) (γ : Nat) (w : Word) (n x y a k : Nat)

theorem eval_preStartF :
    preStartF.eval w (extend k (extend a (extend y (extend x (fun _ => n))))) ↔
      PreStartW w n x y a k := by
  simp only [preStartF, PreStartW, Fm.eval_and, Fm.eval_eq, eval_inSF, eval_outSF, eval_markF,
    NumExpr.eval, extend_zero, extend_at_one, extend_at_two, extend_at_three, extend_at_four]

theorem eval_preStepF :
    (preStepF T γ).eval w (extend k (extend a (extend y (extend x (fun _ => n))))) ↔
      PreStepW T γ w n x y a k := by
  simp only [preStepF, PreStepW, eval_anyBool, eval_anyTile, Fm.eval_and, Fm.eval_eq,
    eval_inSF, eval_cbitF, eval_stepF, NumExpr.eval, extend_zero, extend_at_one, extend_at_two,
    extend_at_three, extend_at_four]

theorem eval_sufEndF :
    sufEndF.eval w (extend k (extend a (extend y (extend x (fun _ => n))))) ↔
      SufEndW w n x y a k := by
  simp only [sufEndF, SufEndW, Fm.eval_and, Fm.eval_eq, eval_inSF, eval_outSF, eval_markF,
    NumExpr.eval, extend_zero, extend_at_one, extend_at_two, extend_at_three, extend_at_four]

theorem eval_sufStepF :
    (sufStepF T γ).eval w (extend k (extend a (extend y (extend x (fun _ => n))))) ↔
      SufStepW T γ w n x y a k := by
  simp only [sufStepF, SufStepW, eval_anyBool, eval_anyTile, Fm.eval_and, Fm.eval_eq,
    eval_inSF, eval_cbitF, eval_stepF, NumExpr.eval, extend_zero, extend_at_one, extend_at_two,
    extend_at_three, extend_at_four]

theorem eval_keyF (v : Side) :
    (keyF T γ v).eval w (extend k (extend a (extend y (extend x (fun _ => n))))) ↔
      KeyW T γ w n x y a k v := by
  simp only [keyF, KeyW, eval_anyBool, eval_anyTile, Fm.eval_and, Fm.eval_eq, Fm.eval_ofBool,
    Bool.and_eq_true, beq_iff_eq, eval_inSF, eval_nbYE, eval_cbitF, eval_stepF, eval_ifEndF,
    NumExpr.eval, extend_zero, extend_at_one, extend_at_two, extend_at_three, extend_at_four]

theorem eval_zeroF (v : Side) :
    (zeroF T γ v).eval w (extend k (extend a (extend y (extend x (fun _ => n))))) ↔
      ZeroW T γ w n x y a k v := by
  simp only [zeroF, ZeroW, eval_anyBool, eval_anyTile, Fm.eval_and, Fm.eval_eq, Fm.eval_ofBool,
    Bool.and_eq_true, beq_iff_eq, eval_inSF, eval_nbYE, eval_cbitF, eval_stepF, eval_endF,
    NumExpr.eval, extend_zero, extend_at_one, extend_at_two, extend_at_three, extend_at_four,
    and_assoc]

theorem eval_msgBody :
    (msgBody T γ).eval w (extend k (extend a (extend y (extend x (fun _ => n))))) ↔
      PreStartW w n x y a k ∨ PreStepW T γ w n x y a k ∨ SufEndW w n x y a k ∨
        SufStepW T γ w n x y a k ∨ KeyW T γ w n x y a k .north ∨ KeyW T γ w n x y a k .south ∨
        ZeroW T γ w n x y a k .north ∨ ZeroW T γ w n x y a k .south := by
  simp only [msgBody, Fm.eval_anyOf, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left]
  rw [eval_preStartF, eval_preStepF, eval_sufEndF, eval_sufStepF, eval_keyF, eval_keyF,
    eval_zeroF, eval_zeroF]

end Eval

end Tiling.Wang4
