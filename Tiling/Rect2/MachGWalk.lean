module

public import Tiling.Rect2.MachBarW2b
import Lean.Elab.Tactic.Omega

/-!
# A boundary walk with labels from a given start point

The window `kW` of a round holds the canonical boundary walk of the set `C` shown in the
window `1`, from a start point `o` that a formula `st` recognizes, and the labels along the walk
in a group `FP p q`:

* `(0, i, x, y)`: the walk is at the point `(x, y)` at the time `i` (`bwalk C o i`);
* `(1, i, d, 0)`: the label at the time `i` has `d` syllables (`blab p q C o i`);
* `(2, i, k, c)`: its syllable number `k`, counted from the first one, has the code `c`.

The rule is the rule of the walk from the least cell with the window and the start as
parameters (`wkBody`); the window is exact (`wk_exact`) whenever `st` holds exactly at `o`, a
boundary point of `C`, and the cells of `C` have coordinates between `1` and `L - 1`.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Steps of a walk stored in the window `kW` -/

/-- The walk in the window `kW` makes a step in the direction `dir` at the time `t`. -/
def MoveG (kW : Nat) (w : Word) (L dir t : Nat) : Prop :=
  t + 1 ≤ L ∧ ∃ px, px < L + 1 ∧ ∃ py, py < L + 1 ∧ ∃ qx, qx < L + 1 ∧ ∃ qy, qy < L + 1 ∧
    WBit w L kW 0 t px py ∧ WBit w L kW 0 (t + 1) qx qy ∧ DirW dir px py qx qy

/-- The label at the time `t + 1` has `d'` syllables, after the step `dir`. -/
def DepStepG (kW p q : Nat) (w : Word) (L dir t d' : Nat) : Prop :=
  MoveG kW w L dir t ∧ ((WBit w L kW 1 t 0 0 ∧ d' = 1) ∨
    (∃ e, e < L + 1 ∧ 1 ≤ e ∧ WBit w L kW 1 t e 0 ∧ ∃ c', c' < L + 1 ∧
      WBit w L kW 2 t (e - 1) c' ∧
      ((SameK p dir c' ∧ ¬ PopC p q dir c' ∧ d' = e) ∨
        (SameK p dir c' ∧ PopC p q dir c' ∧ d' + 1 = e) ∨ (¬ SameK p dir c' ∧ d' = e + 1))))

/-- The syllable number `k` of the label at the time `t + 1` has the code `c''`, after the step
`dir`. -/
def LabStepG (kW p q : Nat) (w : Word) (L dir t k c'' : Nat) : Prop :=
  MoveG kW w L dir t ∧ ((WBit w L kW 1 t 0 0 ∧ k = 0 ∧ c'' = pushC p q dir) ∨
    (∃ e, e < L + 1 ∧ 1 ≤ e ∧ WBit w L kW 1 t e 0 ∧ ∃ c', c' < L + 1 ∧
      WBit w L kW 2 t (e - 1) c' ∧
      ((SameK p dir c' ∧ ¬ PopC p q dir c' ∧ k + 1 = e ∧ c'' = newC dir c') ∨
        (¬ SameK p dir c' ∧ k = e ∧ c'' = pushC p q dir) ∨
        (¬ SameK p dir c' ∧ k + 1 = e ∧ c'' = c') ∨ (k + 1 < e ∧ WBit w L kW 2 t k c''))))

section formulas

variable {n : Nat}

/-- The formula of `MoveG`. -/
def moveGF (kW dir : Nat) (L t : NumExpr n) : Fm n :=
  .and (.le (.add t (.const 1)) L)
    (Fm.ex4 (.add L (.const 1))
      (.and (winF kW L.lift.lift.lift.lift (.const 0) t.lift.lift.lift.lift (.var 3) (.var 2))
        (.and (winF kW L.lift.lift.lift.lift (.const 0) (.add t.lift.lift.lift.lift (.const 1))
          (.var 1) (.var 0)) (dirF dir (.var 3) (.var 2) (.var 1) (.var 0)))))

theorem eval_moveGF (kW dir : Nat) (w : Word) (L t : NumExpr n) (env : Env n) :
    (moveGF kW dir L t).eval w env ↔ MoveG kW w (L.eval env) dir (t.eval env) := by
  simp only [moveGF, MoveG, Fm.eval_and, Fm.eval_le, Fm.eval_ex4, eval_winF, eval_dirF,
    NumExpr.eval, NumExpr.eval_lift, extend_zero, extend_at_one, extend_at_two, extend_at_three]

/-- The formula of `DepStepG`. -/
def depStepGF (kW p q dir : Nat) (L t d' : NumExpr n) : Fm n :=
  .and (moveGF kW dir L t) (.or (.and (winF kW L (.const 1) t (.const 0) (.const 0))
      (Fm.eq d' (.const 1)))
    (.ex (.add L (.const 1)) (.and (.le (.const 1) (.var 0))
      (.and (winF kW L.lift (.const 1) t.lift (.var 0) (.const 0))
        (.ex (.add L.lift (.const 1)) (.and (winF kW L.lift.lift (.const 2) t.lift.lift
            (.sub (.var 1) (.const 1)) (.var 0))
          (.or (.and (sameKF p dir (.var 0)) (.and (notPopF p q dir (.var 0))
              (Fm.eq d'.lift.lift (.var 1))))
            (.or (.and (sameKF p dir (.var 0)) (.and (popF p q dir (.var 0))
                (Fm.eq (.add d'.lift.lift (.const 1)) (.var 1))))
              (.and (notSameKF p dir (.var 0))
                (Fm.eq d'.lift.lift (.add (.var 1) (.const 1))))))))))))

theorem eval_depStepGF (kW p q dir : Nat) (w : Word) (L t d' : NumExpr n) (env : Env n) :
    (depStepGF kW p q dir L t d').eval w env ↔
      DepStepG kW p q w (L.eval env) dir (t.eval env) (d'.eval env) := by
  simp only [depStepGF, DepStepG, Fm.eval_and, Fm.eval_or, Fm.eval_eq, Fm.eval_le, Fm.eval_ex,
    eval_moveGF, eval_winF, eval_sameKF, eval_notSameKF, eval_popF, eval_notPopF, NumExpr.eval,
    NumExpr.eval_lift, extend_zero, extend_at_one]

/-- The formula of `LabStepG`. -/
def labStepGF (kW p q dir : Nat) (L t k c'' : NumExpr n) : Fm n :=
  .and (moveGF kW dir L t) (.or (.and (winF kW L (.const 1) t (.const 0) (.const 0))
      (.and (Fm.eq k (.const 0)) (Fm.eq c'' (.const (pushC p q dir)))))
    (.ex (.add L (.const 1)) (.and (.le (.const 1) (.var 0))
      (.and (winF kW L.lift (.const 1) t.lift (.var 0) (.const 0))
        (.ex (.add L.lift (.const 1)) (.and (winF kW L.lift.lift (.const 2) t.lift.lift
            (.sub (.var 1) (.const 1)) (.var 0))
          (.or (.and (sameKF p dir (.var 0)) (.and (notPopF p q dir (.var 0))
              (.and (Fm.eq (.add k.lift.lift (.const 1)) (.var 1))
                (Fm.eq c''.lift.lift (newCE dir (.var 0))))))
            (.or (.and (notSameKF p dir (.var 0)) (.and (Fm.eq k.lift.lift (.var 1))
                (Fm.eq c''.lift.lift (.const (pushC p q dir)))))
              (.or (.and (notSameKF p dir (.var 0)) (.and (Fm.eq (.add k.lift.lift (.const 1))
                  (.var 1)) (Fm.eq c''.lift.lift (.var 0))))
                (.and (Fm.lt (.add k.lift.lift (.const 1)) (.var 1))
                  (winF kW L.lift.lift (.const 2) t.lift.lift k.lift.lift
                    c''.lift.lift)))))))))))

theorem eval_labStepGF (kW p q dir : Nat) (w : Word) (L t k c'' : NumExpr n) (env : Env n) :
    (labStepGF kW p q dir L t k c'').eval w env ↔
      LabStepG kW p q w (L.eval env) dir (t.eval env) (k.eval env) (c''.eval env) := by
  simp only [labStepGF, LabStepG, Fm.eval_and, Fm.eval_or, Fm.eval_eq, Fm.eval_le, Fm.eval_lt,
    Fm.eval_ex, eval_moveGF, eval_winF, eval_sameKF, eval_notSameKF, eval_notPopF, eval_newCE,
    NumExpr.eval, NumExpr.eval_lift, extend_zero, extend_at_one]

end formulas

/-! ## The rule -/

/-- The rule of the window `kW` at the quadruple `(a, b, c, d)`, with the start formula `st`
evaluated at the same quadruple (its point is `(c, d)`). -/
def WkRuleW (kW p q : Nat) (st : Fm 5) (w : Word) (L a b c d : Nat) : Prop :=
  (a = 0 ∧ ((b = 0 ∧ st.eval w (env4 a b c d L)) ∨
    (1 ≤ b ∧ ∃ px, px < L + 1 ∧ ∃ py, py < L + 1 ∧ WBit w L kW 0 (b - 1) px py ∧
      CNextW w L px py c d))) ∨
  (a = 1 ∧ d = 0 ∧ ((b = 0 ∧ c = 0 ∧ ∃ x, x < L + 1 ∧ ∃ y, y < L + 1 ∧ WBit w L kW 0 0 x y) ∨
    (1 ≤ b ∧ ∃ dir, dir < 4 ∧ DepStepG kW p q w L dir (b - 1) c))) ∨
  (a = 2 ∧ 1 ≤ b ∧ ∃ dir, dir < 4 ∧ LabStepG kW p q w L dir (b - 1) c d)

/-- **The rule of a walk with labels in `FP p q` in the window `kW`**, from the point that `st`
recognizes. -/
def wkBody (kW p q : Nat) (st : Fm 5) : Fm 5 :=
  .or (.and (Fm.eq (.var 3) (.const 0))
      (.or (.and (Fm.eq (.var 2) (.const 0)) st)
        (.and (.le (.const 1) (.var 2)) (Fm.ex2 (.add (.var 4) (.const 1))
          (.and (winF kW (.var 6) (.const 0) (.sub (.var 4) (.const 1)) (.var 1) (.var 0))
            (cnextF (.var 6) (.var 1) (.var 0) (.var 3) (.var 2)))))))
    (.or (.and (Fm.eq (.var 3) (.const 1)) (.and (Fm.eq (.var 0) (.const 0))
        (.or (.and (Fm.eq (.var 2) (.const 0)) (.and (Fm.eq (.var 1) (.const 0))
            (Fm.ex2 (.add (.var 4) (.const 1)) (winF kW (.var 6) (.const 0) (.const 0) (.var 1)
              (.var 0)))))
          (.and (.le (.const 1) (.var 2)) (Fm.anyOf ((List.range 4).map fun dir =>
            depStepGF kW p q dir (.var 4) (.sub (.var 2) (.const 1)) (.var 1)))))))
      (.and (Fm.eq (.var 3) (.const 2)) (.and (.le (.const 1) (.var 2))
        (Fm.anyOf ((List.range 4).map fun dir =>
          labStepGF kW p q dir (.var 4) (.sub (.var 2) (.const 1)) (.var 1) (.var 0))))))

theorem eval_wkBody (kW p q : Nat) (st : Fm 5) (w : Word) (L a b c d : Nat) :
    (wkBody kW p q st).eval w (env4 a b c d L) ↔ WkRuleW kW p q st w L a b c d := by
  simp only [wkBody, WkRuleW, Fm.eval_or, Fm.eval_and, Fm.eval_eq, Fm.eval_le, Fm.eval_ex2,
    eval_winF, eval_cnextF, eval_anyOf_range, eval_depStepGF, eval_labStepGF, NumExpr.eval,
    extend_zero, extend_at_one, extend_at_two, extend_at_three, extend_at_four, extend_at_five,
    extend_at_six]

/-- The meaning of the window of a walk from `o` with labels in `FP p q`. -/
def TWk (p q : Nat) (C : Cell → Prop) (o : Cell) (a b c d : Nat) : Prop :=
  (a = 0 ∧ bwalk C o b = ((c : Int), (d : Int))) ∨
  (a = 1 ∧ d = 0 ∧ (blab p q C o b).len = c) ∨
  (a = 2 ∧ codeAt (blab p q C o b) c = some d)

/-- The points of a walk along the boundary of a set whose cells have coordinates between `1`
and `L - 1` have natural coordinates between `1` and `L`. -/
theorem bwalk_coords_of {C : Cell → Prop} {L : Nat}
    (hbd : ∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) {o : Cell}
    (ho : Topo.BoundaryPoint C o) (i : Nat) :
    ∃ x y : Nat, bwalk C o i = ((x : Int), (y : Int)) ∧ 1 ≤ x ∧ x ≤ L ∧ 1 ≤ y ∧ y ≤ L := by
  have hb := (bwalk_bEdge ho i).1
  have hp := (isBoundaryPoint_iff.mpr hb).1
  generalize bwalk C o i = q at hp ⊢
  have hq : 1 ≤ q.1 ∧ q.1 ≤ L ∧ 1 ≤ q.2 ∧ q.2 ≤ L := by
    rcases hp with h | h | h | h <;> have := hbd _ h <;> dsimp only at this <;> omega
  exact ⟨q.1.toNat, q.2.toNat, Prod.ext (by dsimp only; omega) (by dsimp only; omega),
    by omega, by omega, by omega, by omega⟩

/-- Every step of a boundary walk has a direction, and the label changes by its generator. -/
theorem blab_step_of (p q : Nat) {C : Cell → Prop} {o : Cell} (ho : Topo.BoundaryPoint C o)
    (i : Nat) :
    ∃ dir, DirP dir (bwalk C o i) (bwalk C o (i + 1)) ∧
      blab p q C o (i + 1) = (blab p q C o i).act (dKind dir) (dSign dir) := by
  obtain ⟨dir, hdir⟩ := exists_dirP (bwalk_bEdge ho i).2
  exact ⟨dir, hdir, bmove_dir hdir _⟩

end Tiling.Rect2
