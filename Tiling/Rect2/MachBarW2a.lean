module

public import Tiling.Rect2.MachBarW01
public import Tiling.Rect2.MachBarLab
import Lean.Elab.Tactic.Omega

/-!
# A bar and a second rectangle: the rule of the walk and of its labels

The window `2` of a round holds the canonical boundary walk of the component `C` of the least
cell and the labels along it:

* `(0, i, x, y)`: the walk is at the point `(x, y)` at the time `i` (`bwalk`);
* `(1, i, d, 0)`: the label at the time `i` has `d` syllables (`blab`);
* `(2, i, k, c)`: its syllable number `k`, counted from the first one, has the code `c`
  (`codeAt`).

The walk starts at the least cell and takes the canonical next point (`CNextW`, read from the
window `1`). A step of the walk in a direction `dir` (`MoveW`) changes the label as described by
the codes (`DepStepW`, `LabStepW`, after `act_code`). This file contains the formulas of the
rule (`w2Body`) and the meaning of the canonical next point and of directions on words
(`cnextW_iff`, `dirW_iff`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Directions -/

/-- The point `(qx, qy)` is the neighbor of `(px, py)` in the direction `dir`. -/
def DirW (dir px py qx qy : Nat) : Prop :=
  if dir = 0 then qx = px + 1 ∧ qy = py
  else if dir = 1 then qx = px ∧ qy = py + 1
  else if dir = 2 then px = qx + 1 ∧ qy = py
  else qx = px ∧ py = qy + 1

theorem dirW_iff {dir : Nat} (hdir : dir < 4) (px py qx qy : Nat) :
    DirW dir px py qx qy ↔ DirP dir ((px : Int), (py : Int)) ((qx : Int), (qy : Int)) := by
  unfold DirP
  dsimp only
  simp only [Prod.mk.injEq]
  match dir, hdir with
  | 0, _ => show (qx = px + 1 ∧ qy = py) ↔ _; omega
  | 1, _ => show (qx = px ∧ qy = py + 1) ↔ _; omega
  | 2, _ => show (px = qx + 1 ∧ qy = py) ↔ _; omega
  | 3, _ => show (qx = px ∧ py = qy + 1) ↔ _; omega

section formulas

variable {p : Nat}

/-- The formula of `DirW`. -/
def dirF (dir : Nat) (px py qx qy : NumExpr p) : Fm p :=
  if dir = 0 then .and (Fm.eq qx (.add px (.const 1))) (Fm.eq qy py)
  else if dir = 1 then .and (Fm.eq qx px) (Fm.eq qy (.add py (.const 1)))
  else if dir = 2 then .and (Fm.eq px (.add qx (.const 1))) (Fm.eq qy py)
  else .and (Fm.eq qx px) (Fm.eq py (.add qy (.const 1)))

theorem eval_dirF (dir : Nat) (w : Word) (px py qx qy : NumExpr p) (env : Env p) :
    (dirF dir px py qx qy).eval w env ↔
      DirW dir (px.eval env) (py.eval env) (qx.eval env) (qy.eval env) := by
  unfold dirF DirW
  by_cases h0 : dir = 0
  · rw [ite_eq_left h0, ite_eq_left h0]; simp only [Fm.eval_and, Fm.eval_eq, NumExpr.eval]
  rw [ite_eq_right h0, ite_eq_right h0]
  by_cases h1 : dir = 1
  · rw [ite_eq_left h1, ite_eq_left h1]; simp only [Fm.eval_and, Fm.eval_eq, NumExpr.eval]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : dir = 2
  · rw [ite_eq_left h2, ite_eq_left h2]; simp only [Fm.eval_and, Fm.eval_eq, NumExpr.eval]
  rw [ite_eq_right h2, ite_eq_right h2]
  simp only [Fm.eval_and, Fm.eval_eq, NumExpr.eval]

end formulas

/-! ## The canonical next point on words -/

/-- The canonical next point after `(px, py)`, with the cells of the component read from the
window `1`. -/
def CNextW (w : Word) (L px py qx qy : Nat) : Prop :=
  (WBit w L 1 0 px py 0 ∧ ¬ WBit w L 1 0 px (py - 1) 0 ∧ qx = px + 1 ∧ qy = py) ∨
  ((¬ WBit w L 1 0 px py 0 ∨ WBit w L 1 0 px (py - 1) 0) ∧ WBit w L 1 0 (px - 1) py 0 ∧
    ¬ WBit w L 1 0 px py 0 ∧ qx = px ∧ qy = py + 1) ∨
  ((¬ WBit w L 1 0 px py 0 ∨ WBit w L 1 0 px (py - 1) 0) ∧
    (¬ WBit w L 1 0 (px - 1) py 0 ∨ WBit w L 1 0 px py 0) ∧
    WBit w L 1 0 (px - 1) (py - 1) 0 ∧ ¬ WBit w L 1 0 (px - 1) py 0 ∧ px = qx + 1 ∧ qy = py) ∨
  ((¬ WBit w L 1 0 px py 0 ∨ WBit w L 1 0 px (py - 1) 0) ∧
    (¬ WBit w L 1 0 (px - 1) py 0 ∨ WBit w L 1 0 px py 0) ∧
    (¬ WBit w L 1 0 (px - 1) (py - 1) 0 ∨ WBit w L 1 0 (px - 1) py 0) ∧ qx = px ∧ py = qy + 1)

section formulas

variable {p : Nat}

/-- The bit of the cell `(x, y)` in the window `1`. -/
def inCF (L x y : NumExpr p) : Fm p := winF 1 L (.const 0) x y (.const 0)

/-- The cell `(x, y)` is not in the window `1`. -/
def notInCF (L x y : NumExpr p) : Fm p := notWinF 1 L (.const 0) x y (.const 0)

/-- The formula of `CNextW`. -/
def cnextF (L px py qx qy : NumExpr p) : Fm p :=
  let pxm : NumExpr p := .sub px (.const 1)
  let pym : NumExpr p := .sub py (.const 1)
  .or (.and (inCF L px py) (.and (notInCF L px pym) (.and (Fm.eq qx (.add px (.const 1)))
      (Fm.eq qy py))))
    (.or (.and (.or (notInCF L px py) (inCF L px pym)) (.and (inCF L pxm py)
        (.and (notInCF L px py) (.and (Fm.eq qx px) (Fm.eq qy (.add py (.const 1)))))))
      (.or (.and (.or (notInCF L px py) (inCF L px pym)) (.and (.or (notInCF L pxm py)
          (inCF L px py)) (.and (inCF L pxm pym) (.and (notInCF L pxm py)
            (.and (Fm.eq px (.add qx (.const 1))) (Fm.eq qy py))))))
        (.and (.or (notInCF L px py) (inCF L px pym)) (.and (.or (notInCF L pxm py)
          (inCF L px py)) (.and (.or (notInCF L pxm pym) (inCF L pxm py))
            (.and (Fm.eq qx px) (Fm.eq py (.add qy (.const 1)))))))))

theorem eval_cnextF (w : Word) (L px py qx qy : NumExpr p) (env : Env p) :
    (cnextF L px py qx qy).eval w env ↔
      CNextW w (L.eval env) (px.eval env) (py.eval env) (qx.eval env) (qy.eval env) := by
  simp only [cnextF, CNextW, inCF, notInCF, Fm.eval_or, Fm.eval_and, Fm.eval_eq, eval_winF,
    eval_notWinF, NumExpr.eval]

end formulas

/-- **The canonical next point on words.** If the window `1` shows the set `C`, whose cells
have positive coordinates, then `CNextW` describes the canonical next point. -/
theorem cnextW_iff {w : Word} {L : Nat} {C : Cell → Prop}
    (hC : ∀ x y : Nat, x ≤ L → y ≤ L → (WBit w L 1 0 x y 0 ↔ C ((x : Int), (y : Int))))
    (hpos : PosCells C) {px py qx qy : Nat} (hpx : px ≤ L) (hpy : py ≤ L) :
    CNextW w L px py qx qy ↔ cnext C ((px : Int), (py : Int)) = ((qx : Int), (qy : Int)) := by
  classical
  have rd : ∀ x y : Nat, x ≤ L → y ≤ L →
      (WBit w L 1 0 (x - 1) y 0 ↔ C ((x : Int) - 1, (y : Int))) ∧
      (WBit w L 1 0 x (y - 1) 0 ↔ C ((x : Int), (y : Int) - 1)) ∧
      (WBit w L 1 0 (x - 1) (y - 1) 0 ↔ C ((x : Int) - 1, (y : Int) - 1)) := by
    intro x y hx hy
    have neg : ∀ c : Cell, (c.1 ≤ 0 ∨ c.2 ≤ 0) → ¬ C c := fun c hc h => by
      have := hpos c h; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hC _ _ (by omega) hy]
      by_cases h : 1 ≤ x
      · rw [show ((x - 1 : Nat) : Int) = (x : Int) - 1 by omega]
      · exact ⟨fun h' => absurd h' (neg _ (by dsimp only; omega)),
          fun h' => absurd h' (neg _ (by dsimp only; omega))⟩
    · rw [hC _ _ hx (by omega)]
      by_cases h : 1 ≤ y
      · rw [show ((y - 1 : Nat) : Int) = (y : Int) - 1 by omega]
      · exact ⟨fun h' => absurd h' (neg _ (by dsimp only; omega)),
          fun h' => absurd h' (neg _ (by dsimp only; omega))⟩
    · rw [hC _ _ (by omega) (by omega)]
      by_cases h : 1 ≤ x ∧ 1 ≤ y
      · rw [show ((x - 1 : Nat) : Int) = (x : Int) - 1 by omega,
          show ((y - 1 : Nat) : Int) = (y : Int) - 1 by omega]
      · exact ⟨fun h' => absurd h' (neg _ (by dsimp only; omega)),
          fun h' => absurd h' (neg _ (by dsimp only; omega))⟩
  obtain ⟨rW, rS, rSW⟩ := rd px py hpx hpy
  have rE := hC px py hpx hpy
  unfold CNextW
  rw [rE, rW, rS, rSW]
  unfold cnext
  dsimp only
  have pe : ∀ a b c d : Int, ((a, b) : Cell) = (c, d) ↔ a = c ∧ b = d := fun a b c d =>
    ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  by_cases h1 : C ((px : Int), (py : Int)) ∧ ¬ C ((px : Int), (py : Int) - 1)
  · rw [ite_eq_left h1, pe]
    constructor
    · rintro (⟨_, _, e1, e2⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · exact ⟨by omega, by omega⟩
      · exact absurd h1.1 h
      · rcases h with h | h
        · exact absurd h1.1 h
        · exact absurd h h1.2
      · rcases h with h | h
        · exact absurd h1.1 h
        · exact absurd h h1.2
    · rintro ⟨e1, e2⟩
      exact Or.inl ⟨h1.1, h1.2, by omega, by omega⟩
  rw [ite_eq_right h1]
  have h1' : ¬ C ((px : Int), (py : Int)) ∨ C ((px : Int), (py : Int) - 1) := by
    by_cases a : C ((px : Int), (py : Int))
    · exact Or.inr (Classical.byContradiction fun b => h1 ⟨a, b⟩)
    · exact Or.inl a
  by_cases h2 : C ((px : Int) - 1, (py : Int)) ∧ ¬ C ((px : Int), (py : Int))
  · rw [ite_eq_left h2, pe]
    constructor
    · rintro (⟨h, h', _⟩ | ⟨_, _, _, e1, e2⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩)
      · exact absurd ⟨h, h'⟩ h1
      · exact ⟨by omega, by omega⟩
      · rcases h with h | h
        · exact absurd h2.1 h
        · exact absurd h h2.2
      · rcases h with h | h
        · exact absurd h2.1 h
        · exact absurd h h2.2
    · rintro ⟨e1, e2⟩
      exact Or.inr (Or.inl ⟨h1', h2.1, h2.2, by omega, by omega⟩)
  rw [ite_eq_right h2]
  have h2' : ¬ C ((px : Int) - 1, (py : Int)) ∨ C ((px : Int), (py : Int)) := by
    by_cases a : C ((px : Int) - 1, (py : Int))
    · exact Or.inr (Classical.byContradiction fun b => h2 ⟨a, b⟩)
    · exact Or.inl a
  by_cases h3 : C ((px : Int) - 1, (py : Int) - 1) ∧ ¬ C ((px : Int) - 1, (py : Int))
  · rw [ite_eq_left h3, pe]
    constructor
    · rintro (⟨h, h', _⟩ | ⟨_, h, h', _⟩ | ⟨_, _, _, _, e1, e2⟩ | ⟨_, _, h, _⟩)
      · exact absurd ⟨h, h'⟩ h1
      · exact absurd ⟨h, h'⟩ h2
      · exact ⟨by omega, by omega⟩
      · rcases h with h | h
        · exact absurd h3.1 h
        · exact absurd h h3.2
    · rintro ⟨e1, e2⟩
      exact Or.inr (Or.inr (Or.inl ⟨h1', h2', h3.1, h3.2, by omega, by omega⟩))
  rw [ite_eq_right h3, pe]
  have h3' : ¬ C ((px : Int) - 1, (py : Int) - 1) ∨ C ((px : Int) - 1, (py : Int)) := by
    by_cases a : C ((px : Int) - 1, (py : Int) - 1)
    · exact Or.inr (Classical.byContradiction fun b => h3 ⟨a, b⟩)
    · exact Or.inl a
  constructor
  · rintro (⟨h, h', _⟩ | ⟨_, h, h', _⟩ | ⟨_, _, h, h', _⟩ | ⟨_, _, _, e1, e2⟩)
    · exact absurd ⟨h, h'⟩ h1
    · exact absurd ⟨h, h'⟩ h2
    · exact absurd ⟨h, h'⟩ h3
    · exact ⟨by omega, by omega⟩
  · rintro ⟨e1, e2⟩
    exact Or.inr (Or.inr (Or.inr ⟨h1', h2', h3', by omega, by omega⟩))

/-! ## The steps of the labels -/

section formulas

variable {p : Nat}

/-- The formula of `SameK`. -/
def sameKF (m dir : Nat) (c : NumExpr p) : Fm p :=
  if dir % 2 = 0 then Fm.lt c (.const m) else Fm.lt (.const m) c

/-- The formula of `¬ SameK`. -/
def notSameKF (m dir : Nat) (c : NumExpr p) : Fm p :=
  if dir % 2 = 0 then .le (.const m) c else .le c (.const m)

/-- The formula of `PopC`. -/
def popF (m s dir : Nat) (c : NumExpr p) : Fm p :=
  if dir < 2 then Fm.eq (.add c (.const 1)) (.const (topC m s dir))
  else Fm.eq c (.const (botC m dir))

/-- The formula of `¬ PopC`. -/
def notPopF (m s dir : Nat) (c : NumExpr p) : Fm p :=
  if dir < 2 then Fm.ne (.add c (.const 1)) (.const (topC m s dir))
  else Fm.ne c (.const (botC m dir))

/-- The numeric expression of `newC`. -/
def newCE (dir : Nat) (c : NumExpr p) : NumExpr p :=
  if dir < 2 then .add c (.const 1) else .sub c (.const 1)

theorem eval_sameKF (m dir : Nat) (w : Word) (c : NumExpr p) (env : Env p) :
    (sameKF m dir c).eval w env ↔ SameK m dir (c.eval env) := by
  unfold sameKF SameK; split <;> simp [NumExpr.eval]

theorem eval_notSameKF (m dir : Nat) (w : Word) (c : NumExpr p) (env : Env p) :
    (notSameKF m dir c).eval w env ↔ ¬ SameK m dir (c.eval env) := by
  unfold notSameKF SameK; split <;> simp [NumExpr.eval]

theorem eval_popF (m s dir : Nat) (w : Word) (c : NumExpr p) (env : Env p) :
    (popF m s dir c).eval w env ↔ PopC m s dir (c.eval env) := by
  unfold popF PopC; split <;> simp [NumExpr.eval]

theorem eval_notPopF (m s dir : Nat) (w : Word) (c : NumExpr p) (env : Env p) :
    (notPopF m s dir c).eval w env ↔ ¬ PopC m s dir (c.eval env) := by
  unfold notPopF PopC; split <;> simp [NumExpr.eval]

theorem eval_newCE (dir : Nat) (c : NumExpr p) (env : Env p) :
    (newCE dir c).eval env = newC dir (c.eval env) := by
  unfold newCE newC; split <;> rfl

end formulas

/-- The walk makes a step in the direction `dir` at the time `t`. -/
def MoveW (w : Word) (L dir t : Nat) : Prop :=
  t + 1 ≤ L ∧ ∃ px, px < L + 1 ∧ ∃ py, py < L + 1 ∧ ∃ qx, qx < L + 1 ∧ ∃ qy, qy < L + 1 ∧
    WBit w L 2 0 t px py ∧ WBit w L 2 0 (t + 1) qx qy ∧ DirW dir px py qx qy

/-- The label at the time `t + 1` has `d'` syllables, after the step `dir`. -/
def DepStepW (m s : Nat) (w : Word) (L dir t d' : Nat) : Prop :=
  MoveW w L dir t ∧ ((WBit w L 2 1 t 0 0 ∧ d' = 1) ∨
    (∃ e, e < L + 1 ∧ 1 ≤ e ∧ WBit w L 2 1 t e 0 ∧ ∃ c', c' < L + 1 ∧ WBit w L 2 2 t (e - 1) c' ∧
      ((SameK m dir c' ∧ ¬ PopC m s dir c' ∧ d' = e) ∨
        (SameK m dir c' ∧ PopC m s dir c' ∧ d' + 1 = e) ∨ (¬ SameK m dir c' ∧ d' = e + 1))))

/-- The syllable number `k` of the label at the time `t + 1` has the code `c''`, after the step
`dir`. -/
def LabStepW (m s : Nat) (w : Word) (L dir t k c'' : Nat) : Prop :=
  MoveW w L dir t ∧ ((WBit w L 2 1 t 0 0 ∧ k = 0 ∧ c'' = pushC m s dir) ∨
    (∃ e, e < L + 1 ∧ 1 ≤ e ∧ WBit w L 2 1 t e 0 ∧ ∃ c', c' < L + 1 ∧ WBit w L 2 2 t (e - 1) c' ∧
      ((SameK m dir c' ∧ ¬ PopC m s dir c' ∧ k + 1 = e ∧ c'' = newC dir c') ∨
        (¬ SameK m dir c' ∧ k = e ∧ c'' = pushC m s dir) ∨
        (¬ SameK m dir c' ∧ k + 1 = e ∧ c'' = c') ∨ (k + 1 < e ∧ WBit w L 2 2 t k c''))))

section formulas

variable {p : Nat}

/-- The formula of `MoveW`. -/
def moveF (dir : Nat) (L t : NumExpr p) : Fm p :=
  .and (.le (.add t (.const 1)) L)
    (Fm.ex4 (.add L (.const 1))
      (.and (winF 2 L.lift.lift.lift.lift (.const 0) t.lift.lift.lift.lift (.var 3) (.var 2))
        (.and (winF 2 L.lift.lift.lift.lift (.const 0) (.add t.lift.lift.lift.lift (.const 1))
          (.var 1) (.var 0)) (dirF dir (.var 3) (.var 2) (.var 1) (.var 0)))))

theorem eval_moveF (dir : Nat) (w : Word) (L t : NumExpr p) (env : Env p) :
    (moveF dir L t).eval w env ↔ MoveW w (L.eval env) dir (t.eval env) := by
  simp only [moveF, MoveW, Fm.eval_and, Fm.eval_le, Fm.eval_ex4, eval_winF, eval_dirF,
    NumExpr.eval, NumExpr.eval_lift, extend_zero, extend_at_one, extend_at_two, extend_at_three]

/-- The formula of `DepStepW`. -/
def depStepF (m s dir : Nat) (L t d' : NumExpr p) : Fm p :=
  .and (moveF dir L t) (.or (.and (winF 2 L (.const 1) t (.const 0) (.const 0))
      (Fm.eq d' (.const 1)))
    (.ex (.add L (.const 1)) (.and (.le (.const 1) (.var 0))
      (.and (winF 2 L.lift (.const 1) t.lift (.var 0) (.const 0))
        (.ex (.add L.lift (.const 1)) (.and (winF 2 L.lift.lift (.const 2) t.lift.lift
            (.sub (.var 1) (.const 1)) (.var 0))
          (.or (.and (sameKF m dir (.var 0)) (.and (notPopF m s dir (.var 0))
              (Fm.eq d'.lift.lift (.var 1))))
            (.or (.and (sameKF m dir (.var 0)) (.and (popF m s dir (.var 0))
                (Fm.eq (.add d'.lift.lift (.const 1)) (.var 1))))
              (.and (notSameKF m dir (.var 0))
                (Fm.eq d'.lift.lift (.add (.var 1) (.const 1))))))))))))

theorem eval_depStepF (m s dir : Nat) (w : Word) (L t d' : NumExpr p) (env : Env p) :
    (depStepF m s dir L t d').eval w env ↔
      DepStepW m s w (L.eval env) dir (t.eval env) (d'.eval env) := by
  simp only [depStepF, DepStepW, Fm.eval_and, Fm.eval_or, Fm.eval_eq, Fm.eval_le, Fm.eval_ex,
    eval_moveF, eval_winF, eval_sameKF, eval_notSameKF, eval_popF, eval_notPopF, NumExpr.eval,
    NumExpr.eval_lift, extend_zero, extend_at_one]

/-- The formula of `LabStepW`. -/
def labStepF (m s dir : Nat) (L t k c'' : NumExpr p) : Fm p :=
  .and (moveF dir L t) (.or (.and (winF 2 L (.const 1) t (.const 0) (.const 0))
      (.and (Fm.eq k (.const 0)) (Fm.eq c'' (.const (pushC m s dir)))))
    (.ex (.add L (.const 1)) (.and (.le (.const 1) (.var 0))
      (.and (winF 2 L.lift (.const 1) t.lift (.var 0) (.const 0))
        (.ex (.add L.lift (.const 1)) (.and (winF 2 L.lift.lift (.const 2) t.lift.lift
            (.sub (.var 1) (.const 1)) (.var 0))
          (.or (.and (sameKF m dir (.var 0)) (.and (notPopF m s dir (.var 0))
              (.and (Fm.eq (.add k.lift.lift (.const 1)) (.var 1))
                (Fm.eq c''.lift.lift (newCE dir (.var 0))))))
            (.or (.and (notSameKF m dir (.var 0)) (.and (Fm.eq k.lift.lift (.var 1))
                (Fm.eq c''.lift.lift (.const (pushC m s dir)))))
              (.or (.and (notSameKF m dir (.var 0)) (.and (Fm.eq (.add k.lift.lift (.const 1))
                  (.var 1)) (Fm.eq c''.lift.lift (.var 0))))
                (.and (Fm.lt (.add k.lift.lift (.const 1)) (.var 1))
                  (winF 2 L.lift.lift (.const 2) t.lift.lift k.lift.lift c''.lift.lift)))))))))))

theorem eval_labStepF (m s dir : Nat) (w : Word) (L t k c'' : NumExpr p) (env : Env p) :
    (labStepF m s dir L t k c'').eval w env ↔
      LabStepW m s w (L.eval env) dir (t.eval env) (k.eval env) (c''.eval env) := by
  simp only [labStepF, LabStepW, Fm.eval_and, Fm.eval_or, Fm.eval_eq, Fm.eval_le, Fm.eval_lt,
    Fm.eval_ex, eval_moveF, eval_winF, eval_sameKF, eval_notSameKF, eval_notPopF, eval_newCE,
    NumExpr.eval, NumExpr.eval_lift, extend_zero, extend_at_one]

end formulas

/-! ## The rule of the window `2` -/

/-- The rule of the window `2` at the quadruple `(a, b, c, d)`. -/
def W2RuleW (m s : Nat) (w : Word) (L a b c d : Nat) : Prop :=
  (a = 0 ∧ ((b = 0 ∧ InSW w L c d ∧ ¬ WBit w L 0 0 c d 0) ∨
    (1 ≤ b ∧ ∃ px, px < L + 1 ∧ ∃ py, py < L + 1 ∧ WBit w L 2 0 (b - 1) px py ∧
      CNextW w L px py c d))) ∨
  (a = 1 ∧ d = 0 ∧ ((b = 0 ∧ c = 0 ∧ ∃ x, x < L + 1 ∧ ∃ y, y < L + 1 ∧ WBit w L 2 0 0 x y) ∨
    (1 ≤ b ∧ ∃ dir, dir < 4 ∧ DepStepW m s w L dir (b - 1) c))) ∨
  (a = 2 ∧ 1 ≤ b ∧ ∃ dir, dir < 4 ∧ LabStepW m s w L dir (b - 1) c d)

/-- **The rule of the window `2`.** -/
def w2Body (m s : Nat) : Fm 5 :=
  .or (.and (Fm.eq (.var 3) (.const 0))
      (.or (.and (Fm.eq (.var 2) (.const 0)) (.and (inSF (.var 4) (.var 1) (.var 0))
          (notWinF 0 (.var 4) (.const 0) (.var 1) (.var 0) (.const 0))))
        (.and (.le (.const 1) (.var 2)) (Fm.ex2 (.add (.var 4) (.const 1))
          (.and (winF 2 (.var 6) (.const 0) (.sub (.var 4) (.const 1)) (.var 1) (.var 0))
            (cnextF (.var 6) (.var 1) (.var 0) (.var 3) (.var 2)))))))
    (.or (.and (Fm.eq (.var 3) (.const 1)) (.and (Fm.eq (.var 0) (.const 0))
        (.or (.and (Fm.eq (.var 2) (.const 0)) (.and (Fm.eq (.var 1) (.const 0))
            (Fm.ex2 (.add (.var 4) (.const 1)) (winF 2 (.var 6) (.const 0) (.const 0) (.var 1)
              (.var 0)))))
          (.and (.le (.const 1) (.var 2)) (Fm.anyOf ((List.range 4).map fun dir =>
            depStepF m s dir (.var 4) (.sub (.var 2) (.const 1)) (.var 1)))))))
      (.and (Fm.eq (.var 3) (.const 2)) (.and (.le (.const 1) (.var 2))
        (Fm.anyOf ((List.range 4).map fun dir =>
          labStepF m s dir (.var 4) (.sub (.var 2) (.const 1)) (.var 1) (.var 0))))))

theorem eval_w2Body (m s : Nat) (w : Word) (L a b c d : Nat) :
    (w2Body m s).eval w (env4 a b c d L) ↔ W2RuleW m s w L a b c d := by
  simp only [w2Body, W2RuleW, Fm.eval_or, Fm.eval_and, Fm.eval_eq, Fm.eval_le, Fm.eval_ex2,
    eval_inSF, eval_winF, eval_notWinF, eval_cnextF, eval_anyOf_range, eval_depStepF,
    eval_labStepF, NumExpr.eval, extend_zero, extend_at_one, extend_at_two, extend_at_three,
    extend_at_four, extend_at_five, extend_at_six]

end Tiling.Rect2
