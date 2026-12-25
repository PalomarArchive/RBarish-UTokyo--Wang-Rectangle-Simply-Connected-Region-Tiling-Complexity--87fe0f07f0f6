module

public import Tiling.Rect2.MachGFront
import Lean.Elab.Tactic.Omega

/-!
# The frame of a round and the virtual data

The direction `d` of the step of the first walk at the chosen time decides the *frame* of the
round, in which the chosen edge is horizontal with the component below it:

* `d = 2` (a step to the west, the component below): the identity;
* `d = 0` (a step to the east, the component above): the reflection of the vertical coordinate;
* `d = 1` (a step to the north, the component to the west): the exchange of the coordinates;
* `d = 3` (a step to the south, the component to the east): the exchange of the coordinates
  followed by the reflection of the vertical coordinate.

In natural coordinates bounded by `L`, the reflection maps the point ordinate `y` to `L + 1 - y`
and the cell ordinate `y` to `L - y` (`PtMap`, `CellMap`). The labels are transported by the
automorphisms of the groups: the reflection inverts the vertical generator, the exchange of the
coordinates exchanges the generators; on codes these are the maps `CodeMap`.

The window `kF` (`fBody`) holds the virtual data of the frame:

* `(0, x', y', 0)`: the virtual cell `(x', y')` is the image of a cell of the component;
* `(1, t, x', y')`: the first walk is at the virtual point `(x', y')` at the time `t`;
* `(2, t, x', y')`: the second walk is at the virtual point `(x', y')` at the time `t`;
* `(3, t, k, c')`: the virtual code of the syllable `k` of the first label at the time `t`;
* `(4, t, k, c')`: the same for the second labels.

`wF_exact` describes the window.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## The maps of a frame -/

/-- The virtual point `(x', y')` of the point `(x, y)` in the frame `d`. -/
def PtMap (d L x y x' y' : Nat) : Prop :=
  (d = 2 ∧ x' = x ∧ y' = y) ∨ (d = 0 ∧ x' = x ∧ y' + y = L + 1) ∨
  (d = 1 ∧ x' = y ∧ y' = x) ∨ (d = 3 ∧ x' = y ∧ y' + x = L + 1)

/-- The virtual cell `(x', y')` of the cell `(x, y)` in the frame `d`. -/
def CellMap (d L x y x' y' : Nat) : Prop :=
  (d = 2 ∧ x' = x ∧ y' = y) ∨ (d = 0 ∧ x' = x ∧ y' + y = L) ∨
  (d = 1 ∧ x' = y ∧ y' = x) ∨ (d = 3 ∧ x' = y ∧ y' + x = L)

/-- The virtual code `c'` of the code `c` of a syllable of `FP p q` in the frame `d`. -/
def CodeMap (p q d c c' : Nat) : Prop :=
  (d = 2 ∧ c' = c) ∨
  (d = 0 ∧ ((c < p ∧ c' = c) ∨ (p < c ∧ c' + c = 2 * p + q))) ∨
  (d = 1 ∧ ((c < p ∧ c' = q + c) ∨ (p < c ∧ c' + p = c))) ∨
  (d = 3 ∧ ((c < p ∧ c' + c = q + p) ∨ (p < c ∧ c' + p = c)))

section formulas

variable {k : Nat}

/-- The formula of `PtMap`. -/
def ptMapF (d : Nat) (L x y x' y' : NumExpr k) : Fm k :=
  .or (.and (Fm.eq (.const d) (.const 2)) (.and (Fm.eq x' x) (Fm.eq y' y)))
    (.or (.and (Fm.eq (.const d) (.const 0)) (.and (Fm.eq x' x)
        (Fm.eq (.add y' y) (.add L (.const 1)))))
      (.or (.and (Fm.eq (.const d) (.const 1)) (.and (Fm.eq x' y) (Fm.eq y' x)))
        (.and (Fm.eq (.const d) (.const 3)) (.and (Fm.eq x' y)
          (Fm.eq (.add y' x) (.add L (.const 1)))))))

/-- The formula of `CellMap`. -/
def cellMapF (d : Nat) (L x y x' y' : NumExpr k) : Fm k :=
  .or (.and (Fm.eq (.const d) (.const 2)) (.and (Fm.eq x' x) (Fm.eq y' y)))
    (.or (.and (Fm.eq (.const d) (.const 0)) (.and (Fm.eq x' x) (Fm.eq (.add y' y) L)))
      (.or (.and (Fm.eq (.const d) (.const 1)) (.and (Fm.eq x' y) (Fm.eq y' x)))
        (.and (Fm.eq (.const d) (.const 3)) (.and (Fm.eq x' y) (Fm.eq (.add y' x) L)))))

/-- The formula of `CodeMap`. -/
def codeMapF (p q d : Nat) (c c' : NumExpr k) : Fm k :=
  .or (.and (Fm.eq (.const d) (.const 2)) (Fm.eq c' c))
    (.or (.and (Fm.eq (.const d) (.const 0))
        (.or (.and (Fm.lt c (.const p)) (Fm.eq c' c))
          (.and (Fm.lt (.const p) c) (Fm.eq (.add c' c) (.const (2 * p + q))))))
      (.or (.and (Fm.eq (.const d) (.const 1))
          (.or (.and (Fm.lt c (.const p)) (Fm.eq c' (.add (.const q) c)))
            (.and (Fm.lt (.const p) c) (Fm.eq (.add c' (.const p)) c))))
        (.and (Fm.eq (.const d) (.const 3))
          (.or (.and (Fm.lt c (.const p)) (Fm.eq (.add c' c) (.const (q + p))))
            (.and (Fm.lt (.const p) c) (Fm.eq (.add c' (.const p)) c))))))

theorem eval_ptMapF (d : Nat) (w : Word) (L x y x' y' : NumExpr k) (env : Env k) :
    (ptMapF d L x y x' y').eval w env ↔
      PtMap d (L.eval env) (x.eval env) (y.eval env) (x'.eval env) (y'.eval env) := by
  simp only [ptMapF, PtMap, Fm.eval_or, Fm.eval_and, Fm.eval_eq, NumExpr.eval]

theorem eval_cellMapF (d : Nat) (w : Word) (L x y x' y' : NumExpr k) (env : Env k) :
    (cellMapF d L x y x' y').eval w env ↔
      CellMap d (L.eval env) (x.eval env) (y.eval env) (x'.eval env) (y'.eval env) := by
  simp only [cellMapF, CellMap, Fm.eval_or, Fm.eval_and, Fm.eval_eq, NumExpr.eval]

theorem eval_codeMapF (p q d : Nat) (w : Word) (c c' : NumExpr k) (env : Env k) :
    (codeMapF p q d c c').eval w env ↔ CodeMap p q d (c.eval env) (c'.eval env) := by
  simp only [codeMapF, CodeMap, Fm.eval_or, Fm.eval_and, Fm.eval_eq, Fm.eval_lt, NumExpr.eval]

/-- The frame is `d`: some time below `L` is in neither of the windows `3` and `4` and the first
walk makes a step in the direction `d` at that time. -/
def frameF (d : Nat) (L : NumExpr k) : Fm k :=
  .ex L (.and (notWinF 3 L.lift (.const 0) (.var 0) (.const 0) (.const 0))
    (.and (notWinF 4 L.lift (.const 0) (.var 0) (.const 0) (.const 0))
      (moveGF 2 d L.lift (.var 0))))

theorem eval_frameF (d : Nat) (w : Word) (L : NumExpr k) (env : Env k) :
    (frameF d L).eval w env ↔ ∃ t, t < L.eval env ∧ ¬ WBit w (L.eval env) 3 0 t 0 0 ∧
      ¬ WBit w (L.eval env) 4 0 t 0 0 ∧ MoveG 2 w (L.eval env) d t := by
  simp only [frameF, Fm.eval_ex, Fm.eval_and, eval_notWinF, eval_moveGF, NumExpr.eval,
    NumExpr.eval_lift, extend_zero]

end formulas

/-! ## The direction of a step -/

/-- The direction of the step from `p` to `q`. -/
def stepDir (p q : Cell) : Nat :=
  if q = (p.1 + 1, p.2) then 0 else if q = (p.1, p.2 + 1) then 1
  else if q = (p.1 - 1, p.2) then 2 else 3

theorem stepDir_eq {d : Nat} {p q : Cell} (h : DirP d p q) : stepDir p q = d := by
  unfold stepDir
  obtain ⟨a, b⟩ := p
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp
  · have h1 : ((a, b + 1) : Cell) ≠ (a + 1, b) := fun h => by
      have := congrArg Prod.fst h; dsimp only at this; omega
    simp only [h1, ite_false]; simp
  · have h1 : ((a - 1, b) : Cell) ≠ (a + 1, b) := fun h => by
      have := congrArg Prod.fst h; dsimp only at this; omega
    have h2 : ((a - 1, b) : Cell) ≠ (a, b + 1) := fun h => by
      have := congrArg Prod.fst h; dsimp only at this; omega
    simp only [h1, h2, ite_false]; simp
  · have h1 : ((a, b - 1) : Cell) ≠ (a + 1, b) := fun h => by
      have := congrArg Prod.fst h; dsimp only at this; omega
    have h2 : ((a, b - 1) : Cell) ≠ (a, b + 1) := fun h => by
      have := congrArg Prod.snd h; dsimp only at this; omega
    have h3 : ((a, b - 1) : Cell) ≠ (a - 1, b) := fun h => by
      have := congrArg Prod.fst h; dsimp only at this; omega
    simp only [h1, h2, h3, ite_false]

/-- The direction of a step of a boundary walk. -/
theorem dirP_stepDir {C : Cell → Prop} {o : Cell} (ho : Topo.BoundaryPoint C o) (t : Nat) :
    DirP (stepDir (bwalk C o t) (bwalk C o (t + 1))) (bwalk C o t) (bwalk C o (t + 1)) := by
  obtain ⟨d, hd⟩ := exists_dirP (bwalk_bEdge ho t).2
  rw [stepDir_eq hd]
  exact hd

/-! ## The window of the frame -/

/-- The rule of the window of the frame at the quadruple `(a, b, c, d)`. -/
def FRuleW (m n r s : Nat) (w : Word) (L a b c d : Nat) : Prop :=
  ∃ fd, fd < 4 ∧ (∃ t, t < L ∧ ¬ WBit w L 3 0 t 0 0 ∧ ¬ WBit w L 4 0 t 0 0 ∧ MoveG 2 w L fd t) ∧
  ((a = 0 ∧ d = 0 ∧ ∃ x, x < L + 1 ∧ ∃ y, y < L + 1 ∧ WBit w L 1 0 x y 0 ∧ CellMap fd L x y b c) ∨
   (a = 1 ∧ ∃ x, x < L + 1 ∧ ∃ y, y < L + 1 ∧ WBit w L 2 0 b x y ∧ PtMap fd L x y c d) ∨
   (a = 2 ∧ ∃ x, x < L + 1 ∧ ∃ y, y < L + 1 ∧ WBit w L 5 0 b x y ∧ PtMap fd L x y c d) ∨
   (a = 3 ∧ ∃ e, e < L + 1 ∧ WBit w L 2 2 b c e ∧ CodeMap m s fd e d) ∨
   (a = 4 ∧ ∃ e, e < L + 1 ∧ WBit w L 5 2 b c e ∧ CodeMap r n fd e d))

/-- **The rule of the window of the frame.** -/
def fBody (m n r s : Nat) : Fm 5 :=
  Fm.anyOf ((List.range 4).map fun fd => .and (frameF fd (.var 4))
    (.or (.and (Fm.eq (.var 3) (.const 0)) (.and (Fm.eq (.var 0) (.const 0))
        (Fm.ex2 (.add (.var 4) (.const 1)) (.and (winF 1 (.var 6) (.const 0) (.var 1) (.var 0)
          (.const 0)) (cellMapF fd (.var 6) (.var 1) (.var 0) (.var 4) (.var 3))))))
      (.or (.and (Fm.eq (.var 3) (.const 1)) (Fm.ex2 (.add (.var 4) (.const 1))
          (.and (winF 2 (.var 6) (.const 0) (.var 4) (.var 1) (.var 0))
            (ptMapF fd (.var 6) (.var 1) (.var 0) (.var 3) (.var 2)))))
        (.or (.and (Fm.eq (.var 3) (.const 2)) (Fm.ex2 (.add (.var 4) (.const 1))
            (.and (winF 5 (.var 6) (.const 0) (.var 4) (.var 1) (.var 0))
              (ptMapF fd (.var 6) (.var 1) (.var 0) (.var 3) (.var 2)))))
          (.or (.and (Fm.eq (.var 3) (.const 3)) (.ex (.add (.var 4) (.const 1))
              (.and (winF 2 (.var 5) (.const 2) (.var 3) (.var 2) (.var 0))
                (codeMapF m s fd (.var 0) (.var 1)))))
            (.and (Fm.eq (.var 3) (.const 4)) (.ex (.add (.var 4) (.const 1))
              (.and (winF 5 (.var 5) (.const 2) (.var 3) (.var 2) (.var 0))
                (codeMapF r n fd (.var 0) (.var 1))))))))))

theorem eval_fBody (m n r s : Nat) (w : Word) (L a b c d : Nat) :
    (fBody m n r s).eval w (env4 a b c d L) ↔ FRuleW m n r s w L a b c d := by
  simp only [fBody, FRuleW, eval_anyOf_range, Fm.eval_and, Fm.eval_or, Fm.eval_eq, Fm.eval_ex,
    Fm.eval_ex2, eval_frameF, eval_winF, eval_cellMapF, eval_ptMapF, eval_codeMapF, NumExpr.eval,
    extend_zero, extend_at_one, extend_at_two, extend_at_three, extend_at_four, extend_at_five,
    extend_at_six]

/-- The meaning of the window of the frame, for the component `C`, the first walk from `c₀`,
the chosen time `t` and the second walk from `o`. -/
def TF (m n r s : Nat) (C : Cell → Prop) (c₀ o : Cell) (t L a b c d : Nat) : Prop :=
  (a = 0 ∧ d = 0 ∧ ∃ x y : Nat, C ((x : Int), (y : Int)) ∧
    CellMap (stepDir (bwalk C c₀ t) (bwalk C c₀ (t + 1))) L x y b c) ∨
  (a = 1 ∧ ∃ x y : Nat, bwalk C c₀ b = ((x : Int), (y : Int)) ∧
    PtMap (stepDir (bwalk C c₀ t) (bwalk C c₀ (t + 1))) L x y c d) ∨
  (a = 2 ∧ ∃ x y : Nat, bwalk C o b = ((x : Int), (y : Int)) ∧
    PtMap (stepDir (bwalk C c₀ t) (bwalk C c₀ (t + 1))) L x y c d) ∨
  (a = 3 ∧ ∃ e, codeAt (blab m s C c₀ b) c = some e ∧
    CodeMap m s (stepDir (bwalk C c₀ t) (bwalk C c₀ (t + 1))) e d) ∨
  (a = 4 ∧ ∃ e, codeAt (blab r n C o b) c = some e ∧
    CodeMap r n (stepDir (bwalk C c₀ t) (bwalk C c₀ (t + 1))) e d)

/-- Reading the points of a walk window. -/
theorem twk_walk {p q : Nat} {w : Word} {L kW : Nat} {C : Cell → Prop} {o : Cell}
    (hW : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit w L kW a b c d ↔ TWk p q C o a b c d))
    {i x y : Nat} (hi : i ≤ L) (hx : x ≤ L) (hy : y ≤ L) :
    WBit w L kW 0 i x y ↔ bwalk C o i = ((x : Int), (y : Int)) := by
  rw [hW 0 i x y (Nat.zero_le _) hi hx hy]
  unfold TWk
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
    · exact h2
    · omega
    · omega
  · intro h2; exact Or.inl ⟨rfl, h2⟩

/-- Reading the codes of a walk window. -/
theorem twk_code {p q : Nat} {w : Word} {L kW : Nat} (hL : 2 ≤ L) {C : Cell → Prop} {o : Cell}
    (hW : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit w L kW a b c d ↔ TWk p q C o a b c d))
    {i k e : Nat} (hi : i ≤ L) (hk : k ≤ L) (he : e ≤ L) :
    WBit w L kW 2 i k e ↔ codeAt (blab p q C o i) k = some e := by
  rw [hW 2 i k e hL hi hk he]
  unfold TWk
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
    · omega
    · omega
    · exact h2
  · intro h2; exact Or.inr (Or.inr ⟨rfl, h2⟩)

/-- Reading the lengths of a walk window. -/
theorem twk_len {p q : Nat} {w : Word} {L kW : Nat} (hL : 1 ≤ L) {C : Cell → Prop} {o : Cell}
    (hW : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit w L kW a b c d ↔ TWk p q C o a b c d))
    {i e : Nat} (hi : i ≤ L) (he : e ≤ L) :
    WBit w L kW 1 i e 0 ↔ (blab p q C o i).len = e := by
  rw [hW 1 i e 0 hL hi he (Nat.zero_le _)]
  unfold TWk
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, _, h2⟩ | ⟨h1, _⟩)
    · omega
    · exact h2
    · omega
  · intro h2; exact Or.inr (Or.inl ⟨rfl, rfl, h2⟩)

end Tiling.Rect2
