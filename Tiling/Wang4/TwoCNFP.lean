module

public import Tiling.Wang4.TwoSatP
public import Tiling.Wang4.TwoCNF
public import Tiling.Wang4.Table
import Lean.Elab.Tactic.Omega

/-!
# Tiles that satisfy a formula in 2-CNF: the tiling problem is in P

Let the tiles of `T` be the binary tiles that satisfy a formula `φ` in 2-CNF. A word is a
yes-instance exactly if its set of cells is a region, its frame is well formed, and the formula
of the instance (`tilingFormula φ` on the list of the cells of the word, `cellList`) is
satisfiable. The edges of the graph of the implications of this formula are described by a
formula on the codes of the literals (`edgeF`, `edgeF_iff`): an edge comes from a clause of
`φ` at a cell of the set, or from a boundary edge whose frame color fixes a variable.

Hence **the tiling problem of a set of tiles that is the set of satisfying assignments of a
formula in 2-CNF is in P** (`wangTiling_inP_of_isTwoCNFSet`), and in particular the tiling
problems of the ten palettes of formulas in 2-CNF are in P
(`wangTiling_inP_of_mem_twoCNFPalettes`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## The cells of a word as a list -/

/-- The cells of a word, as a list. -/
def cellList (u : Word) : List Cell :=
  (List.range u.length).flatMap fun x => (List.range u.length).filterMap fun y =>
    if cellBit u x y then some ((x : Int), (y : Int)) else none

theorem mem_cellList {u : Word} {c : Cell} : c ∈ cellList u ↔ wordCells u c := by
  unfold cellList
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨x, -, hc⟩
    obtain ⟨y, -, hy⟩ := List.mem_filterMap.mp hc
    by_cases hb : cellBit u x y = true
    · rw [ite_eq_left hb] at hy
      rw [← Option.some.inj hy, wordCells_natCast]
      exact hb
    · rw [ite_eq_right hb] at hy
      exact absurd hy (by simp)
  · intro h
    obtain ⟨x, y, rfl, -, -, hx, hy⟩ := exists_natCell h
    refine ⟨x, List.mem_range.mpr hx, List.mem_filterMap.mpr ⟨y, List.mem_range.mpr hy, ?_⟩⟩
    rw [ite_eq_left ((wordCells_natCast u x y).mp h)]

/-! ## Codes of the literals of edges -/

/-- The first coordinate of the cell that names the edge on the side `s`. -/
def evX : Side → Nat → Nat
  | .east, x => x + 1
  | _, x => x

/-- The second coordinate of the cell that names the edge on the side `s`. -/
def evY : Side → Nat → Nat
  | .south, y => y + 1
  | _, y => y

/-- The flag of the edge on the side `s`: `1` for the horizontal edges. -/
def evH : Side → Nat
  | .north => 1
  | .east => 0
  | .south => 1
  | .west => 0

theorem evH_le (s : Side) : evH s ≤ 1 := by cases s <;> decide

theorem edgeVar_natCast (s : Side) (x y : Nat) :
    edgeVar ((x : Int), (y : Int)) s = ((((evX s x : Nat) : Int), ((evY s y : Nat) : Int)), evH s == 1) := by
  cases s <;> simp only [edgeVar, neighbor, evX, evY, evH] <;> refine Prod.ext ?_ rfl <;>
    refine Prod.ext ?_ ?_ <;> simp only <;> omega

/-- The literal with the code `(P, Y)` is the literal with the value `v` of the edge on the side
`s` of the cell `(x, y)`. -/
def IsLitW (P Y x y : Nat) (s : Side) (v : Bool) : Prop :=
  P = 4 * evX s x + 2 * evH s + bitN v ∧ Y = evY s y

theorem litOf_eq_edge {P Y x y : Nat} {s : Side} {v : Bool} :
    litOf P Y = (edgeVar ((x : Int), (y : Int)) s, v) ↔ IsLitW P Y x y s v := by
  have hv : (bitN v == 1) = v := by cases v <;> rfl
  have e := litOf_var (evX s x) (evY s y) (evH s) (bitN v) (evH_le s) (bitN_le v)
  rw [hv, ← edgeVar_natCast] at e
  constructor
  · intro h
    have h1 := congrArg codeP h
    have h2 := congrArg codeY h
    rw [← e, codeP_litOf, codeP_litOf] at h1
    rw [← e, codeY_litOf, codeY_litOf] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    exact e

/-- The literal of an edge with the value `v`, negated. -/
theorem neg_edge (c : Cell) (s : Side) (v : Bool) :
    TwoSat.neg (edgeVar c s, v) = (edgeVar c s, !v) := rfl

/-- The clause `X` gives the edge from `l` to `m` in the graph of the implications. -/
def EdgeAt (l m : ELit) (X : ELit × ELit) : Prop := (TwoSat.neg l, m) = X ∨ (m, TwoSat.neg l) = X

theorem edge_iff (F : TwoSat.Formula (Cell × Bool)) (l m : ELit) :
    TwoSat.Edge F l m ↔ ∃ X ∈ F, EdgeAt l m X := by
  unfold TwoSat.Edge EdgeAt
  constructor
  · rintro (h | h)
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩
  · rintro ⟨X, hX, rfl | rfl⟩
    · exact Or.inl hX
    · exact Or.inr hX

/-- The edges from the clause of the literals with the values `v₁` and `v₂` of the edges on the
sides `s₁` and `s₂` of `(x, y)`, between the codes `(p, q)` and `(c, d)`. -/
def PairEdgeW (p q c d x y : Nat) (s₁ : Side) (v₁ : Bool) (s₂ : Side) (v₂ : Bool) : Prop :=
  (IsLitW p q x y s₁ (!v₁) ∧ IsLitW c d x y s₂ v₂) ∨
    (IsLitW p q x y s₂ (!v₂) ∧ IsLitW c d x y s₁ v₁)

theorem pairEdge_iff {p q c d x y : Nat} {s₁ s₂ : Side} {v₁ v₂ : Bool} :
    PairEdgeW p q c d x y s₁ v₁ s₂ v₂ ↔
      EdgeAt (litOf p q) (litOf c d) ((edgeVar ((x : Int), (y : Int)) s₁, v₁),
        (edgeVar ((x : Int), (y : Int)) s₂, v₂)) := by
  unfold PairEdgeW EdgeAt
  have hneg : ∀ (l : ELit) (s : Side) (v : Bool),
      TwoSat.neg l = (edgeVar ((x : Int), (y : Int)) s, v) ↔
        l = (edgeVar ((x : Int), (y : Int)) s, !v) := by
    intro l s v
    constructor
    · intro h; rw [← TwoSat.neg_neg l, h]; rfl
    · intro h; rw [h, neg_edge, Bool.not_not]
  simp only [Prod.mk.injEq, hneg, litOf_eq_edge]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩

/-! ## Formulas for the edges -/

section Formulas

variable {k : Nat}

/-- The numeric expression of `evX`. -/
def evXE : Side → NumExpr k → NumExpr k
  | .east, x => .add x (.const 1)
  | _, x => x

/-- The numeric expression of `evY`. -/
def evYE : Side → NumExpr k → NumExpr k
  | .south, y => .add y (.const 1)
  | _, y => y

@[simp] theorem eval_evXE (s : Side) (x : NumExpr k) (env : Env k) :
    (evXE s x).eval env = evX s (x.eval env) := by
  cases s <;> rfl

@[simp] theorem eval_evYE (s : Side) (y : NumExpr k) (env : Env k) :
    (evYE s y).eval env = evY s (y.eval env) := by
  cases s <;> rfl

/-- The formula of `IsLitW`. -/
def isLitF (P Y x y : NumExpr k) (s : Side) (v : Bool) : Fm k :=
  .and (Fm.eq P (.add (.mul (.const 4) (evXE s x)) (.const (2 * evH s + bitN v))))
    (Fm.eq Y (evYE s y))

theorem eval_isLitF (w : Word) (P Y x y : NumExpr k) (s : Side) (v : Bool) (env : Env k) :
    (isLitF P Y x y s v).eval w env ↔
      IsLitW (P.eval env) (Y.eval env) (x.eval env) (y.eval env) s v := by
  simp only [isLitF, Fm.eval_and, Fm.eval_eq, NumExpr.eval, eval_evXE, eval_evYE, IsLitW]
  omega

/-- The formula of `PairEdgeW`. -/
def pairEdgeF (p q c d x y : NumExpr k) (s₁ : Side) (v₁ : Bool) (s₂ : Side) (v₂ : Bool) :
    Fm k :=
  .or (.and (isLitF p q x y s₁ (!v₁)) (isLitF c d x y s₂ v₂))
    (.and (isLitF p q x y s₂ (!v₂)) (isLitF c d x y s₁ v₁))

theorem eval_pairEdgeF (w : Word) (p q c d x y : NumExpr k) (s₁ : Side) (v₁ : Bool) (s₂ : Side)
    (v₂ : Bool) (env : Env k) :
    (pairEdgeF p q c d x y s₁ v₁ s₂ v₂).eval w env ↔
      PairEdgeW (p.eval env) (q.eval env) (c.eval env) (d.eval env) (x.eval env) (y.eval env)
        s₁ v₁ s₂ v₂ := by
  simp only [pairEdgeF, PairEdgeW, Fm.eval_or, Fm.eval_and, eval_isLitF]

/-- The edges of a clause of `φ` at the cell `(x, y)`. -/
def clauseEdgeF (p q c d x y : NumExpr k) : Clause → Fm k
  | [] => .or (pairEdgeF p q c d x y .north true .north true)
      (pairEdgeF p q c d x y .north false .north false)
  | [a] => pairEdgeF p q c d x y a.side a.pos a.side a.pos
  | [a, b] => pairEdgeF p q c d x y a.side a.pos b.side b.pos
  | _ :: _ :: _ :: _ => .ff

/-- The edges of the clauses that fix the color of the frame on the side `s` of `(x, y)`: the
color `1` if it is marked, otherwise the color `0` if it is marked, otherwise a contradiction. -/
def frameEdgeF (n p q c d x y : NumExpr k) (s : Side) : Fm k :=
  .and (outSF n (nbXE s x) (nbYE s y))
    (.or (.and (markF n x y s (.const 1)) (pairEdgeF p q c d x y s true s true))
      (.and (notMarkF n x y s (.const 1))
        (.or (.and (markF n x y s (.const 0)) (pairEdgeF p q c d x y s false s false))
          (.and (notMarkF n x y s (.const 0))
            (.or (pairEdgeF p q c d x y s true s true)
              (pairEdgeF p q c d x y s false s false))))))

end Formulas

/-- The formula of the edges of the formula of an instance, between the codes `(p, q)` (the
variables `3` and `2`) and `(c, d)` (the variables `1` and `0`), with the length `n` of the
padded word (the variable `4`). -/
def edgeF (φ : CNF) : Fm 5 :=
  Fm.ex2 (.add (.var 4) (.const 1))
    (.and (inSF (.var 6) (.var 1) (.var 0))
      (.or (Fm.anyOf (φ.map (clauseEdgeF (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))
        (Fm.anyOf (allSides.map
          (frameEdgeF (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))

/-! ## The edges of the formula of an instance -/

theorem mem_clauseAt_edge {x y p q c d : Nat} (cl : Clause) (w : Word) (n : Nat) :
    (clauseEdgeF (k := 7) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0) cl).eval w
        (extend y (extend x (extend d (extend c (extend q (extend p (fun _ => n))))))) ↔
      ∃ X ∈ clauseAt ((x : Int), (y : Int)) cl, EdgeAt (litOf p q) (litOf c d) X := by
  match cl with
  | [] =>
    simp only [clauseEdgeF, Fm.eval_or, eval_pairEdgeF, NumExpr.eval, extend_zero,
      extend_at_one, extend_at_two, extend_at_three, extend_at_four, extend_at_five,
      pairEdge_iff, clauseAt, falseClauses, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]
    rfl
  | [a] =>
    simp only [clauseEdgeF, eval_pairEdgeF, NumExpr.eval, extend_zero, extend_at_one,
      extend_at_two, extend_at_three, extend_at_four, extend_at_five, pairEdge_iff, clauseAt,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_left]
    rfl
  | [a, b] =>
    simp only [clauseEdgeF, eval_pairEdgeF, NumExpr.eval, extend_zero, extend_at_one,
      extend_at_two, extend_at_three, extend_at_four, extend_at_five, pairEdge_iff, clauseAt,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_left]
    rfl
  | _ :: _ :: _ :: _ =>
    simp [clauseEdgeF, clauseAt]

/-- The frame read from the marks of a word: `1` if the color `1` is marked, otherwise `0` if
the color `0` is marked, otherwise `2`. -/
def markFrame (u : Word) (c : Cell) (s : Side) : Nat :=
  if wordMarks u c s 1 then 1 else if wordMarks u c s 0 then 0 else 2

theorem frameEdge_iff {u w : Word} {n : Nat} (hR : Reads u w n) {x y p q c d : Nat}
    (hc : wordCells u ((x : Int), (y : Int))) (s : Side) :
    (frameEdgeF (k := 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0) s).eval w
        (extend y (extend x (extend d (extend c (extend q (extend p (fun _ => n))))))) ↔
      ¬ ((neighbor ((x : Int), (y : Int)) s) ∈ cellList u) ∧
        ∃ X ∈ (if markFrame u ((x : Int), (y : Int)) s = 1 then
            [((edgeVar ((x : Int), (y : Int)) s, true), (edgeVar ((x : Int), (y : Int)) s, true))]
          else if markFrame u ((x : Int), (y : Int)) s = 0 then
            [((edgeVar ((x : Int), (y : Int)) s, false), (edgeVar ((x : Int), (y : Int)) s, false))]
          else falseClauses (edgeVar ((x : Int), (y : Int)) s)),
          EdgeAt (litOf p q) (litOf c d) X := by
  obtain ⟨hx1, hy1⟩ := one_le_of_wordCells hc
  simp only [frameEdgeF, Fm.eval_and, Fm.eval_or, eval_outSF, eval_markF, eval_notMarkF,
    eval_pairEdgeF, eval_nbXE, eval_nbYE, NumExpr.eval, extend_zero, extend_at_one,
    extend_at_two, extend_at_three, extend_at_four, extend_at_five, extend_at_six, pairEdge_iff,
    mem_cellList]
  rw [hR.out_neighbor s hx1 hy1]
  simp only [hR.mark]
  unfold markFrame
  apply and_congr_right
  intro _
  by_cases m1 : wordMarks u ((x : Int), (y : Int)) s 1
  · rw [ite_eq_left m1, ite_eq_left rfl]
    simp only [List.mem_singleton, exists_eq_left]
    exact ⟨fun h => by rcases h with ⟨-, h⟩ | ⟨h, -⟩; exact h; exact absurd m1 h,
      fun h => Or.inl ⟨m1, h⟩⟩
  · rw [ite_eq_right m1]
    by_cases m0 : wordMarks u ((x : Int), (y : Int)) s 0
    · rw [ite_eq_left m0, ite_eq_right (by decide), ite_eq_left rfl]
      simp only [List.mem_singleton, exists_eq_left]
      constructor
      · rintro (⟨h, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩)
        · exact absurd h m1
        · exact h
        · exact absurd m0 h
      · intro h
        exact Or.inr ⟨m1, Or.inl ⟨m0, h⟩⟩
    · rw [ite_eq_right m0, ite_eq_right (by decide), ite_eq_right (by decide)]
      unfold falseClauses
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      constructor
      · rintro (⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩)
        · exact absurd h m1
        · exact absurd h m0
        · exact h
      · intro h
        exact Or.inr ⟨m1, Or.inr ⟨m0, h⟩⟩

/-- **The edges of the formula of an instance, as a formula.** -/
theorem edgeF_iff {φ : CNF} {u w : Word} {n : Nat} (hR : Reads u w n) (p q c d : Nat) :
    (edgeF φ).eval w (extend d (extend c (extend q (extend p (fun _ => n))))) ↔
      TwoSat.Edge (tilingFormula φ (cellList u) (markFrame u)) (litOf p q) (litOf c d) := by
  rw [edge_iff]
  unfold edgeF
  rw [Fm.eval_ex2]
  simp only [Fm.eval_and, Fm.eval_or, eval_inSF, Fm.eval_anyOf, List.mem_map, NumExpr.eval,
    extend_zero, extend_at_one, extend_at_two, extend_at_three, extend_at_four, extend_at_five,
    extend_at_six]
  constructor
  · rintro ⟨x, -, y, -, hin, h⟩
    have hc := (hR.cell x y).mp hin
    have hcl : ((x : Int), (y : Int)) ∈ cellList u := mem_cellList.mpr hc
    rcases h with ⟨f, ⟨cl, hcl', rfl⟩, hf⟩ | ⟨f, ⟨s, -, rfl⟩, hf⟩
    · obtain ⟨X, hX, he⟩ := (mem_clauseAt_edge cl w n).mp hf
      exact ⟨X, List.mem_flatMap.mpr ⟨_, hcl, List.mem_append_left _
        (List.mem_flatMap.mpr ⟨cl, hcl', hX⟩)⟩, he⟩
    · obtain ⟨hn, X, hX, he⟩ := (frameEdge_iff hR hc s).mp hf
      refine ⟨X, List.mem_flatMap.mpr ⟨_, hcl, List.mem_append_right _ ?_⟩, he⟩
      unfold frameClauses
      exact List.mem_flatMap.mpr ⟨s, mem_allSides s, by rw [ite_eq_right hn]; exact hX⟩
  · rintro ⟨X, hX, he⟩
    obtain ⟨cell, hcell, hX⟩ := List.mem_flatMap.mp hX
    have hc := mem_cellList.mp hcell
    obtain ⟨x, y, rfl, -, -, hx, hy⟩ := exists_natCell hc
    have := hR.len
    refine ⟨x, by omega, y, by omega, (hR.cell x y).mpr hc, ?_⟩
    rcases List.mem_append.mp hX with hX | hX
    · obtain ⟨cl, hcl', hX⟩ := List.mem_flatMap.mp hX
      exact Or.inl ⟨_, ⟨cl, hcl', rfl⟩, (mem_clauseAt_edge cl w n).mpr ⟨X, hX, he⟩⟩
    · unfold frameClauses at hX
      obtain ⟨s, -, hX⟩ := List.mem_flatMap.mp hX
      by_cases hn : neighbor ((x : Int), (y : Int)) s ∈ cellList u
      · rw [ite_eq_left hn] at hX
        simp at hX
      · rw [ite_eq_right hn] at hX
        exact Or.inr ⟨_, ⟨s, mem_allSides s, rfl⟩,
          (frameEdge_iff hR hc s).mpr ⟨hn, X, hX, he⟩⟩

/-! ## The variables of the formula of an instance -/

theorem mem_vars_tilingFormula {φ : CNF} {cells : List Cell} {frame : Cell → Side → Nat}
    {v : Cell × Bool} (h : v ∈ TwoSat.vars (tilingFormula φ cells frame)) :
    ∃ c ∈ cells, ∃ s, v = edgeVar c s := by
  unfold TwoSat.vars at h
  obtain ⟨X, hX, hv⟩ := List.mem_flatMap.mp h
  obtain ⟨c, hc, hX⟩ := List.mem_flatMap.mp hX
  refine ⟨c, hc, ?_⟩
  have hv' : v = X.1.1 ∨ v = X.2.1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    exact hv
  rcases List.mem_append.mp hX with hX | hX
  · obtain ⟨cl, -, hX⟩ := List.mem_flatMap.mp hX
    match cl, hX with
    | [], hX =>
      unfold clauseAt falseClauses at hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl <;> rcases hv' with rfl | rfl <;> exact ⟨.north, rfl⟩
    | [a], hX =>
      simp only [clauseAt, List.mem_cons, List.not_mem_nil, or_false] at hX
      subst hX
      rcases hv' with rfl | rfl <;> exact ⟨a.side, rfl⟩
    | [a, b], hX =>
      simp only [clauseAt, List.mem_cons, List.not_mem_nil, or_false] at hX
      subst hX
      rcases hv' with rfl | rfl
      · exact ⟨a.side, rfl⟩
      · exact ⟨b.side, rfl⟩
    | _ :: _ :: _ :: _, hX => simp [clauseAt] at hX
  · unfold frameClauses at hX
    obtain ⟨s, -, hX⟩ := List.mem_flatMap.mp hX
    refine ⟨s, ?_⟩
    split at hX
    · simp at hX
    · split at hX
      · rw [List.mem_singleton] at hX
        subst hX
        rcases hv' with rfl | rfl <;> rfl
      · split at hX
        · rw [List.mem_singleton] at hX
          subst hX
          rcases hv' with rfl | rfl <;> rfl
        · unfold falseClauses at hX
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
          rcases hX with rfl | rfl <;> rcases hv' with rfl | rfl <;> rfl

theorem vars_bound {φ : CNF} {u : Word} {frame : Cell → Side → Nat} {v : Cell × Bool}
    (h : v ∈ TwoSat.vars (tilingFormula φ (cellList u) frame)) :
    0 ≤ v.1.1 ∧ v.1.1 ≤ u.length ∧ 0 ≤ v.1.2 ∧ v.1.2 ≤ u.length := by
  obtain ⟨c, hc, s, rfl⟩ := mem_vars_tilingFormula h
  have hb := wordCells_bound u c (mem_cellList.mp hc)
  cases s <;> simp only [edgeVar, neighbor] <;> omega

/-! ## The tiling problem is in P -/

/-- The padding of the 2-SAT stage: the codes `4x + 2h + v` of the literals are admissible. -/
def twoSatPad : NumExpr 1 := .add (.mul (.const 3) (.var 0)) (.const 3)

theorem flatMap_congr_mem {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a (List.mem_cons_self ..),
      ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

/-- For a word with a well-formed frame, the formula of the frame read from the marks is the
formula of the frame of the word. -/
theorem tilingFormula_markFrame {φ : CNF} {u : Word} (hF : FrameOK u) :
    tilingFormula φ (cellList u) (markFrame u) = tilingFormula φ (cellList u) (frameOfWord u) := by
  unfold tilingFormula
  apply flatMap_congr_mem
  intro c hc
  congr 1
  unfold frameClauses
  apply flatMap_congr_mem
  intro d _
  by_cases hn : neighbor c d ∈ cellList u
  · rw [ite_eq_left hn, ite_eq_left hn]
  · rw [ite_eq_right hn, ite_eq_right hn]
    have hcell := mem_cellList.mp hc
    have hn' : ¬ wordCells u (neighbor c d) := fun h => hn (mem_cellList.mpr h)
    have key := fun k => wordMarks_iff_frameOfWord hF hcell hn' k
    unfold markFrame
    by_cases m1 : wordMarks u c d 1
    · have e1 : frameOfWord u c d = 1 := ((key 1).mp m1).symm
      rw [ite_eq_left m1, ite_eq_left rfl, ite_eq_left e1]
    · have e1 : ¬ frameOfWord u c d = 1 := fun h => m1 ((key 1).mpr h.symm)
      rw [ite_eq_right m1, ite_eq_right e1]
      by_cases m0 : wordMarks u c d 0
      · have e0 : frameOfWord u c d = 0 := ((key 0).mp m0).symm
        rw [ite_eq_left m0, ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left e0]
      · have e0 : ¬ frameOfWord u c d = 0 := fun h => m0 ((key 0).mpr h.symm)
        rw [ite_eq_right m0, ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right e0]

/-- **The tiling problem of the binary tiles that satisfy a formula in 2-CNF is in P.** -/
theorem wangTiling_inP_of_twoCNF {T : List WangTile} {φ : CNF} (hφ : φ.IsTwo)
    (hT : IsSolutionSet T φ) : InP (WangTiling T) := by
  have hsat : InP (fun u => TwoSat.Satisfiable (tilingFormula φ (cellList u) (markFrame u))) :=
    inP_of_twoSat twoSatPad (edgeF φ) (fun u => tilingFormula φ (cellList u) (markFrame u))
      (fun u => by rw [length_pad]; simp only [twoSatPad, NumExpr.eval]; omega)
      (fun _ _ hv => vars_bound hv)
      (fun u _ hw p q c d _ _ _ _ => edgeF_iff (reads_pad _ u hw) p q c d)
      (fun _ => Iff.rfl)
  refine InP.congr (InP.and regionTest_inP (InP.and inP_frameOK hsat)) (fun u => ?_)
  rw [wangTiling_iff]
  have hcells : (fun c => c ∈ cellList u) = wordCells u := funext fun c => propext mem_cellList
  have alg : FrameOK u → (TwoSat.Satisfiable (tilingFormula φ (cellList u) (markFrame u)) ↔
      ∃ tile, IsWangTiling T (wordCells u) (frameOfWord u) tile) := by
    intro hF
    rw [tilingFormula_markFrame hF, satisfiable_tilingFormula_iff hφ hT, hcells]
  constructor
  · rintro ⟨hreg, hF, hs⟩
    exact ⟨hreg, hF, (alg hF).mp hs⟩
  · rintro ⟨hreg, hF, ht⟩
    exact ⟨hreg, hF, (alg hF).mpr ht⟩

/-- **The tiling problem of a set of tiles that is the set of satisfying assignments of a formula
in 2-CNF is in P.** -/
theorem wangTiling_inP_of_isTwoCNFSet {T : List WangTile} (h : IsTwoCNFSet T) :
    InP (WangTiling T) := by
  obtain ⟨φ, hφ, hT⟩ := h
  exact wangTiling_inP_of_twoCNF hφ hT

/-- The tiling problems of the ten palettes of formulas in 2-CNF are in P. -/
theorem wangTiling_inP_of_mem_twoCNFPalettes {Q : List Nat} (hQ : Q ∈ twoCNFPalettes) :
    InP (WangTiling (paletteTiles Q)) :=
  wangTiling_inP_of_isTwoCNFSet (isTwoCNFSet_of_mem_twoCNFPalettes hQ)

/-- **At most four tiles, given the seventeen palettes that are not sets of satisfying
assignments of formulas in 2-CNF.** -/
theorem wangTiling_inP_of_length_le_four_of_seventeen
    (hrest : ∀ Q ∈ rowWordPalettes ++ columnOnePalettes ++ columnStepPalettes ++ specialPalettes,
      InP (WangTiling (paletteTiles Q)))
    (T : List WangTile) (hT : T.length ≤ 4) : InP (WangTiling T) := by
  apply wangTiling_inP_of_length_le_four_of_palettes _ T hT
  intro Q hQ
  unfold remainingPalettes at hQ
  simp only [List.mem_append] at hQ
  rcases hQ with (((h | h) | h) | h) | h
  · exact wangTiling_inP_of_mem_twoCNFPalettes h
  · exact hrest Q (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl h)))
  · exact hrest Q (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr h)))
  · exact hrest Q (by simp only [List.mem_append]; exact Or.inl (Or.inr h))
  · exact hrest Q (by simp only [List.mem_append]; exact Or.inr h)

end Tiling.Wang4
