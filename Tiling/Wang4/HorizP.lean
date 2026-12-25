module

public import Tiling.Wang4.Horiz
import Lean.Elab.Tactic.Omega

/-!
# The palette `0000`, `0001`, `0110`, `1100`: the tiling problem is in P

The clauses of the formula in the horizontal edges of a cell are instances of clause templates
(`HTemplate`): a template names each of its two edges by the cell (the cell itself or its
western neighbor) and the side (north or south), and gives the two values. The formula of the
edges of the graph of the implications (`horizEdgeF`) is built from the same templates, so that
it describes exactly the edges of the formula of every word (`horizEdgeF_iff`). With the 2-SAT
stage this proves that **the tiling problem of the palette `{0, 1, 6, 12}` is in P**
(`wangTiling_inP_palette_0_1_6_12`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Clause templates -/

/-- A clause of two literals of horizontal edges near a cell: for each literal, whether the
edge belongs to the western neighbor, whether it is the south side, and its value. -/
structure HTemplate where
  /-- The first edge belongs to the western neighbor. -/
  wa : Bool
  /-- The first edge is a south side. -/
  sa : Bool
  /-- The value of the first literal. -/
  va : Bool
  /-- The second edge belongs to the western neighbor. -/
  wb : Bool
  /-- The second edge is a south side. -/
  sb : Bool
  /-- The value of the second literal. -/
  vb : Bool

/-- The cell whose north side is the edge named by `w` and `s` near the cell `c`. -/
def hcell (c : Cell) (w s : Bool) : Cell :=
  ((if w then c.1 - 1 else c.1), (if s then c.2 + 1 else c.2))

/-- The clause of a template at the cell `c`. -/
def HTemplate.inst (t : HTemplate) (c : Cell) : ELit × ELit :=
  (((hcell c t.wa t.sa, true), t.va), ((hcell c t.wb t.sb, true), t.vb))

/-- The template of the clause `¬n ∨ ¬s` of a cell. -/
def tNS : List HTemplate := [⟨false, false, false, false, true, false⟩]

/-- The templates of the clauses between a cell and its western neighbor. -/
def tWest : List HTemplate :=
  [⟨false, false, false, true, false, false⟩, ⟨false, false, false, true, true, false⟩,
    ⟨false, true, false, true, false, false⟩, ⟨false, true, false, true, true, false⟩]

/-- The templates of the clauses `¬n` and `¬s` of a cell. -/
def tNotNS : List HTemplate :=
  [⟨false, false, false, false, false, false⟩, ⟨false, true, false, false, true, false⟩]

/-- The templates of the contradiction on the north side. -/
def tFalseN : List HTemplate :=
  [⟨false, false, true, false, false, true⟩, ⟨false, false, false, false, false, false⟩]

/-- The templates of the contradiction on the south side. -/
def tFalseS : List HTemplate :=
  [⟨false, true, true, false, true, true⟩, ⟨false, true, false, false, true, false⟩]

/-- The template of the clause `n ∨ s` of a cell. -/
def tOr : List HTemplate := [⟨false, false, true, false, true, true⟩]

/-- The template of the clause `n` of a cell. -/
def tN1 : List HTemplate := [⟨false, false, true, false, false, true⟩]

/-- The template of the clause `¬n` of a cell. -/
def tN0 : List HTemplate := [⟨false, false, false, false, false, false⟩]

/-- The template of the clause `s` of a cell. -/
def tS1 : List HTemplate := [⟨false, true, true, false, true, true⟩]

/-- The template of the clause `¬s` of a cell. -/
def tS0 : List HTemplate := [⟨false, true, false, false, true, false⟩]

/-- The clauses of a cell, written with templates. -/
theorem horizClauses_eq (cells : List Cell) (frame : Cell → Side → Nat) (c : Cell) :
    horizClauses cells frame c =
      tNS.map (·.inst c) ++
      (if neighbor c .west ∈ cells then tWest.map (·.inst c) else []) ++
      (if neighbor c .west ∈ cells then [] else
        frameIf (frame c .west) (tNotNS.map (·.inst c)) (([] : List HTemplate).map (·.inst c))
          (tFalseN.map (·.inst c))) ++
      (if neighbor c .east ∈ cells then [] else
        frameIf (frame c .east) (tOr.map (·.inst c)) (tNotNS.map (·.inst c))
          (tFalseN.map (·.inst c))) ++
      (if neighbor c .north ∈ cells then [] else
        frameIf (frame c .north) (tN1.map (·.inst c)) (tN0.map (·.inst c))
          (tFalseN.map (·.inst c))) ++
      (if neighbor c .south ∈ cells then [] else
        frameIf (frame c .south) (tS1.map (·.inst c)) (tS0.map (·.inst c))
          (tFalseS.map (·.inst c))) :=
  rfl

/-! ## Codes of the literals of horizontal edges -/

/-- The literal with the code `(P, Q)` is the literal with the value `v` of the horizontal edge
on the north side of the cell `(X, Y)`. -/
def HLitW (P Q X Y : Nat) (v : Bool) : Prop := P = 4 * X + 2 + bitN v ∧ Q = Y

theorem litOf_eq_h {P Q X Y : Nat} {v : Bool} :
    litOf P Q = (((((X : Nat) : Int), ((Y : Nat) : Int)), true), v) ↔ HLitW P Q X Y v := by
  have hv : (bitN v == 1) = v := by cases v <;> rfl
  have e := litOf_var X Y 1 (bitN v) (Nat.le_refl 1) (bitN_le v)
  rw [hv] at e
  have e' : (1 == 1) = true := rfl
  rw [e'] at e
  constructor
  · intro h
    have h1 := congrArg codeP h
    have h2 := congrArg codeY h
    rw [← e, codeP_litOf, codeP_litOf] at h1
    rw [← e, codeY_litOf, codeY_litOf] at h2
    exact ⟨by omega, h2⟩
  · rintro ⟨rfl, rfl⟩
    have : 4 * X + 2 + bitN v = 4 * X + 2 * 1 + bitN v := by omega
    rw [this]
    exact e

/-- The first coordinate of the cell of an edge near `(x, y)`. -/
def hX (w : Bool) (x : Nat) : Nat := if w then x - 1 else x

/-- The second coordinate of the cell of an edge near `(x, y)`. -/
def hY (s : Bool) (y : Nat) : Nat := if s then y + 1 else y

theorem hcell_natCast {x y : Nat} (hx : 1 ≤ x) (w s : Bool) :
    hcell ((x : Int), (y : Int)) w s = (((hX w x : Nat) : Int), ((hY s y : Nat) : Int)) := by
  cases w <;> cases s <;> refine Prod.ext ?_ ?_ <;>
    simp only [hcell, hX, hY, Bool.false_eq_true, ite_false, ite_true] <;> omega

/-! ## Formulas of templates -/

section Formulas

variable {k : Nat}

/-- The formula of `HLitW`. -/
def hLitF (P Q X Y : NumExpr k) (v : Bool) : Fm k :=
  .and (Fm.eq P (.add (.mul (.const 4) X) (.const (2 + bitN v)))) (Fm.eq Q Y)

/-- The numeric expression of `hX`. -/
def hXE (w : Bool) (x : NumExpr k) : NumExpr k := if w then .sub x (.const 1) else x

/-- The numeric expression of `hY`. -/
def hYE (s : Bool) (y : NumExpr k) : NumExpr k := if s then .add y (.const 1) else y

@[simp] theorem eval_hXE (w : Bool) (x : NumExpr k) (env : Env k) :
    (hXE w x).eval env = hX w (x.eval env) := by
  cases w <;> rfl

@[simp] theorem eval_hYE (s : Bool) (y : NumExpr k) (env : Env k) :
    (hYE s y).eval env = hY s (y.eval env) := by
  cases s <;> rfl

/-- The formula of the edges of the clause of a template at the cell `(x, y)`, between the
codes `(p, q)` and `(c, d)`. -/
def templF (p q c d x y : NumExpr k) (t : HTemplate) : Fm k :=
  .or (.and (hLitF p q (hXE t.wa x) (hYE t.sa y) (!t.va)) (hLitF c d (hXE t.wb x) (hYE t.sb y) t.vb))
    (.and (hLitF p q (hXE t.wb x) (hYE t.sb y) (!t.vb)) (hLitF c d (hXE t.wa x) (hYE t.sa y) t.va))

theorem eval_templF (w : Word) (p q c d x y : NumExpr k) (t : HTemplate) (env : Env k)
    (hx : 1 ≤ x.eval env) :
    (templF p q c d x y t).eval w env ↔
      EdgeAt (litOf (p.eval env) (q.eval env)) (litOf (c.eval env) (d.eval env))
        (t.inst ((((x.eval env : Nat) : Int)), (((y.eval env : Nat) : Int)))) := by
  have hneg : ∀ (l : ELit) (X Y : Nat) (v : Bool),
      TwoSat.neg l = (((((X : Nat) : Int), ((Y : Nat) : Int)), true), v) ↔
        l = (((((X : Nat) : Int), ((Y : Nat) : Int)), true), !v) := by
    intro l X Y v
    constructor
    · intro h; rw [← TwoSat.neg_neg l, h]; rfl
    · intro h; rw [h]; unfold TwoSat.neg; simp only [Bool.not_not]
  unfold HTemplate.inst EdgeAt
  rw [hcell_natCast hx, hcell_natCast hx]
  simp only [templF, hLitF, Fm.eval_or, Fm.eval_and, Fm.eval_eq, NumExpr.eval, eval_hXE,
    eval_hYE, Prod.mk.injEq, hneg, litOf_eq_h, HLitW]
  constructor
  · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩)
    · exact Or.inl ⟨⟨by omega, h2⟩, ⟨by omega, h4⟩⟩
    · exact Or.inr ⟨⟨by omega, h4⟩, ⟨by omega, h2⟩⟩
  · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩)
    · exact Or.inl ⟨⟨by omega, h2⟩, ⟨by omega, h4⟩⟩
    · exact Or.inr ⟨⟨by omega, h4⟩, ⟨by omega, h2⟩⟩

theorem eval_anyOf_templF (w : Word) (p q c d x y : NumExpr k) (L : List HTemplate)
    (env : Env k) (hx : 1 ≤ x.eval env) :
    (Fm.anyOf (L.map (templF p q c d x y))).eval w env ↔
      ∃ X ∈ L.map (·.inst ((((x.eval env : Nat) : Int)), (((y.eval env : Nat) : Int)))),
        EdgeAt (litOf (p.eval env) (q.eval env)) (litOf (c.eval env) (d.eval env)) X := by
  rw [Fm.eval_anyOf]
  constructor
  · rintro ⟨f, hf, hev⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
    exact ⟨_, List.mem_map_of_mem ht, (eval_templF w p q c d x y t env hx).mp hev⟩
  · rintro ⟨X, hX, he⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hX
    exact ⟨_, List.mem_map_of_mem ht, (eval_templF w p q c d x y t env hx).mpr he⟩

/-- The choice by the marked frame color, as a formula. -/
def frameIfF (n x y : NumExpr k) (s : Side) (A B C : Fm k) : Fm k :=
  .or (.and (markF n x y s (.const 1)) A)
    (.and (notMarkF n x y s (.const 1))
      (.or (.and (markF n x y s (.const 0)) B) (.and (notMarkF n x y s (.const 0)) C)))

end Formulas

theorem exists_frameIf_markFrame {u : Word} {c : Cell} {s : Side} {A B C : List (ELit × ELit)}
    {E : ELit × ELit → Prop} :
    (∃ X ∈ frameIf (markFrame u c s) A B C, E X) ↔
      (wordMarks u c s 1 ∧ ∃ X ∈ A, E X) ∨
        (¬ wordMarks u c s 1 ∧ ((wordMarks u c s 0 ∧ ∃ X ∈ B, E X) ∨
          (¬ wordMarks u c s 0 ∧ ∃ X ∈ C, E X))) := by
  unfold frameIf markFrame
  by_cases m1 : wordMarks u c s 1
  · rw [ite_eq_left m1, ite_eq_left rfl]
    constructor
    · intro h
      exact Or.inl ⟨m1, h⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd m1 h
  · rw [ite_eq_right m1]
    by_cases m0 : wordMarks u c s 0
    · rw [ite_eq_left m0, ite_eq_right (by decide), ite_eq_left rfl]
      constructor
      · intro h; exact Or.inr ⟨m1, Or.inl ⟨m0, h⟩⟩
      · rintro (⟨h, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩)
        · exact absurd h m1
        · exact h
        · exact absurd m0 h
    · rw [ite_eq_right m0, ite_eq_right (by decide), ite_eq_right (by decide)]
      constructor
      · intro h; exact Or.inr ⟨m1, Or.inr ⟨m0, h⟩⟩
      · rintro (⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩)
        · exact absurd h m1
        · exact absurd h m0
        · exact h

/-! ## The formula of the edges -/

/-- The formula of the edges of the clause of a template at the cell `(x, y)` (the variables
`1` and `0`), between the codes `(p, q)` (the variables `5` and `4`) and `(c, d)` (the
variables `3` and `2`). -/
def hT : HTemplate → Fm 7 := templF (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)

/-- The formula of the edges of the clauses of a list of templates. -/
def hAny (L : List HTemplate) : Fm 7 := Fm.anyOf (L.map hT)

/-- The edges of the clauses between a cell and its western neighbor. -/
def hWestPiece : Fm 7 :=
  .and (inSF (.var 6) (nbXE .west (.var 1)) (nbYE .west (.var 0))) (hAny tWest)

/-- The edges of the clauses of a frame edge on the side `s`, with the templates `A` for the
color `1`, `B` for the color `0`, and `C` otherwise. -/
def hFramePiece (s : Side) (A B C : List HTemplate) : Fm 7 :=
  .and (outSF (.var 6) (nbXE s (.var 1)) (nbYE s (.var 0)))
    (frameIfF (.var 6) (.var 1) (.var 0) s (hAny A) (hAny B) (hAny C))

/-- The formula of the edges of the clauses of the cell `(x, y)`, with the length `n` of the
padded word (the variable `6`). -/
def horizCellF : Fm 7 :=
  .or (hAny tNS) (.or hWestPiece (.or (hFramePiece .west tNotNS [] tFalseN)
    (.or (hFramePiece .east tOr tNotNS tFalseN)
      (.or (hFramePiece .north tN1 tN0 tFalseN) (hFramePiece .south tS1 tS0 tFalseS)))))

/-- The formula of the edges of the formula in the horizontal edges of an instance, between
the codes `(p, q)` (the variables `3` and `2`) and `(c, d)` (the variables `1` and `0`), with
the length `n` of the padded word (the variable `4`). -/
def horizEdgeF : Fm 5 :=
  Fm.ex2 (.add (.var 4) (.const 1)) (.and (inSF (.var 6) (.var 1) (.var 0)) horizCellF)

theorem exists_mem_append {α : Type} {L₁ L₂ : List α} {P : α → Prop} :
    (∃ X ∈ L₁ ++ L₂, P X) ↔ (∃ X ∈ L₁, P X) ∨ ∃ X ∈ L₂, P X := by
  constructor
  · rintro ⟨X, hX, h⟩
    rcases List.mem_append.mp hX with hX | hX
    · exact Or.inl ⟨X, hX, h⟩
    · exact Or.inr ⟨X, hX, h⟩
  · rintro (⟨X, hX, h⟩ | ⟨X, hX, h⟩)
    · exact ⟨X, List.mem_append_left _ hX, h⟩
    · exact ⟨X, List.mem_append_right _ hX, h⟩

theorem exists_mem_ite {α : Type} {c : Prop} [Decidable c] {L₁ L₂ : List α} {P : α → Prop} :
    (∃ X ∈ (if c then L₁ else L₂), P X) ↔ (c ∧ ∃ X ∈ L₁, P X) ∨ (¬ c ∧ ∃ X ∈ L₂, P X) := by
  by_cases h : c
  · rw [ite_eq_left h]
    constructor
    · intro h'
      exact Or.inl ⟨h, h'⟩
    · rintro (⟨-, h'⟩ | ⟨h', -⟩)
      · exact h'
      · exact absurd h h'
  · rw [ite_eq_right h]
    constructor
    · intro h'
      exact Or.inr ⟨h, h'⟩
    · rintro (⟨h', -⟩ | ⟨-, h'⟩)
      · exact absurd h' h
      · exact h'

section Cell

variable {u w : Word} {n : Nat} {x y p q c d : Nat}

theorem hAny_iff (hx1 : 1 ≤ x) (L : List HTemplate) :
    (hAny L).eval w (extend y (extend x (extend d (extend c (extend q (extend p
        (fun _ => n))))))) ↔
      ∃ X ∈ L.map (·.inst ((x : Int), (y : Int))), EdgeAt (litOf p q) (litOf c d) X := by
  have hx : 1 ≤ (NumExpr.var 1 : NumExpr 7).eval
      (extend y (extend x (extend d (extend c (extend q (extend p (fun _ => n))))))) := hx1
  unfold hAny hT
  rw [eval_anyOf_templF w _ _ _ _ _ _ L _ hx]
  rfl

theorem hWestPiece_iff (hR : Reads u w n) (hc : wordCells u ((x : Int), (y : Int))) :
    hWestPiece.eval w (extend y (extend x (extend d (extend c (extend q (extend p
        (fun _ => n))))))) ↔
      ∃ X ∈ (if neighbor ((x : Int), (y : Int)) .west ∈ cellList u then
          tWest.map (·.inst ((x : Int), (y : Int))) else []),
        EdgeAt (litOf p q) (litOf c d) X := by
  obtain ⟨hx1, hy1⟩ := one_le_of_wordCells hc
  unfold hWestPiece
  rw [Fm.eval_and, hAny_iff hx1, exists_mem_ite, mem_cellList, eval_inSF]
  simp only [eval_nbXE, eval_nbYE, NumExpr.eval, extend_zero, extend_at_one, extend_at_two,
    extend_at_three, extend_at_four, extend_at_five, extend_at_six]
  rw [hR.cell_neighbor .west hx1 hy1]
  constructor
  · intro h; exact Or.inl h
  · rintro (h | ⟨-, X, hX, -⟩)
    · exact h
    · simp at hX

theorem hFramePiece_iff (hR : Reads u w n) (hc : wordCells u ((x : Int), (y : Int))) (s : Side)
    (A B C : List HTemplate) :
    (hFramePiece s A B C).eval w (extend y (extend x (extend d (extend c (extend q (extend p
        (fun _ => n))))))) ↔
      ∃ X ∈ (if neighbor ((x : Int), (y : Int)) s ∈ cellList u then [] else
          frameIf (markFrame u ((x : Int), (y : Int)) s) (A.map (·.inst ((x : Int), (y : Int))))
            (B.map (·.inst ((x : Int), (y : Int)))) (C.map (·.inst ((x : Int), (y : Int))))),
        EdgeAt (litOf p q) (litOf c d) X := by
  obtain ⟨hx1, hy1⟩ := one_le_of_wordCells hc
  unfold hFramePiece frameIfF
  rw [exists_mem_ite, exists_frameIf_markFrame, mem_cellList]
  simp only [Fm.eval_and, Fm.eval_or, hAny_iff hx1, eval_outSF, eval_markF, eval_notMarkF,
    eval_nbXE, eval_nbYE, NumExpr.eval, extend_zero, extend_at_one, extend_at_two,
    extend_at_three, extend_at_four, extend_at_five, extend_at_six, hR.mark]
  rw [hR.out_neighbor s hx1 hy1]
  constructor
  · intro h; exact Or.inr h
  · rintro (⟨-, X, hX, -⟩ | h)
    · simp at hX
    · exact h

/-- The edges of the clauses of a cell of the set, as a formula. -/
theorem horizCellF_iff (hR : Reads u w n) (hc : wordCells u ((x : Int), (y : Int))) :
    horizCellF.eval w (extend y (extend x (extend d (extend c (extend q (extend p
        (fun _ => n))))))) ↔
      ∃ X ∈ horizClauses (cellList u) (markFrame u) ((x : Int), (y : Int)),
        EdgeAt (litOf p q) (litOf c d) X := by
  obtain ⟨hx1, -⟩ := one_le_of_wordCells hc
  rw [horizClauses_eq]
  simp only [exists_mem_append]
  unfold horizCellF
  simp only [Fm.eval_or, hAny_iff hx1, hWestPiece_iff hR hc, hFramePiece_iff hR hc]
  simp only [or_assoc]

end Cell

/-- **The edges of the formula in the horizontal edges, as a formula.** -/
theorem horizEdgeF_iff {u w : Word} {n : Nat} (hR : Reads u w n) (p q c d : Nat) :
    horizEdgeF.eval w (extend d (extend c (extend q (extend p (fun _ => n))))) ↔
      TwoSat.Edge (horizFormula (cellList u) (markFrame u)) (litOf p q) (litOf c d) := by
  rw [edge_iff]
  unfold horizEdgeF horizFormula
  simp only [Fm.eval_ex2, Fm.eval_and, eval_inSF, NumExpr.eval, extend_zero, extend_at_one,
    extend_at_two, extend_at_three, extend_at_four, extend_at_five, extend_at_six]
  constructor
  · rintro ⟨x, -, y, -, hin, h⟩
    have hc := (hR.cell x y).mp hin
    obtain ⟨X, hX, he⟩ := (horizCellF_iff hR hc).mp h
    exact ⟨X, List.mem_flatMap.mpr ⟨_, mem_cellList.mpr hc, hX⟩, he⟩
  · rintro ⟨X, hX, he⟩
    obtain ⟨cl, hcl, hX⟩ := List.mem_flatMap.mp hX
    have hc := mem_cellList.mp hcl
    obtain ⟨x, y, rfl, -, -, hx, hy⟩ := exists_natCell hc
    have := hR.len
    exact ⟨x, by omega, y, by omega, (hR.cell x y).mpr hc, (horizCellF_iff hR hc).mpr ⟨X, hX, he⟩⟩

/-! ## The tiling problem is in P -/

/-- On a boundary edge of a word with a well-formed frame, the choice by the frame read from the
marks is the choice by the frame of the word. -/
theorem ite_frameIf_markFrame {u : Word} (hF : FrameOK u) {c : Cell} (hc : c ∈ cellList u)
    (s : Side) {α : Type} (A B C : List α) :
    (if neighbor c s ∈ cellList u then [] else frameIf (markFrame u c s) A B C) =
      (if neighbor c s ∈ cellList u then [] else frameIf (frameOfWord u c s) A B C) := by
  by_cases hn : neighbor c s ∈ cellList u
  · rw [ite_eq_left hn, ite_eq_left hn]
  · rw [ite_eq_right hn, ite_eq_right hn]
    have hcell := mem_cellList.mp hc
    have hn' : ¬ wordCells u (neighbor c s) := fun h => hn (mem_cellList.mpr h)
    have key := fun k => wordMarks_iff_frameOfWord hF hcell hn' k
    unfold frameIf markFrame
    by_cases m1 : wordMarks u c s 1
    · have e1 : frameOfWord u c s = 1 := ((key 1).mp m1).symm
      rw [ite_eq_left m1, ite_eq_left rfl, ite_eq_left e1]
    · have e1 : ¬ frameOfWord u c s = 1 := fun h => m1 ((key 1).mpr h.symm)
      rw [ite_eq_right m1, ite_eq_right e1]
      by_cases m0 : wordMarks u c s 0
      · have e0 : frameOfWord u c s = 0 := ((key 0).mp m0).symm
        rw [ite_eq_left m0, ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left e0]
      · have e0 : ¬ frameOfWord u c s = 0 := fun h => m0 ((key 0).mpr h.symm)
        rw [ite_eq_right m0, ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right e0]

/-- For a word with a well-formed frame, the formula of the frame read from the marks is the
formula of the frame of the word. -/
theorem horizFormula_markFrame {u : Word} (hF : FrameOK u) :
    horizFormula (cellList u) (markFrame u) = horizFormula (cellList u) (frameOfWord u) := by
  unfold horizFormula
  apply flatMap_congr_mem
  intro c hc
  unfold horizClauses
  rw [ite_frameIf_markFrame hF hc .west, ite_frameIf_markFrame hF hc .east,
    ite_frameIf_markFrame hF hc .north, ite_frameIf_markFrame hF hc .south]

/-- Every clause of a cell is an instance of a template. -/
theorem mem_horizClauses_inst {cells : List Cell} {frame : Cell → Side → Nat} {c : Cell}
    {X : ELit × ELit} (h : X ∈ horizClauses cells frame c) : ∃ t : HTemplate, X = t.inst c := by
  rw [horizClauses_eq] at h
  have hmap : ∀ (L : List HTemplate), X ∈ L.map (·.inst c) → ∃ t : HTemplate, X = t.inst c := by
    intro L hL
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hL
    exact ⟨t, rfl⟩
  have hfi : ∀ (f : Nat) (A B C : List HTemplate),
      X ∈ frameIf f (A.map (·.inst c)) (B.map (·.inst c)) (C.map (·.inst c)) →
        ∃ t : HTemplate, X = t.inst c := by
    intro f A B C hX
    rcases frameIf_mem hX with ⟨-, hX⟩ | ⟨-, -, hX⟩ | ⟨-, -, hX⟩ <;> exact hmap _ hX
  simp only [List.mem_append] at h
  rcases h with (((((h | h) | h) | h) | h) | h)
  · exact hmap _ h
  · split at h
    · exact hmap _ h
    · simp at h
  all_goals
    split at h
    · simp at h
    · exact hfi _ _ _ _ h

theorem vars_bound_horiz {u : Word} {frame : Cell → Side → Nat} {v : Cell × Bool}
    (h : v ∈ TwoSat.vars (horizFormula (cellList u) frame)) :
    0 ≤ v.1.1 ∧ v.1.1 ≤ u.length ∧ 0 ≤ v.1.2 ∧ v.1.2 ≤ u.length := by
  unfold TwoSat.vars at h
  obtain ⟨X, hX, hv⟩ := List.mem_flatMap.mp h
  obtain ⟨c, hc, hX⟩ := List.mem_flatMap.mp hX
  obtain ⟨⟨wa, sa, va, wb, sb, vb⟩, rfl⟩ := mem_horizClauses_inst hX
  have hb := wordCells_bound u c (mem_cellList.mp hc)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  unfold HTemplate.inst at hv
  rcases hv with rfl | rfl
  · cases wa <;> cases sa <;>
      simp only [hcell, Bool.false_eq_true, ite_false, ite_true] <;> omega
  · cases wb <;> cases sb <;>
      simp only [hcell, Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- **The tiling problem of the palette `0000`, `0001`, `0110`, `1100` is in P.** -/
theorem wangTiling_inP_palette_0_1_6_12 : InP (WangTiling (paletteTiles [0, 1, 6, 12])) := by
  have hsat : InP (fun u => TwoSat.Satisfiable (horizFormula (cellList u) (markFrame u))) :=
    inP_of_twoSat twoSatPad horizEdgeF (fun u => horizFormula (cellList u) (markFrame u))
      (fun u => by rw [length_pad]; simp only [twoSatPad, NumExpr.eval]; omega)
      (fun _ _ hv => vars_bound_horiz hv)
      (fun u _ hw p q c d _ _ _ _ => horizEdgeF_iff (reads_pad _ u hw) p q c d)
      (fun _ => Iff.rfl)
  refine InP.congr (InP.and regionTest_inP (InP.and inP_frameOK hsat)) (fun u => ?_)
  rw [wangTiling_iff]
  have hcells : (fun c => c ∈ cellList u) = wordCells u := funext fun c => propext mem_cellList
  have alg : FrameOK u → (TwoSat.Satisfiable (horizFormula (cellList u) (markFrame u)) ↔
      ∃ tile, IsWangTiling (paletteTiles [0, 1, 6, 12]) (wordCells u) (frameOfWord u) tile) := by
    intro hF
    rw [horizFormula_markFrame hF, satisfiable_horizFormula_iff, hcells]
  constructor
  · rintro ⟨hreg, hF, hs⟩
    exact ⟨hreg, hF, (alg hF).mp hs⟩
  · rintro ⟨hreg, hF, ht⟩
    exact ⟨hreg, hF, (alg hF).mpr ht⟩

end Tiling.Wang4
