module

public import Tiling.Wang4.Horiz13
public import Tiling.Wang4.HorizP
import Lean.Elab.Tactic.Omega

/-!
# The palette `0000`, `0001`, `0110`, `1101`: the tiling problem is in P

The clauses of the formula in the horizontal edges for the palette `{0, 1, 6, 13}` are
instances of clause templates (`horizClauses13_eq`), and the formula of the edges of the graph
of the implications is built from the same templates (`horizEdgeF13`, `horizEdgeF13_iff`).
With the 2-SAT stage this proves that **the tiling problem of the palette `{0, 1, 6, 13}` is in
P** (`wangTiling_inP_palette_0_1_6_13`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-- The templates of the clauses `¬s ∨ ¬nu` and `¬s ∨ ¬su` of a cell and its western
neighbor. -/
def tWest13 : List HTemplate :=
  [⟨false, true, false, true, false, false⟩, ⟨false, true, false, true, true, false⟩]

/-- The template of the clause `¬n ∨ su`. -/
def tNcSu : List HTemplate := [⟨false, false, false, true, true, true⟩]

/-- The template of the clause `nu ∨ su`. -/
def tNuSu : List HTemplate := [⟨true, false, true, true, true, true⟩]

/-- The clauses of a cell for the palette `{0, 1, 6, 13}`, written with templates. -/
theorem horizClauses13_eq (cells : List Cell) (frame : Cell → Side → Nat) (c : Cell) :
    horizClauses13 cells frame c =
      tNS.map (·.inst c) ++
      (if neighbor c .west ∈ cells then
        tWest13.map (·.inst c) ++
        (if neighbor c .north ∈ cells then
          (if neighbor (neighbor c .west) .north ∈ cells then tNcSu.map (·.inst c)
          else frameIf (frame (neighbor c .west) .north) (([] : List HTemplate).map (·.inst c))
            (tNcSu.map (·.inst c)) (([] : List HTemplate).map (·.inst c)))
        else frameIf (frame c .north) (tNuSu.map (·.inst c))
          (([] : List HTemplate).map (·.inst c)) (([] : List HTemplate).map (·.inst c)))
      else []) ++
      (if neighbor c .west ∈ cells then [] else
        frameIf (frame c .west) (tS0.map (·.inst c)) (tN0.map (·.inst c))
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

/-- The edges of the clauses between a cell and its western neighbor. -/
def hWestPiece13 : Fm 7 :=
  .and (inSF (.var 6) (nbXE .west (.var 1)) (nbYE .west (.var 0)))
    (.or (hAny tWest13)
      (.or (.and (inSF (.var 6) (nbXE .north (.var 1)) (nbYE .north (.var 0)))
            (.or (.and (inSF (.var 6) (nbXE .north (nbXE .west (.var 1)))
                    (nbYE .north (nbYE .west (.var 0)))) (hAny tNcSu))
              (.and (outSF (.var 6) (nbXE .north (nbXE .west (.var 1)))
                    (nbYE .north (nbYE .west (.var 0))))
                (frameIfF (.var 6) (nbXE .west (.var 1)) (nbYE .west (.var 0)) .north (hAny [])
                  (hAny tNcSu) (hAny [])))))
        (.and (outSF (.var 6) (nbXE .north (.var 1)) (nbYE .north (.var 0)))
          (frameIfF (.var 6) (.var 1) (.var 0) .north (hAny tNuSu) (hAny []) (hAny [])))))

/-- The formula of the edges of the clauses of the cell `(x, y)` for the palette
`{0, 1, 6, 13}`. -/
def horizCellF13 : Fm 7 :=
  .or (hAny tNS) (.or hWestPiece13 (.or (hFramePiece .west tS0 tN0 tFalseN)
    (.or (hFramePiece .east tOr tNotNS tFalseN)
      (.or (hFramePiece .north tN1 tN0 tFalseN) (hFramePiece .south tS1 tS0 tFalseS)))))

/-- The formula of the edges of the formula in the horizontal edges for the palette
`{0, 1, 6, 13}`. -/
def horizEdgeF13 : Fm 5 :=
  Fm.ex2 (.add (.var 4) (.const 1)) (.and (inSF (.var 6) (.var 1) (.var 0)) horizCellF13)

section Cell

variable {u w : Word} {n : Nat} {x y p q c d : Nat}

theorem hWestPiece13_iff (hR : Reads u w n) (hc : wordCells u ((x : Int), (y : Int))) :
    hWestPiece13.eval w (extend y (extend x (extend d (extend c (extend q (extend p
        (fun _ => n))))))) ↔
      ∃ X ∈ (if neighbor ((x : Int), (y : Int)) .west ∈ cellList u then
          tWest13.map (·.inst ((x : Int), (y : Int))) ++
          (if neighbor ((x : Int), (y : Int)) .north ∈ cellList u then
            (if neighbor (neighbor ((x : Int), (y : Int)) .west) .north ∈ cellList u then
              tNcSu.map (·.inst ((x : Int), (y : Int)))
            else frameIf (markFrame u (neighbor ((x : Int), (y : Int)) .west) .north)
              (([] : List HTemplate).map (·.inst ((x : Int), (y : Int))))
              (tNcSu.map (·.inst ((x : Int), (y : Int))))
              (([] : List HTemplate).map (·.inst ((x : Int), (y : Int)))))
          else frameIf (markFrame u ((x : Int), (y : Int)) .north)
            (tNuSu.map (·.inst ((x : Int), (y : Int))))
            (([] : List HTemplate).map (·.inst ((x : Int), (y : Int))))
            (([] : List HTemplate).map (·.inst ((x : Int), (y : Int)))))
        else []),
        EdgeAt (litOf p q) (litOf c d) X := by
  obtain ⟨hx1, hy1⟩ := one_le_of_wordCells hc
  rw [exists_mem_ite, mem_cellList]
  unfold hWestPiece13
  rw [Fm.eval_and, eval_inSF]
  simp only [eval_nbXE, eval_nbYE, NumExpr.eval, extend_zero, extend_at_one, extend_at_two,
    extend_at_three, extend_at_four, extend_at_five, extend_at_six]
  rw [hR.cell_neighbor .west hx1 hy1]
  by_cases hW : wordCells u (neighbor ((x : Int), (y : Int)) .west)
  · have hW' := hW
    rw [neighbor_natCast .west hx1 hy1] at hW'
    obtain ⟨hx2, -⟩ := one_le_of_wordCells hW'
    simp only [nbX] at hx2
    have hux : (neighbor ((x : Int), (y : Int)) .west) = (((x - 1 : Nat) : Int), ((y : Nat) : Int)) :=
      neighbor_natCast .west hx1 hy1
    have hun : neighbor (neighbor ((x : Int), (y : Int)) .west) .north =
        (((x - 1 : Nat) : Int), ((y - 1 : Nat) : Int)) := by
      rw [hux, neighbor_natCast .north hx2 hy1]
      rfl
    unfold frameIfF
    simp only [Fm.eval_or, Fm.eval_and, hAny_iff hx1, eval_inSF, eval_outSF, eval_markF,
      eval_notMarkF, eval_nbXE, eval_nbYE, NumExpr.eval, extend_zero, extend_at_one,
      extend_at_two, extend_at_three, extend_at_four, extend_at_five, extend_at_six, hR.mark,
      exists_mem_append, exists_mem_ite, exists_frameIf_markFrame, mem_cellList]
    have hW'' : wordCells u (((x - 1 : Nat) : Int), ((y : Nat) : Int)) := by
      rw [← hux]; exact hW
    rw [hR.cell_neighbor .north hx1 hy1, hR.out_neighbor .north hx1 hy1, hun, hux]
    simp only [nbX, nbY, hR.cell, outSW_iff_not]
    constructor
    · intro h
      exact Or.inl ⟨hW'', h.2⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact ⟨hW'', h⟩
      · exact absurd hW'' h
  · constructor
    · rintro ⟨h, -⟩
      exact absurd h hW
    · rintro (⟨h, -⟩ | ⟨-, X, hX, -⟩)
      · exact absurd h hW
      · simp at hX

/-- The edges of the clauses of a cell of the set, as a formula. -/
theorem horizCellF13_iff (hR : Reads u w n) (hc : wordCells u ((x : Int), (y : Int))) :
    horizCellF13.eval w (extend y (extend x (extend d (extend c (extend q (extend p
        (fun _ => n))))))) ↔
      ∃ X ∈ horizClauses13 (cellList u) (markFrame u) ((x : Int), (y : Int)),
        EdgeAt (litOf p q) (litOf c d) X := by
  obtain ⟨hx1, -⟩ := one_le_of_wordCells hc
  rw [horizClauses13_eq]
  simp only [exists_mem_append]
  unfold horizCellF13
  simp only [Fm.eval_or, hAny_iff hx1, hWestPiece13_iff hR hc, hFramePiece_iff hR hc]
  simp only [or_assoc]

end Cell

/-- **The edges of the formula in the horizontal edges, as a formula.** -/
theorem horizEdgeF13_iff {u w : Word} {n : Nat} (hR : Reads u w n) (p q c d : Nat) :
    horizEdgeF13.eval w (extend d (extend c (extend q (extend p (fun _ => n))))) ↔
      TwoSat.Edge (horizFormula13 (cellList u) (markFrame u)) (litOf p q) (litOf c d) := by
  rw [edge_iff]
  unfold horizEdgeF13 horizFormula13
  simp only [Fm.eval_ex2, Fm.eval_and, eval_inSF, NumExpr.eval, extend_zero, extend_at_one,
    extend_at_two, extend_at_three, extend_at_four, extend_at_five, extend_at_six]
  constructor
  · rintro ⟨x, -, y, -, hin, h⟩
    have hc := (hR.cell x y).mp hin
    obtain ⟨X, hX, he⟩ := (horizCellF13_iff hR hc).mp h
    exact ⟨X, List.mem_flatMap.mpr ⟨_, mem_cellList.mpr hc, hX⟩, he⟩
  · rintro ⟨X, hX, he⟩
    obtain ⟨cl, hcl, hX⟩ := List.mem_flatMap.mp hX
    have hc := mem_cellList.mp hcl
    obtain ⟨x, y, rfl, -, -, hx, hy⟩ := exists_natCell hc
    have := hR.len
    exact ⟨x, by omega, y, by omega, (hR.cell x y).mpr hc,
      (horizCellF13_iff hR hc).mpr ⟨X, hX, he⟩⟩

/-! ## The tiling problem is in P -/

/-- On a boundary edge of a word with a well-formed frame, the choice by the frame read from
the marks is the choice by the frame of the word (without a guard on the edge). -/
theorem frameIf_markFrame_eq {u : Word} (hF : FrameOK u) {c : Cell} (hc : wordCells u c)
    {s : Side} (hn : ¬ wordCells u (neighbor c s)) {α : Type} (A B C : List α) :
    frameIf (markFrame u c s) A B C = frameIf (frameOfWord u c s) A B C := by
  have key := fun k => wordMarks_iff_frameOfWord hF hc hn k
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
theorem horizFormula13_markFrame {u : Word} (hF : FrameOK u) :
    horizFormula13 (cellList u) (markFrame u) = horizFormula13 (cellList u) (frameOfWord u) := by
  unfold horizFormula13
  apply flatMap_congr_mem
  intro c hc
  unfold horizClauses13
  rw [ite_frameIf_markFrame hF hc .west, ite_frameIf_markFrame hF hc .east,
    ite_frameIf_markFrame hF hc .north, ite_frameIf_markFrame hF hc .south]
  -- the clauses between the cell and its western neighbor
  by_cases hw : neighbor c .west ∈ cellList u
  · by_cases hn : neighbor c .north ∈ cellList u
    · by_cases hu : neighbor (neighbor c .west) .north ∈ cellList u
      · simp only [hw, hn, hu, ite_true]
      · simp only [hw, hn, hu, ite_true, ite_false]
        rw [frameIf_markFrame_eq hF (mem_cellList.mp hw) (fun h => hu (mem_cellList.mpr h))]
    · simp only [hw, hn, ite_true, ite_false]
      rw [frameIf_markFrame_eq hF (mem_cellList.mp hc) (fun h => hn (mem_cellList.mpr h))]
  · simp only [hw, ite_false]

/-- Every clause of a cell is an instance of a template. -/
theorem mem_horizClauses13_inst {cells : List Cell} {frame : Cell → Side → Nat} {c : Cell}
    {X : ELit × ELit} (h : X ∈ horizClauses13 cells frame c) :
    ∃ t : HTemplate, X = t.inst c := by
  rw [horizClauses13_eq] at h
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
    · rcases List.mem_append.mp h with h | h
      · exact hmap _ h
      · split at h
        · split at h
          · exact hmap _ h
          · exact hfi _ _ _ _ h
        · exact hfi _ _ _ _ h
    · simp at h
  all_goals
    split at h
    · simp at h
    · exact hfi _ _ _ _ h

theorem vars_bound_horiz13 {u : Word} {frame : Cell → Side → Nat} {v : Cell × Bool}
    (h : v ∈ TwoSat.vars (horizFormula13 (cellList u) frame)) :
    0 ≤ v.1.1 ∧ v.1.1 ≤ u.length ∧ 0 ≤ v.1.2 ∧ v.1.2 ≤ u.length := by
  unfold TwoSat.vars at h
  obtain ⟨X, hX, hv⟩ := List.mem_flatMap.mp h
  obtain ⟨c, hc, hX⟩ := List.mem_flatMap.mp hX
  obtain ⟨⟨wa, sa, va, wb, sb, vb⟩, rfl⟩ := mem_horizClauses13_inst hX
  have hb := wordCells_bound u c (mem_cellList.mp hc)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  unfold HTemplate.inst at hv
  rcases hv with rfl | rfl
  · cases wa <;> cases sa <;>
      simp only [hcell, Bool.false_eq_true, ite_false, ite_true] <;> omega
  · cases wb <;> cases sb <;>
      simp only [hcell, Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- **The tiling problem of the palette `0000`, `0001`, `0110`, `1101` is in P.** -/
theorem wangTiling_inP_palette_0_1_6_13 : InP (WangTiling (paletteTiles [0, 1, 6, 13])) := by
  have hsat : InP (fun u => TwoSat.Satisfiable (horizFormula13 (cellList u) (markFrame u))) :=
    inP_of_twoSat twoSatPad horizEdgeF13 (fun u => horizFormula13 (cellList u) (markFrame u))
      (fun u => by rw [length_pad]; simp only [twoSatPad, NumExpr.eval]; omega)
      (fun _ _ hv => vars_bound_horiz13 hv)
      (fun u _ hw p q c d _ _ _ _ => horizEdgeF13_iff (reads_pad _ u hw) p q c d)
      (fun _ => Iff.rfl)
  refine InP.congr (InP.and regionTest_inP (InP.and inP_frameOK hsat)) (fun u => ?_)
  rw [wangTiling_iff]
  have hcells : (fun c => c ∈ cellList u) = wordCells u := funext fun c => propext mem_cellList
  have alg : FrameOK u → (TwoSat.Satisfiable (horizFormula13 (cellList u) (markFrame u)) ↔
      ∃ tile, IsWangTiling (paletteTiles [0, 1, 6, 13]) (wordCells u) (frameOfWord u) tile) := by
    intro hF
    rw [horizFormula13_markFrame hF, satisfiable_horizFormula13_iff, hcells]
  constructor
  · rintro ⟨hreg, hF, hs⟩
    exact ⟨hreg, hF, (alg hF).mp hs⟩
  · rintro ⟨hreg, hF, ht⟩
    exact ⟨hreg, hF, (alg hF).mpr ht⟩

end Tiling.Wang4
