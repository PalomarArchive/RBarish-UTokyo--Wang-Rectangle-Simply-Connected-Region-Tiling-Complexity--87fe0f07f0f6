module

public import Tiling.Wang4.HtRowsP
import Lean.Elab.Tactic.Omega

/-!
# The palette `{1, 2, 4, 9}` is in P

The test at a cell (`rowOkF`), the reduction of the yes-instances to the stage of the
propagation of upper bounds for the system of the heights (`row_check_iff`), and the theorem
**`wangTiling_inP_palette_1_2_4_9`**.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo Tiling.Poly Complexity Complexity.StackTableauEmitter

/-- The test at a cell `(x, y)` (the variables `1` and `0`, with the guard `n` in the variable
`2`): its boundary edges have the frame colors `0` and `1`; if it is forced, its other
boundary sides have the frame color `0`; and if it is free, the stage has no fact `(v, 0)` at
its two cuts. -/
def rowOkF : Fm 3 :=
  .and (Fm.allOf (allSides.map fun d =>
      .or (inSF (.var 2) (nbXE d (.var 1)) (nbYE d (.var 0)))
        (.or (markF (.var 2) (.var 1) (.var 0) d (.const 0))
          (markF (.var 2) (.var 1) (.var 0) d (.const 1)))))
    (.and (.or (inSF (.var 2) (.var 1) (.add (.var 0) (.const 1)))
        (.or (notMarkF (.var 2) (.var 1) (.var 0) .south (.const 1))
          (Fm.allOf ([Side.north, .east, .west].map fun d =>
            .or (inSF (.var 2) (nbXE d (.var 1)) (nbYE d (.var 0)))
              (markF (.var 2) (.var 1) (.var 0) d (.const 0))))))
      (.or (notFreeF (.var 2) (.var 1) (.var 0))
        (.and (noFactF (.var 2) (.sub (.var 1) (.const 1)) (.var 0) (.const 0))
          (noFactF (.var 2) (.var 1) (.var 0) (.const 0)))))

section

variable {u W : Word} {n : Nat}

theorem eval_rowOkF (hR : Reads u W n) (hF : FrameOK u) {x y : Nat}
    (hc : wordCells u ((x : Int), (y : Int))) :
    rowOkF.eval W (extend y (extend x (fun _ => n))) ↔
      FrameBin (wordCells u) (frameOfWord u) ((x : Int), (y : Int)) ∧
      (Forced (wordCells u) (frameOfWord u) ((x : Int), (y : Int)) → ∀ d, d ≠ .south →
        ¬ wordCells u (neighbor ((x : Int), (y : Int)) d) →
        frameOfWord u ((x : Int), (y : Int)) d = 0) ∧
      (FreeN (wordCells u) (frameOfWord u) x y →
        ¬ CBit W n (x - 1) y 0 0 ∧ ¬ CBit W n x y 0 0) := by
  obtain ⟨h1, h2⟩ := one_le_of_wordCells hc
  have hfr := eval_notFreeF hR hF (m := 3) (.var 2) (.var 1) (.var 0)
    (extend y (extend x (fun _ => n))) rfl
  simp only [NumExpr.eval, extend_zero, extend_at_one] at hfr
  rw [rowOkF, Fm.eval_and, eval_allOf_sides]
  simp only [Fm.eval_or, Fm.eval_and, eval_inSF, eval_nbXE, eval_nbYE, eval_markF,
    eval_notMarkF, Fm.eval_allOf, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, eval_noFactF, NumExpr.eval, extend_zero, extend_at_one,
    extend_at_two]
  rw [hfr]
  refine and_congr ?_ (and_congr ?_ ?_)
  · apply forall_congr'
    intro d
    rw [hR.cell_neighbor d h1 h2, hR.mark, hR.mark]
    constructor
    · rintro (h | h | h) hn
      · exact absurd h hn
      · rw [← (wordMarks_iff_frameOfWord hF hc hn 0).mp h]
        omega
      · rw [← (wordMarks_iff_frameOfWord hF hc hn 1).mp h]
        exact Nat.le_refl 1
    · intro h
      by_cases hn : wordCells u (neighbor ((x : Int), (y : Int)) d)
      · exact Or.inl hn
      · have hb := h hn
        by_cases h0 : frameOfWord u ((x : Int), (y : Int)) d = 0
        · exact Or.inr (Or.inl ((wordMarks_iff_frameOfWord hF hc hn 0).mpr h0.symm))
        · exact Or.inr (Or.inr ((wordMarks_iff_frameOfWord hF hc hn 1).mpr (by omega)))
  · have hsouth : ¬ wordCells u (neighbor ((x : Int), (y : Int)) .south) ↔
        ¬ wordCells u ((x : Int), (y : Int) + 1) := by
      simp only [neighbor]
    have hcellS : InSW W n x (y + 1) ↔ wordCells u ((x : Int), (y : Int) + 1) := by
      rw [hR.cell, cast_succ_pair]
    rw [hcellS, hR.mark]
    have hside : ∀ d, d ≠ .south →
        ((InSW W n (nbX d x) (nbY d y) ∨ MarkW W n x y d 0) ↔
          (¬ wordCells u (neighbor ((x : Int), (y : Int)) d) →
            frameOfWord u ((x : Int), (y : Int)) d = 0)) := by
      intro d _
      rw [hR.cell_neighbor d h1 h2, hR.mark]
      constructor
      · rintro (h | h) hn
        · exact absurd h hn
        · exact ((wordMarks_iff_frameOfWord hF hc hn 0).mp h).symm
      · intro h
        by_cases hn : wordCells u (neighbor ((x : Int), (y : Int)) d)
        · exact Or.inl hn
        · exact Or.inr ((wordMarks_iff_frameOfWord hF hc hn 0).mpr (h hn).symm)
    constructor
    · rintro (h | h | h) hfo d hd hn
      · exact absurd h hfo.2.1
      · have := (wordMarks_iff_frameOfWord hF hc (hsouth.mpr hfo.2.1) 1).mpr hfo.2.2.symm
        exact absurd this h
      · have hmem : d ∈ [Side.north, .east, .west] := by
          cases d
          · simp
          · simp
          · exact absurd rfl hd
          · simp
        exact (hside d hd).mp (h d hmem) hn
    · intro h
      by_cases hs : wordCells u ((x : Int), (y : Int) + 1)
      · exact Or.inl hs
      · by_cases hm : wordMarks u ((x : Int), (y : Int)) .south 1
        · have hfo : Forced (wordCells u) (frameOfWord u) ((x : Int), (y : Int)) :=
            ⟨hc, hs, ((wordMarks_iff_frameOfWord hF hc (hsouth.mpr hs) 1).mp hm).symm⟩
          refine Or.inr (Or.inr fun d hd => ?_)
          have hds : d ≠ .south := by
            intro h'
            subst h'
            simp at hd
          exact (hside d hds).mpr (h hfo d hds)
        · exact Or.inr (Or.inl hm)
  · constructor
    · rintro (h | h) hf
      · exact absurd hf h
      · exact h
    · intro h
      by_cases hf : FreeN (wordCells u) (frameOfWord u) x y
      · exact Or.inr (h hf)
      · exact Or.inl hf

end

/-- The rule of the stage for the palette `{1, 2, 4, 9}`. -/
def rowBody : Fm 5 := solveBody (rowRuleF (.var 4) (.var 3) (.var 2) (.var 1))

theorem rowSolve_iff (u : Word) (hF : FrameOK u)
    (hbin : ∀ c, wordCells u c → FrameBin (wordCells u) (frameOfWord u) c) :
    (∃ G : Nat × Nat → Nat, (∀ p, G p < (pad potPad u).length) ∧
      ∀ c, rowCons (wordCells u) (frameOfWord u) c → c.Holds G) ↔
    ∀ p, rowVar (wordCells u) (frameOfWord u) p →
      ¬ CBit (relWordM potPad rowBody u) (pad potPad u).length p.1 p.2 0 0 := by
  have hlen := length_pad_potPad u
  have hpos : ∀ c, wordCells u c → 1 ≤ c.1 ∧ 1 ≤ c.2 := fun c hc => by
    have := wordCells_bound u c hc
    omega
  have hev : ∀ W, Reads u W (pad potPad u).length → ∀ x y w,
      w ≤ (pad potPad u).length →
      ((rowRuleF (.var 4) (.var 3) (.var 2) (.var 1)).eval W
        (solveEnv (pad potPad u).length x y w 0) ↔
        RuleStep (rowCons (wordCells u) (frameOfWord u))
          (FactW W (pad potPad u).length) (x, y) w) := by
    intro W hR x y w hw
    rw [ruleStep_rowCons_iff hpos]
    exact eval_rowRuleF hR hF hbin _ _ _ _ _ rfl hw
  refine solve_iff (rowRuleF (.var 4) (.var 3) (.var 2) (.var 1)) (pad potPad u)
    (rowCons (wordCells u) (frameOfWord u)) (by omega) (rowVar (wordCells u) (frameOfWord u))
    ?_ ?_ ?_ ?_
  · rintro p ⟨X, Y, hf, rfl | rfl⟩ <;> have := freeN_lt hf <;> simp only <;> omega
  · intro c hc p hp
    cases c with
    | step a b q =>
      obtain ⟨X, Y, hf, rfl, rfl, rfl⟩ := hc
      rcases hp with rfl | rfl
      · exact ⟨X, Y, hf, Or.inl rfl⟩
      · exact ⟨X, Y, hf, Or.inr rfl⟩
    | par v b =>
      obtain ⟨X, Y, hf, ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, -, rfl, -⟩⟩ := hc <;> subst hp
      · exact ⟨X, Y, hf, Or.inl rfl⟩
      · exact ⟨X, Y, hf, Or.inr rfl⟩
      · exact ⟨X, Y, hf, Or.inl rfl⟩
    | diff a b k =>
      obtain ⟨X, Y, hf, ⟨-, rfl, rfl, -⟩ | ⟨hf', rfl, rfl, -⟩⟩ := hc
      · rcases hp with rfl | rfl
        · exact ⟨X, Y, hf, Or.inr rfl⟩
        · exact ⟨X, Y, hf, Or.inl rfl⟩
      · rcases hp with rfl | rfl
        · exact ⟨X, Y + 1, hf', Or.inr rfl⟩
        · exact ⟨X, Y, hf, Or.inl rfl⟩
    | maxle a b z =>
      obtain ⟨X, Y, hf, hf', rfl, rfl, rfl⟩ := hc
      rcases hp with rfl | rfl | rfl
      · exact ⟨X, Y, hf, Or.inr rfl⟩
      · exact ⟨X, Y, hf, Or.inl rfl⟩
      · exact ⟨X, Y + 1, hf', Or.inl rfl⟩
  · intro W hW x y w _ _ hw h
    exact (hev W (reads_pad potPad u hW.extends) x y w hw).mp h
  · intro x y w _ hw h
    exact (hev _ (reads_relWordM potPad _ u) x y w hw).mpr h

/-- **The test of the algorithm.** For a region with a well-formed frame, every cell passes
the test `rowOkF` on the stage exactly if the region has a tiling by `{1, 2, 4, 9}`. -/
theorem row_check_iff {u : Word} (hreg : IsRegion (wordCells u)) (hF : FrameOK u) :
    (∀ x y : Nat, x ≤ (pad potPad u).length → y ≤ (pad potPad u).length →
      InSW (relWordM potPad rowBody u) (pad potPad u).length x y →
      rowOkF.eval (relWordM potPad rowBody u)
        (extend y (extend x (fun _ => (pad potPad u).length)))) ↔
    ∃ tile, IsWangTiling (paletteTiles [1, 2, 4, 9]) (wordCells u) (frameOfWord u) tile := by
  have hR := reads_relWordM potPad rowBody u
  have hlen := length_pad_potPad u
  have hpos : ∀ c, wordCells u c → 1 ≤ c.1 ∧ 1 ≤ c.2 := fun c hc => by
    have := wordCells_bound u c hc
    omega
  -- the test, cell by cell
  have htest : (∀ x y : Nat, x ≤ (pad potPad u).length → y ≤ (pad potPad u).length →
      InSW (relWordM potPad rowBody u) (pad potPad u).length x y →
      rowOkF.eval (relWordM potPad rowBody u)
        (extend y (extend x (fun _ => (pad potPad u).length)))) ↔
      (∀ c, wordCells u c → FrameBin (wordCells u) (frameOfWord u) c) ∧
      ForcedOK (wordCells u) (frameOfWord u) ∧
      ∀ p, rowVar (wordCells u) (frameOfWord u) p →
        ¬ CBit (relWordM potPad rowBody u) (pad potPad u).length p.1 p.2 0 0 := by
    constructor
    · intro h
      have hcell : ∀ x y : Nat, wordCells u ((x : Int), (y : Int)) →
          FrameBin (wordCells u) (frameOfWord u) ((x : Int), (y : Int)) ∧
          (Forced (wordCells u) (frameOfWord u) ((x : Int), (y : Int)) → ∀ d, d ≠ .south →
            ¬ wordCells u (neighbor ((x : Int), (y : Int)) d) →
            frameOfWord u ((x : Int), (y : Int)) d = 0) ∧
          (FreeN (wordCells u) (frameOfWord u) x y →
            ¬ CBit (relWordM potPad rowBody u) (pad potPad u).length (x - 1) y 0 0 ∧
            ¬ CBit (relWordM potPad rowBody u) (pad potPad u).length x y 0 0) := by
        intro x y hc
        have hb := wordCells_bound u _ hc
        simp only at hb
        exact (eval_rowOkF hR hF hc).mp (h x y (by omega) (by omega) ((hR.cell x y).mpr hc))
      refine ⟨fun c hc => ?_, fun c hfo d hd hn => ?_, ?_⟩
      · obtain ⟨x, y, rfl, -, -, -, -⟩ := exists_natCell hc
        exact (hcell x y hc).1
      · obtain ⟨x, y, rfl, -, -, -, -⟩ := exists_natCell hfo.1
        exact (hcell x y hfo.1).2.1 hfo d hd hn
      · rintro p ⟨X, Y, hf, rfl | rfl⟩
        · exact ((hcell X Y hf.1).2.2 hf).1
        · exact ((hcell X Y hf.1).2.2 hf).2
    · rintro ⟨h1, h2, h3⟩ x y _ _ hin
      have hc := (hR.cell x y).mp hin
      exact (eval_rowOkF hR hF hc).mpr ⟨h1 _ hc, fun hfo d hd hn => h2 _ hfo d hd hn,
        fun hf => ⟨h3 _ ⟨x, y, hf, Or.inl rfl⟩, h3 _ ⟨x, y, hf, Or.inr rfl⟩⟩⟩
  rw [htest]
  -- the frame of the free cells
  have hfree_bin : (∀ c, wordCells u c → FrameBin (wordCells u) (frameOfWord u) c) →
      ∀ c, Free (wordCells u) (frameOfWord u) c →
        FrameBin (Free (wordCells u) (frameOfWord u)) (freeFrame (wordCells u) (frameOfWord u)) c
      := by
    intro hb c hc d hn
    by_cases hfo : Forced (wordCells u) (frameOfWord u) (neighbor c d)
    · rw [freeFrame_of_forced hfo]; omega
    · rw [freeFrame_of_not_forced hfo]
      exact hb c hc.1 d (fun h => hn ⟨h, hfo⟩)
  have hfree_south : (∀ c, wordCells u c → FrameBin (wordCells u) (frameOfWord u) c) →
      ∀ c, Free (wordCells u) (frameOfWord u) c →
        ¬ Free (wordCells u) (frameOfWord u) (c.1, c.2 + 1) →
        freeFrame (wordCells u) (frameOfWord u) c .south = 0 := by
    intro hb c hc hn
    by_cases hfo : Forced (wordCells u) (frameOfWord u) (neighbor c .south)
    · rw [freeFrame_of_forced hfo]
    · rw [freeFrame_of_not_forced hfo]
      have hns : ¬ wordCells u (c.1, c.2 + 1) := fun h => hn ⟨h, by
        simp only [neighbor] at hfo; exact hfo⟩
      have h1 := hb c hc.1 .south (by simp only [neighbor]; exact hns)
      have h2 : frameOfWord u c .south ≠ 1 := fun h => hc.2 ⟨hc.1, hns, h⟩
      omega
  constructor
  · -- a solution of the system gives a tiling
    rintro ⟨hb, hok, hfacts⟩
    obtain ⟨G, -, hG⟩ := (rowSolve_iff u hF hb).mpr hfacts
    have hrow := (rowCons_holds_iff hpos G).mp hG
    have ht := isWangTiling_of_rowOK (hfree_bin hb) (hfree_south hb) hrow
    exact exists_tiling_iff_free.mpr ⟨hok, _, ht⟩
  · -- a tiling gives a solution of the system
    rintro ⟨tile, ht⟩
    have hb : ∀ c, wordCells u c → FrameBin (wordCells u) (frameOfWord u) c := by
      intro c hc d hn
      rw [← tiling_frame ht hc d hn]
      obtain ⟨b1, b2, b3, b4, -⟩ := tile_facts ht hc
      cases d <;> simp only [WangTile.color] <;> omega
    obtain ⟨hok, tile', ht'⟩ := exists_tiling_iff_free.mp ⟨tile, ht⟩
    refine ⟨hb, hok, (rowSolve_iff u hF hb).mp ?_⟩
    obtain ⟨g, hg, hgb⟩ := exists_rowOK_free hreg (cellList u) (fun c => mem_cellList.symm) ht'
    have hL := length_cellList_le u
    refine ⟨fun p => min (g ((p.1 : Int), (p.2 : Int))).toNat ((pad potPad u).length - 1),
      fun p => Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega), ?_⟩
    rw [rowCons_holds_iff hpos]
    intro c hc
    have hc1 := hpos c hc.1
    have hLc : ((cellList u).length : Int) ≤ (u.length : Int) * u.length := by exact_mod_cast hL
    have hval : ∀ v : Cell, 0 ≤ v.1 → 0 ≤ v.2 → 0 ≤ g v → g v ≤ 2 * (cellList u).length + 3 →
        liftG (fun p => min (g ((p.1 : Int), (p.2 : Int))).toNat
          ((pad potPad u).length - 1)) v = g v := by
      intro v h1 h2 h3 h4
      obtain ⟨v1, v2⟩ := v
      simp only at h1 h2 h3 h4
      simp only [liftG]
      rw [show ((v1.toNat : Nat) : Int) = v1 by omega, show ((v2.toNat : Nat) : Int) = v2 by omega]
      omega
    refine rowCellOK_congr ?_ ?_ (fun hb' => ?_) (hg c hc)
    · have := hgb c hc
      exact (hval _ (by simp only; omega) (by simp only; omega) this.1 this.2.1).symm
    · have := hgb c hc
      exact (hval _ (by omega) (by omega) this.2.2.1 this.2.2.2).symm
    · have := hgb _ hb'
      simp only at this
      exact ⟨(hval _ (by simp only; omega) (by simp only; omega) this.1 this.2.1).symm,
        (hval _ (by simp only; omega) (by simp only; omega) this.2.2.1 this.2.2.2).symm⟩

/-- **The palette `{1, 2, 4, 9}` is in P.** -/
theorem wangTiling_inP_palette_1_2_4_9 : InP (WangTiling (paletteTiles [1, 2, 4, 9])) := by
  have hcheck := inP_of_cellCheckM potPad rowBody rowOkF
    (P := fun u => ∀ x y : Nat, x ≤ (pad potPad u).length → y ≤ (pad potPad u).length →
      InSW (relWordM potPad rowBody u) (pad potPad u).length x y →
      rowOkF.eval (relWordM potPad rowBody u)
        (extend y (extend x (fun _ => (pad potPad u).length)))) (fun _ => Iff.rfl)
  refine InP.congr (InP.and regionTest_inP (InP.and inP_frameOK hcheck)) (fun u => ?_)
  rw [wangTiling_iff]
  constructor
  · rintro ⟨hreg, hF, hc⟩
    exact ⟨hreg, hF, (row_check_iff hreg hF).mp hc⟩
  · rintro ⟨hreg, hF, ht⟩
    exact ⟨hreg, hF, (row_check_iff hreg hF).mpr ht⟩

end Tiling.Wang4
