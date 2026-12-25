module

public import Tiling.Wang4.MsgAutComplete
public import Tiling.Wang4.Palette
import Lean.Elab.Tactic.Omega

/-!
# Messages as layered automata: the tiling problem is in P

The facts of the algorithm of message automata are computed by one stage of the rule
`autBody` behind the input padded to the length `16 |u| + 16` (`relWordE`), and the test on
every cell (`autOk`) checks that the boundary edges of the cell carry the colors `0` or `1`
and that a row that starts at the cell is accepted. The test on every cell of a word with a
padding given by a numeric expression is in P (`inP_of_cellCheckE`), and a word is a
yes-instance exactly if its set of cells is a region, its frame is well formed, and every cell
passes the test (`aut_check_iff`, `exists_tiling_iff_acceptA`).

Hence, **for a list of binary tiles in which every tile with the color `0` on the west side
has the color `0` on its other sides, the tiling problem is in P** (`wangTiling_inP_of_P0`).

**The palette {0, 1, 7, 13}.** The four binary tiles with the codes `0`, `1`, `7` and `13` (the
words `0000`, `0001`, `0111` and `1101` of the colors on the north, east, south and west side)
satisfy these hypotheses: the only tile with the color `0` on its west side has the color `0`
on all sides. In a row of tiles the cells with the color `1` on their east side form a prefix
of the row, so all states of a message after a column with horizontal color `0` are merged
into one, and the messages are layered automata with polynomially many states
(`wangTiling_inP_palette_0_1_7_13`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## A condition on every cell, after a stage behind a padded input -/

/-- The word `u`, padded with `M |u|` zeros, followed by the bitmap of the relation that is
the closure of the rule `body`. -/
def relWordE (M : NumExpr 1) (body : Fm 5) (u : Word) : Word := relStage body (pad M u)

theorem polyTime_relWordE (M : NumExpr 1) (body : Fm 5) : PolyTime (relWordE M body) := by
  have h : PolyTime (fun u => relStage body (pad M u)) :=
    polyTime_comp (polyTime_relStage body) (polyTime_pad _)
  exact h

/-- The word of a stage reads the input. -/
theorem reads_relWordE (M : NumExpr 1) (body : Fm 5) (u : Word) :
    Reads u (relWordE M body u) (pad M u).length :=
  reads_pad _ u (staged_relStage body _).extends

/-- **A condition on every cell is decided in polynomial time**, for a stage behind the input
padded with `M |u|` zeros. -/
theorem inP_of_cellCheckE (M : NumExpr 1) (body : Fm 5) (ok : Fm 3) {P : Word → Prop}
    (hP : ∀ u, P u ↔ ∀ x y : Nat, x ≤ (pad M u).length →
      y ≤ (pad M u).length → InSW (relWordE M body u) (pad M u).length x y →
      ok.eval (relWordE M body u) (extend y (extend x (fun _ => (pad M u).length)))) :
    InP P := by
  have hL : InP (fun w : Word => ∀ j, j < w.length →
      (cellCheckF ok).eval w (extend j (fun _ => w.length))) :=
    inP_of_forall_formula (.var 0) (cellCheckF ok) (fun _ => Iff.rfl)
  refine InP.congr (InP.comp hL (polyTime_relWordE M body)) (fun u => ?_)
  rw [hP u]
  generalize hv : pad M u = v
  have hw : relWordE M body u = relStage body v := by rw [← hv]; rfl
  rw [hw]
  generalize hn : v.length = n
  have hlen : (relStage body v).length = n + quadsM.eval (fun _ => n) := by
    rw [length_relStage, hn]; rfl
  have hq := le_quads n
  have key : ∀ j, (cellCheckF ok).eval (relStage body v)
      (extend j (fun _ => (relStage body v).length)) ↔
      ((n + 1) * (n + 1) ≤ j ∨ ∃ x, x < n + 1 ∧ ∃ y, y < n + 1 ∧ j = idx2 (n + 1) x y ∧
        (OutSW (relStage body v) n x y ∨
          ok.eval (relStage body v) (extend y (extend x (fun _ => n))))) := by
    intro j
    unfold cellCheckF
    rw [Fm.eval_exLen monoSize_quadsM _ _ _ _
      (by simp only [NumExpr.eval, extend_at_one]; exact hlen)]
    simp only [Fm.eval_or, Fm.eval_le, Fm.eval_ex2, Fm.eval_and, Fm.eval_eq, eval_idx2E,
      eval_outSF, Fm.eval_rename, extend_okRen, NumExpr.eval, extend_zero, extend_at_one,
      extend_at_two, extend_at_three]
  constructor
  · intro h x y hx hy hin
    have hj : idx2 (n + 1) x y < (n + 1) * (n + 1) := idx2_lt (by omega) (by omega)
    have hj' : idx2 (n + 1) x y < (relStage body v).length := by
      rw [hlen]
      show _ < n + quads n
      omega
    have := (key _).mp (h _ hj')
    rcases this with h1 | ⟨x', hx', y', hy', he, h2⟩
    · omega
    · obtain ⟨rfl, rfl⟩ := idx2_inj (W := n + 1) (a := x) (b := y) (a' := x') (b' := y')
        (by omega) hy' he
      rcases h2 with h2 | h2
      · exact absurd hin ((outSW_iff_not _ _ _ _).mp h2)
      · exact h2
  · intro h j _
    rw [key]
    by_cases hj : (n + 1) * (n + 1) ≤ j
    · exact Or.inl hj
    · obtain ⟨x, y, hx, hy, rfl⟩ := exists_idx2 (Nat.lt_of_not_le hj)
      refine Or.inr ⟨x, hx, y, hy, rfl, ?_⟩
      by_cases hin : InSW (relStage body v) n x y
      · exact Or.inr (h x y (by omega) (by omega) hin)
      · exact Or.inl ((outSW_iff_not _ _ _ _).mpr hin)

/-! ## The test of the cells -/

/-- The side `s` of the cell `(x, y)` has a neighbor in the set or a mark of the color `0` or
`1`, read in a word. -/
def SideBinW (w : Word) (n x y : Nat) (s : Side) : Prop :=
  InSW w n (nbX s x) (nbY s y) ∨ MarkW w n x y s 0 ∨ MarkW w n x y s 1

/-- The formula of `SideBinW`, in the variables `y`, `x` and `n`. -/
def sideBinF (s : Side) : Fm 3 :=
  .or (inSF (.var 2) (nbXE s (.var 1)) (nbYE s (.var 0)))
    (.or (markF (.var 2) (.var 1) (.var 0) s (.const 0))
      (markF (.var 2) (.var 1) (.var 0) s (.const 1)))

/-- **The test of a cell**: every boundary edge of the cell has a mark of the color `0` or
`1`, and the cell is not the west end of its row, or the checked suffix with the states `0`
and a color marked on its west side holds there. Its variables are `y`, `x` and `n`. -/
def autOk : Fm 3 :=
  .and (.and (sideBinF .north) (.and (sideBinF .east) (.and (sideBinF .south)
      (sideBinF .west))))
    (.or (inSF (.var 2) (.sub (.var 1) (.const 1)) (.var 0))
      (anyBit fun a => .and (markF (.var 2) (.var 1) (.var 0) .west (.const a))
        (cbitF (.var 2) (.var 1) (.var 0) (.const 0) (.const (kGsuf a)))))

theorem eval_autOk (w : Word) (n x y : Nat) :
    autOk.eval w (extend y (extend x (fun _ => n))) ↔
      (SideBinW w n x y .north ∧ SideBinW w n x y .east ∧ SideBinW w n x y .south ∧
        SideBinW w n x y .west) ∧
      (InSW w n (x - 1) y ∨ ∃ a, a ≤ 1 ∧ MarkW w n x y .west a ∧ CBit w n x y 0 (kGsuf a)) := by
  simp only [autOk, sideBinF, SideBinW, Fm.eval_and, Fm.eval_or, eval_inSF, eval_nbXE,
    eval_nbYE, eval_markF, eval_anyBit, eval_cbitF, NumExpr.eval, extend_zero, extend_at_one,
    extend_at_two]

theorem sideBin_all {w : Word} {n x y : Nat} :
    (SideBinW w n x y .north ∧ SideBinW w n x y .east ∧ SideBinW w n x y .south ∧
      SideBinW w n x y .west) ↔ ∀ s, SideBinW w n x y s := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ s
    cases s
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  · intro h
    exact ⟨h _, h _, h _, h _⟩

/-- A tiling by binary tiles has a frame with the colors `0` and `1`. -/
theorem frameBin_of_tiling {T : List WangTile} {u : Word} (hbin : ∀ t ∈ T, IsBinary t)
    (ht : ∃ tile, IsWangTiling T (wordCells u) (frameOfWord u) tile) : FrameBinW u := by
  obtain ⟨tile, htile⟩ := ht
  intro c s hc hn
  obtain ⟨hmem, hsides⟩ := htile c hc
  rw [← (hsides s).2 hn]
  exact le_of_isBinary (hbin _ hmem) s

/-- **The test of the algorithm on a word.** For a word whose set of cells is a region and
whose frame is well formed, every cell passes the test `autOk` on the word of the stage exactly
if the frame has the colors `0` and `1` and every row is accepted. -/
theorem aut_check_iff {T : List WangTile} {u : Word} (hbin : ∀ t ∈ T, IsBinary t)
    (hreg : IsRegion (wordCells u)) (hF : FrameOK u) :
    (∀ x y : Nat, x ≤ (pad autPad u).length → y ≤ (pad autPad u).length →
      InSW (relWordE autPad (autBody T) u) (pad autPad u).length x y →
      autOk.eval (relWordE autPad (autBody T) u)
        (extend y (extend x (fun _ => (pad autPad u).length)))) ↔
    FrameBinW u ∧ ∀ r, IsRowOf (wordCells u) r → AcceptA T (wordCells u) (frameOfWord u) r := by
  have hR := reads_relWordE autPad (autBody T) u
  have hlen := length_autPad u
  constructor
  · intro h
    have hFB : FrameBinW u := by
      intro c s hc hn
      obtain ⟨x, y, rfl, h1, h2, hxl, hyl⟩ := exists_natCell hc
      have hok := (eval_autOk _ _ _ _).mp (h x y (by omega) (by omega) ((hR.cell x y).mpr hc))
      rcases sideBin_all.mp hok.1 s with hin | hm | hm
      · exact absurd ((hR.cell_neighbor s h1 h2).mp hin) hn
      · have := (wordMarks_iff_frameOfWord hF hc hn 0).mp ((hR.mark x y s 0).mp hm)
        omega
      · have := (wordMarks_iff_frameOfWord hF hc hn 1).mp ((hR.mark x y s 1).mp hm)
        omega
    refine ⟨hFB, fun r hr => ?_⟩
    have hc : wordCells u (r.x0, r.y) := hr.mem' rfl (Int.le_refl _) hr.1
    obtain ⟨x, y, hxy, h1, h2, hxl, hyl⟩ := exists_natCell hc
    have hx0 : r.x0 = (x : Int) := (Prod.mk.inj hxy).1
    have hy0 : r.y = (y : Int) := (Prod.mk.inj hxy).2
    rw [hxy] at hc
    have hok := (eval_autOk _ _ _ _).mp (h x y (by omega) (by omega) ((hR.cell x y).mpr hc))
    have hn : ¬ wordCells u (neighbor ((x : Int), (y : Int)) .west) := by
      rw [← hx0, ← hy0]
      exact hr.not_mem_left rfl rfl
    rcases hok.2 with hin | ⟨a, ha, hmark, hbit⟩
    · exfalso
      apply hn
      rw [neighbor_west_natCast h1]
      exact (hR.cell _ _).mp hin
    · have ha' := (wordMarks_iff_frameOfWord hF hc hn a).mp ((hR.mark x y .west a).mp hmark)
      have e : kGsuf a = 0 * 16 + kGsuf a := by omega
      rw [e] at hbit
      have hsem := (aut_exact hbin hF hFB (by omega) (by omega) (by omega)
        (by unfold kGsuf; omega)).mp hbit
      have := asem_gsuf ha hsem
      unfold AcceptA
      rw [hx0, hy0, ← ha']
      exact this
  · rintro ⟨hFB, h⟩ x y hx hy hin
    rw [eval_autOk]
    have hc := (hR.cell x y).mp hin
    obtain ⟨h1, h2⟩ := one_le_of_wordCells hc
    refine ⟨sideBin_all.mpr fun s => ?_, ?_⟩
    · by_cases hn : wordCells u (neighbor ((x : Int), (y : Int)) s)
      · exact Or.inl ((hR.cell_neighbor s h1 h2).mpr hn)
      · have hm := wordMarks_frameOfWord (hF _ _ hc hn).1
        have hb := hFB _ _ hc hn
        rcases (by omega : frameOfWord u ((x : Int), (y : Int)) s = 0 ∨
            frameOfWord u ((x : Int), (y : Int)) s = 1) with h0 | h0
        · rw [h0] at hm
          exact Or.inr (Or.inl ((hR.mark x y s 0).mpr hm))
        · rw [h0] at hm
          exact Or.inr (Or.inr ((hR.mark x y s 1).mpr hm))
    · by_cases hw : wordCells u (neighbor ((x : Int), (y : Int)) .west)
      · left
        rw [neighbor_west_natCast h1] at hw
        exact (hR.cell _ _).mpr hw
      · right
        obtain ⟨r, hr, hcr⟩ := exists_row hreg.2.1 hc
        obtain ⟨hy0, hr1, hr2⟩ := hcr
        have hx0 : r.x0 = (x : Int) := by
          apply Classical.byContradiction
          intro hne
          apply hw
          exact hr.mem' (by show (y : Int) = r.y; exact hy0)
            (by show r.x0 ≤ (x : Int) - 1; omega) (by show (x : Int) - 1 ≤ r.x1; omega)
        have hacc := h r hr
        unfold AcceptA at hacc
        rw [hx0, ← hy0] at hacc
        have ha := hFB _ _ hc hw
        refine ⟨frameOfWord u ((x : Int), (y : Int)) .west, ha, ?_, ?_⟩
        · rw [hR.mark]
          exact wordMarks_frameOfWord (hF _ _ hc hw).1
        · have e : kGsuf (frameOfWord u ((x : Int), (y : Int)) .west) =
              0 * 16 + kGsuf (frameOfWord u ((x : Int), (y : Int)) .west) := by omega
          rw [e]
          exact (aut_exact hbin hF hFB hx hy (by omega) (by unfold kGsuf; omega)).mpr
            (Or.inr (Or.inl ⟨0, _, ha, rfl, hacc⟩))

/-! ## The tiling problem -/

/-- **Binary tiles whose tiles with the color `0` on the west side have the color `0` on all
sides give a tiling problem in P.** -/
theorem wangTiling_inP_of_P0 (T : List WangTile) (hbin : ∀ t ∈ T, IsBinary t)
    (hP0 : ∀ t ∈ T, t.west = 0 → t.north = 0 ∧ t.east = 0 ∧ t.south = 0) :
    InP (WangTiling T) := by
  have hcheck := inP_of_cellCheckE autPad (autBody T) autOk
    (P := fun u => ∀ x y : Nat, x ≤ (pad autPad u).length → y ≤ (pad autPad u).length →
      InSW (relWordE autPad (autBody T) u) (pad autPad u).length x y →
      autOk.eval (relWordE autPad (autBody T) u)
        (extend y (extend x (fun _ => (pad autPad u).length)))) (fun _ => Iff.rfl)
  refine InP.congr (InP.and regionTest_inP (InP.and inP_frameOK hcheck)) (fun u => ?_)
  rw [wangTiling_iff]
  constructor
  · rintro ⟨hreg, hF, hc⟩
    obtain ⟨-, hacc⟩ := (aut_check_iff hbin hreg hF).mp hc
    exact ⟨hreg, hF, (exists_tiling_iff_acceptA hreg hbin hP0).mpr hacc⟩
  · rintro ⟨hreg, hF, ht⟩
    exact ⟨hreg, hF, (aut_check_iff hbin hreg hF).mpr
      ⟨frameBin_of_tiling hbin ht, (exists_tiling_iff_acceptA hreg hbin hP0).mp ht⟩⟩

/-! ## The palette {0, 1, 7, 13} -/

/-- The tiles of the palette {0, 1, 7, 13} with the color `0` on the west side have the color
`0` on all sides. -/
theorem palette_0_1_7_13_west_zero : ∀ t ∈ paletteTiles [0, 1, 7, 13],
    t.west = 0 → t.north = 0 ∧ t.east = 0 ∧ t.south = 0 := by
  decide

/-- **The tiling problem of the palette {0, 1, 7, 13} is in P.** -/
theorem wangTiling_inP_palette_0_1_7_13 : InP (WangTiling (paletteTiles [0, 1, 7, 13])) :=
  wangTiling_inP_of_P0 _ (fun _ h => isBinary_of_mem_paletteTiles h)
    palette_0_1_7_13_west_zero

end Tiling.Wang4
