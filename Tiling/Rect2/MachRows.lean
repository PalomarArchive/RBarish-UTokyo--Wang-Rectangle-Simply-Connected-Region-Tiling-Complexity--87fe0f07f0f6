module

public import Tiling.Rect2.MachGreedyP
import Lean.Elab.Tactic.Omega

/-!
# Two rectangles of height one, and two of width one, in polynomial time

For the rectangles `m × 1` and `r × 1` with positive widths, a finite set has a tiling exactly
if every row has a length `α m + β r` (`tileable_rows_iff`). The machine computes the row runs
(`RunX S x₀ c`: the cell `c` lies in the run of its row that starts at the column `x₀`) by one
stage of a monotone rule (`runBody`, `run_exact`), and tests at every cell without an east
neighbor in the set that the length of its run is such a combination (`rowOKF`). Hence
`TileLang [(m, 1), (r, 1)]` is in P (`inP_tileLang_rows`), and by transposition also
`TileLang [(1, n), (1, s)]` (`inP_tileLang_columns`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Runs of rows -/

/-- `RunX S x₀ c`: the cell `c` lies in the maximal run of cells of `S` of its row that starts at
the column `x₀`. -/
inductive RunX (S : Cell → Prop) : Int → Cell → Prop
  /-- A cell without a west neighbor in `S` starts a run. -/
  | start {c : Cell} : S c → ¬ S (c.1 - 1, c.2) → RunX S c.1 c
  /-- The east neighbor of a cell of a run continues it. -/
  | step {x₀ : Int} {c : Cell} : RunX S x₀ c → S (c.1 + 1, c.2) → RunX S x₀ (c.1 + 1, c.2)

namespace RunX

variable {S : Cell → Prop}

/-- The cells of a run up to a cell, and the end of the run on the west. -/
theorem between {x₀ : Int} {c : Cell} (h : RunX S x₀ c) :
    x₀ ≤ c.1 ∧ ¬ S (x₀ - 1, c.2) ∧ ∀ t : Int, x₀ ≤ t → t ≤ c.1 → S (t, c.2) := by
  induction h with
  | @start c hS hn =>
    refine ⟨Int.le_refl _, hn, fun t h1 h2 => ?_⟩
    rw [show t = c.1 by omega]
    exact hS
  | @step x₀ c _ hS ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨by dsimp only; omega, h2, fun t ht1 ht2 => ?_⟩
    dsimp only at ht2
    by_cases ht : t ≤ c.1
    · exact h3 t ht1 ht
    · rw [show t = c.1 + 1 by omega]
      exact hS

theorem exists_of (hpos : ∀ c, S c → 1 ≤ c.1) :
    ∀ (k : Nat) (c : Cell), c.1.toNat ≤ k → S c → ∃ x₀, RunX S x₀ c := by
  intro k
  induction k with
  | zero =>
    intro c hk hc
    have := hpos c hc
    omega
  | succ k ih =>
    intro c hk hc
    by_cases hw : S (c.1 - 1, c.2)
    · have h1 := hpos _ hw
      dsimp only at h1
      obtain ⟨x₀, hx⟩ := ih (c.1 - 1, c.2) (by dsimp only; omega) hw
      have hc' : ((c.1 - 1 + 1, c.2) : Cell) = c := Prod.ext (by dsimp only; omega) rfl
      have := RunX.step hx (by dsimp only; rw [hc']; exact hc)
      rw [hc'] at this
      exact ⟨x₀, this⟩
    · exact ⟨c.1, RunX.start hc hw⟩

end RunX

/-- **Rows and runs.** The rows of `S` have lengths that are combinations of `m` and `r` exactly
if every cell of `S` without an east neighbor in `S` ends a run whose length is such a
combination. -/
theorem rows_comb_iff {S : Cell → Prop} (hpos : PosCells S) (m r : Nat) :
    (∀ x y ℓ, IsRow S x y ℓ → IsComb m r ℓ) ↔
      ∀ c, S c → ¬ S (c.1 + 1, c.2) → ∃ x₀, RunX S x₀ c ∧ IsComb m r (c.1 - x₀ + 1).toNat := by
  constructor
  · intro h c hc hn
    obtain ⟨x₀, hx⟩ := RunX.exists_of (fun c h => (hpos c h).1) c.1.toNat c (Nat.le_refl _) hc
    obtain ⟨h1, h2, h3⟩ := hx.between
    refine ⟨x₀, hx, h x₀ c.2 _ ⟨fun k hk => h3 _ (by omega) (by omega), h2, ?_⟩⟩
    rw [show x₀ + (((c.1 - x₀ + 1).toNat : Nat) : Int) = c.1 + 1 by omega]
    exact hn
  · intro h x y ℓ hrow
    by_cases hℓ : ℓ = 0
    · exact ⟨0, 0, by rw [hℓ, Nat.zero_mul, Nat.zero_mul]⟩
    · have hc : S (x + ((ℓ - 1 : Nat) : Int), y) := hrow.1 (ℓ - 1) (by omega)
      have hn : ¬ S ((x + ((ℓ - 1 : Nat) : Int), y).1 + 1, (x + ((ℓ - 1 : Nat) : Int), y).2) := by
        dsimp only
        rw [show x + ((ℓ - 1 : Nat) : Int) + 1 = x + (ℓ : Int) by omega]
        exact hrow.2.2
      obtain ⟨x₀, hx, hcomb⟩ := h _ hc hn
      obtain ⟨h1, h2, h3⟩ := hx.between
      dsimp only at h1 h2 h3 hcomb
      have e : x₀ = x := by
        rcases Int.lt_trichotomy x₀ x with hlt | heq | hgt
        · exact absurd (h3 (x - 1) (by omega) (by omega)) hrow.2.1
        · exact heq
        · have := hrow.1 (x₀ - 1 - x).toNat (by omega)
          rw [show x + (((x₀ - 1 - x).toNat : Nat) : Int) = x₀ - 1 by omega] at this
          exact absurd this h2
      rw [e, show (x + ((ℓ - 1 : Nat) : Int) - x + 1).toNat = ℓ by omega] at hcomb
      exact hcomb

/-! ## The machine -/

/-- The rule of the runs at the quadruple `(0, x₀, x, y)`. -/
def RunRuleW (w : Word) (n x₀ x y : Nat) : Prop :=
  (x₀ = x ∧ InSW w n x y ∧ OutSW w n (x - 1) y) ∨ (1 ≤ x ∧ InSW w n x y ∧ CBit w n 0 x₀ (x - 1) y)

/-- **The rule of the runs**, in the variables `y`, `x`, `x₀`, `ph` and `n`. -/
def runBody : Fm 5 :=
  .and (Fm.eq (.var 3) (.const 0))
    (.or (.and (Fm.eq (.var 2) (.var 1)) (.and (inSF (.var 4) (.var 1) (.var 0))
        (outSF (.var 4) (.sub (.var 1) (.const 1)) (.var 0))))
      (.and (.le (.const 1) (.var 1)) (.and (inSF (.var 4) (.var 1) (.var 0))
        (relF (.var 4) (.const 0) (.var 2) (.sub (.var 1) (.const 1)) (.var 0)))))

theorem eval_runBody (w : Word) (n ph x₀ x y : Nat) :
    runBody.eval w (extend y (extend x (extend x₀ (extend ph (fun _ => n))))) ↔
      ph = 0 ∧ RunRuleW w n x₀ x y := by
  simp only [runBody, RunRuleW, Fm.eval_or, Fm.eval_and, Fm.eval_eq, Fm.eval_le, eval_inSF,
    eval_outSF, eval_relF, NumExpr.eval, extend_zero, extend_at_one, extend_at_two,
    extend_at_three, extend_at_four]

/-- The meaning of the quadruples of the relation of the runs. -/
def RunSem (u : Word) (ph x₀ x y : Nat) : Prop :=
  ph = 0 ∧ RunX (wordCells u) (x₀ : Int) ((x : Int), (y : Int))

/-- **The relation of the stage consists of the runs.** -/
theorem run_exact (k : Nat) (u : Word) {ph x₀ x y : Nat}
    (hph : ph ≤ (pad (.const k) u).length) (hx₀ : x₀ ≤ (pad (.const k) u).length)
    (hx : x ≤ (pad (.const k) u).length) (hy : y ≤ (pad (.const k) u).length) :
    CBit (relWord k runBody u) (pad (.const k) u).length ph x₀ x y ↔ RunSem u ph x₀ x y := by
  have hn := length_pad_const k u
  refine relStage_exact runBody _ (RunSem u) ?_ ?_ hph hx₀ hx hy
  · intro w hw hs ph x₀ x y _ _ _ _ hbody
    have hcell := inSW_of_staged hw
    rw [eval_runBody] at hbody
    obtain ⟨rfl, hr⟩ := hbody
    refine ⟨rfl, ?_⟩
    rcases hr with ⟨rfl, hin, hout⟩ | ⟨hx1, hin, hbit⟩
    · have hS := (hcell _ _).mp hin
      have hb := wordCells_bound u _ hS
      dsimp only at hb
      rw [outSW_iff hw, natCast_sub_one (by omega)] at hout
      exact RunX.start hS hout
    · have hS := (hcell _ _).mp hin
      obtain ⟨_, hprev⟩ := hs 0 x₀ (x - 1) y (by omega) (by omega) (by omega) (by omega) hbit
      rw [natCast_sub_one hx1] at hprev
      have := RunX.step hprev (by dsimp only; rw [show (x : Int) - 1 + 1 = x by omega]; exact hS)
      rwa [show ((x : Int) - 1 + 1, ((x - 1, (y : Int)) : Cell).2) =
        ((x : Int), (y : Int)) from Prod.ext (by dsimp only; omega) rfl] at this
  · intro w hw hcl ph x₀ x y _ _ _ _ hsem
    obtain ⟨rfl, h⟩ := hsem
    have hcell := inSW_of_staged hw
    have bnd : ∀ {x y : Nat}, wordCells u ((x : Int), (y : Int)) → 1 ≤ x ∧ 1 ≤ y ∧
        x < u.length ∧ y < u.length := fun hc => by
      have := wordCells_bound u _ hc; dsimp only at this; omega
    have key : ∀ {p : Int} {c : Cell}, RunX (wordCells u) p c → ∀ x₀ x y : Nat, p = x₀ →
        c = ((x : Int), (y : Int)) → CBit w (pad (.const k) u).length 0 x₀ x y := by
      intro p c h
      induction h with
      | @start c hS hnS =>
        intro x₀ x y hp hc
        subst hc
        have hb := bnd hS
        apply hcl 0 x₀ x y (by omega) (by dsimp only at hp; omega) (by omega) (by omega)
        rw [eval_runBody]
        refine ⟨rfl, Or.inl ⟨by dsimp only at hp; omega, (hcell x y).mpr hS, ?_⟩⟩
        rw [outSW_iff hw, natCast_sub_one hb.1]
        exact hnS
      | @step p c h' hS ih =>
        intro x₀ x y hp hc
        have h1 := congrArg Prod.fst hc
        have h2 := congrArg Prod.snd hc
        dsimp only at h1 h2
        have hS' : wordCells u ((x : Int), (y : Int)) := by rw [← hc]; exact hS
        have hb := bnd hS'
        have hst : wordCells u ((x₀ : Int), (y : Int)) := by
          have := h'.between
          have h4 := this.2.2 p (Int.le_refl _) this.1
          rw [hp, h2] at h4
          exact h4
        have hb' := bnd hst
        have hprev := ih x₀ (x - 1) y hp (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
        apply hcl 0 x₀ x y (by omega) (by omega) (by omega) (by omega)
        rw [eval_runBody]
        exact ⟨rfl, Or.inr ⟨by omega, (hcell x y).mpr hS', hprev⟩⟩
    exact key h x₀ x y rfl rfl

/-- The test of a cell for rows: the cell has an east neighbor in the set, or it ends a run
from `x₀` whose length is a combination of `m` and `r`. -/
def RowOKW (m r : Nat) (w : Word) (n x y : Nat) : Prop :=
  InSW w n (x + 1) y ∨ ∃ x₀, x₀ < n + 1 ∧ CBit w n 0 x₀ x y ∧
    ∃ α, α < n + 1 ∧ ∃ β, β < n + 1 ∧ x + 1 = x₀ + α * m + β * r

/-- The formula of `RowOKW`, in the variables `y`, `x` and `n`. -/
def rowOKF (m r : Nat) : Fm 3 :=
  .or (inSF (.var 2) (.add (.var 1) (.const 1)) (.var 0))
    (.ex (.add (.var 2) (.const 1)) (.and (relF (.var 3) (.const 0) (.var 0) (.var 2) (.var 1))
      (Fm.ex2 (.add (.var 3) (.const 1)) (Fm.eq (.add (.var 4) (.const 1))
        (.add (.add (.var 2) (.mul (.var 1) (.const m))) (.mul (.var 0) (.const r)))))))

theorem eval_rowOKF (m r : Nat) (w : Word) (n x y : Nat) :
    (rowOKF m r).eval w (extend y (extend x (fun _ => n))) ↔ RowOKW m r w n x y := by
  simp only [rowOKF, RowOKW, Fm.eval_or, Fm.eval_ex, Fm.eval_and, Fm.eval_ex2, Fm.eval_eq,
    eval_inSF, eval_relF, NumExpr.eval, extend_zero, extend_at_one, extend_at_two,
    extend_at_three, extend_at_four]

/-- **Two rectangles of height one are decided in polynomial time.** -/
theorem inP_tileLang_rows {m r : Nat} (hm : 0 < m) (hr : 0 < r) :
    InP (TileLang [(m, 1), (r, 1)]) := by
  apply inP_of_cellCheck 0 runBody (rowOKF m r)
  intro u
  unfold TileLang
  rw [tileable_rows_iff m r hm hr _ (isFinite_wordCells u),
    rows_comb_iff (posCells_wordCells u) m r]
  have hn := length_pad_const 0 u
  have hcell := inSW_relWord 0 runBody u
  have ex := fun {ph x₀ x y : Nat} (h1 : ph ≤ (pad (.const 0) u).length)
    (h2 : x₀ ≤ (pad (.const 0) u).length) (h3 : x ≤ (pad (.const 0) u).length)
    (h4 : y ≤ (pad (.const 0) u).length) => run_exact 0 u h1 h2 h3 h4
  constructor
  · intro h x y hx hy hin
    rw [eval_rowOKF]
    have hc := (hcell x y).mp hin
    by_cases he : wordCells u (((x + 1 : Nat) : Int), (y : Int))
    · exact Or.inl ((hcell _ _).mpr he)
    · obtain ⟨x₀, hrun, α, β, hcomb⟩ := h _ hc (by push_cast at he ⊢; exact he)
      have hst := hrun.between
      have hb := wordCells_bound u _ (hst.2.2 x₀ (Int.le_refl _) hst.1)
      dsimp only at hst hb hcomb
      have hl : x + 1 = x₀.toNat + α * m + β * r := by omega
      have hα : α ≤ α * m := Nat.le_mul_of_pos_right α hm
      have hβ : β ≤ β * r := Nat.le_mul_of_pos_right β hr
      refine Or.inr ⟨x₀.toNat, by omega, (ex (by omega) (by omega) hx hy).mpr ⟨rfl, ?_⟩,
        α, by omega, β, by omega, hl⟩
      rwa [show ((x₀.toNat : Nat) : Int) = x₀ by omega]
  · intro h c hc hn'
    obtain ⟨x, y, rfl, _, _, hx, hy⟩ := exists_natCast_of_wordCells hc
    have := h x y (by omega) (by omega) ((hcell x y).mpr hc)
    rw [eval_rowOKF] at this
    rcases this with he | ⟨x₀, hx₀, hbit, α, _, β, _, hcomb⟩
    · exact absurd (by have := (hcell _ _).mp he; push_cast at this; exact this) hn'
    · obtain ⟨_, hrun⟩ := (ex (by omega) (by omega) (by omega) (by omega)).mp hbit
      exact ⟨x₀, hrun, α, β, by dsimp only; omega⟩

/-- **Two rectangles of width one are decided in polynomial time.** -/
theorem inP_tileLang_columns {n s : Nat} (hn : 0 < n) (hs : 0 < s) :
    InP (TileLang [(1, n), (1, s)]) :=
  InP.congr (InP.comp (inP_tileLang_rows hn hs) polyTime_transW)
    (fun u => (tileLang_transW [(1, n), (1, s)] u).symm)

end Tiling.Rect2
