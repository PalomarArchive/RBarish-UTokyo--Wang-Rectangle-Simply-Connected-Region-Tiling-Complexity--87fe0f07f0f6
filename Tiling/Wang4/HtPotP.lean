module

public import Tiling.Wang4.HtPotSys
public import Tiling.Wang4.HtSolveP
public import Tiling.Wang4.TwoCNFP
public import Tiling.Poly.RegionTest
import Lean.Elab.Tactic.Omega

/-!
# Colors read from a function on the corners: the tiling problem is in P

Let a reader and extra difference conditions describe the tiles of a palette `T`
(`LocalSpec`), with flat numbers on the edges (`FlatSpec`) and offsets `0` or `1` (`OffSpec`).
Then the tiling problem of `T` is in P (`wangTiling_inP_of_reader`).

The algorithm pads the input with `2 |u|² + 5` zeros and computes the stage of the
propagation of upper bounds (`solveBody`) for the system of differences of the templates at the
cells of the word (`potCons`): the rule `potRuleF` derives the fact `(p, w + k)` from the fact
`(q, w)` for every template `H p - H q ≤ k` that applies to a cell of the word. A word is a
yes-instance exactly if its set of cells is a region, its frame is well formed, and every cell
has frame colors `0` or `1` on its boundary edges and no fact `(p, 0)` at its corners
(`potOkF`).

The correctness rests on four steps: a tiling gives a function on the corners
(`exists_cellOK`), which can be shifted into the domain `[0, 2 L + 4]` with `L ≤ |u|²` the
number of listed cells (`exists_bounded`); the conditions at a cell are the templates
(`tmplOK_iff`); and the stage decides the system (`solve_iff`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Corners in natural coordinates -/

/-- The first offset of a corner. -/
def cdx : Fin 4 → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 0

/-- The second offset of a corner. -/
def cdy : Fin 4 → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1

/-- The corner `i` of the cell `(x, y)` in natural coordinates. -/
def cornerN (x y : Nat) (i : Fin 4) : Nat × Nat := (x + cdx i, y + cdy i)

theorem corner_natCast (x y : Nat) (i : Fin 4) :
    corner ((x : Int), (y : Int)) i =
      (((cornerN x y i).1 : Int), ((cornerN x y i).2 : Int)) := by
  match i with
  | 0 => simp [corner, cornerN, cdx, cdy]
  | 1 => simp [corner, cornerN, cdx, cdy]
  | 2 => simp [corner, cornerN, cdx, cdy]
  | 3 => simp [corner, cornerN, cdx, cdy]

theorem cdx_le (i : Fin 4) : cdx i ≤ 1 := by
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide

theorem cdy_le (i : Fin 4) : cdy i ≤ 1 := by
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide

theorem pb_natCast (x : Nat) : pb (x : Int) = oddB x := by
  unfold pb oddB
  by_cases h : x % 2 = 1
  · have : (x : Int) % 2 = 1 := by omega
    simp [h, this]
  · have : ¬ (x : Int) % 2 = 1 := by omega
    simp [h, this]

/-! ## Formulas -/

section Formulas

variable {m : Nat}

/-- The formula: the number `x` is odd exactly if `b`. -/
def parF (x : NumExpr m) (b : Bool) : Fm m :=
  .ex (.add x (.const 1))
    (Fm.eq x.lift (.add (.add (.var 0) (.var 0)) (.const (if b then 1 else 0))))

@[simp] theorem eval_parF (W : Word) (x : NumExpr m) (b : Bool) (env : Env m) :
    (parF x b).eval W env ↔ oddB (x.eval env) = b := by
  simp only [parF, Fm.eval_ex, Fm.eval_eq, NumExpr.eval, NumExpr.eval_lift, extend_zero]
  unfold oddB
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
    constructor
    · rintro ⟨i, -, hi⟩
      omega
    · intro h
      exact ⟨x.eval env / 2, by omega, by omega⟩
  · simp only [↓reduceIte, decide_eq_true_eq]
    constructor
    · rintro ⟨i, -, hi⟩
      omega
    · intro h
      exact ⟨x.eval env / 2, by omega, by omega⟩

/-- The formula: the number `a` plus the integer `k` is at most the number `b`. -/
def leKF (a b : NumExpr m) (k : Int) : Fm m :=
  if 0 ≤ k then .le (.add a (.const k.toNat)) b else .le a (.add b (.const (-k).toNat))

@[simp] theorem eval_leKF (W : Word) (a b : NumExpr m) (k : Int) (env : Env m) :
    (leKF a b k).eval W env ↔ ((a.eval env : Nat) : Int) + k ≤ ((b.eval env : Nat) : Int) := by
  unfold leKF
  split <;> simp only [Fm.eval_le, NumExpr.eval] <;> omega

/-- The formula of the kind of a side required by a template: nothing, or a boundary edge with
the frame color `f`. -/
def stF (n x y : NumExpr m) (side : Side) : Option Nat → Fm m
  | none => .tt
  | some f => .and (outSF n (nbXE side x) (nbYE side y)) (markF n x y side (.const f))

@[simp] theorem eval_stF (W : Word) (n x y : NumExpr m) (side : Side) (st : Option Nat)
    (env : Env m) :
    (stF n x y side st).eval W env ↔ ∀ f, st = some f →
      OutSW W (n.eval env) (nbX side (x.eval env)) (nbY side (y.eval env)) ∧
        MarkW W (n.eval env) (x.eval env) (y.eval env) side f := by
  cases st with
  | none => simp [stF]
  | some f =>
    simp only [stF, Fm.eval_and, eval_outSF, eval_nbXE, eval_nbYE, eval_markF, NumExpr.eval,
      Option.some.injEq]
    constructor
    · rintro h f' rfl
      exact h
    · intro h
      exact h f rfl

/-- The formula of a template at the cell `(cx, cy)` for the bound `w`: the cell belongs to the
set, the template applies to it, and some fact `(corner src, w₀)` has `w₀ + k ≤ w`. -/
def cellTmplF (n cx cy w : NumExpr m) (t : Tmpl) : Fm m :=
  .and (inSF n cx cy) (.and (parF cx t.px) (.and (parF cy t.py) (.and (stF n cx cy t.side t.st)
    (.ex (.add n (.const 1)) (.and
      (factF n.lift (.add cx.lift (.const (cdx t.src))) (.add cy.lift (.const (cdy t.src)))
        (.var 0))
      (leKF (.var 0) w.lift t.k))))))

theorem eval_cellTmplF (W : Word) (n cx cy w : NumExpr m) (t : Tmpl) (env : Env m) :
    (cellTmplF n cx cy w t).eval W env ↔
      InSW W (n.eval env) (cx.eval env) (cy.eval env) ∧ oddB (cx.eval env) = t.px ∧
        oddB (cy.eval env) = t.py ∧
        (∀ f, t.st = some f →
          OutSW W (n.eval env) (nbX t.side (cx.eval env)) (nbY t.side (cy.eval env)) ∧
            MarkW W (n.eval env) (cx.eval env) (cy.eval env) t.side f) ∧
        ∃ w₀, w₀ < n.eval env + 1 ∧
          CBit W (n.eval env) (cx.eval env + cdx t.src) (cy.eval env + cdy t.src) w₀ 0 ∧
          (w₀ : Int) + t.k ≤ ((w.eval env : Nat) : Int) := by
  simp only [cellTmplF, Fm.eval_and, eval_inSF, eval_parF, eval_stF, Fm.eval_ex, eval_factF,
    eval_leKF, NumExpr.eval, NumExpr.eval_lift, extend_zero]

/-- The formula of a template whose target corner is the point `(x, y)`. -/
def tmplF (n x y w : NumExpr m) (t : Tmpl) : Fm m :=
  .and (.le (.const (cdx t.tgt)) x) (.and (.le (.const (cdy t.tgt)) y)
    (cellTmplF n (.sub x (.const (cdx t.tgt))) (.sub y (.const (cdy t.tgt))) w t))

end Formulas

/-- The rules of the templates in the stage of the propagation. -/
def potRuleF (R : Reader) (ex : Bool → Bool → List (Fin 4 × Fin 4 × Int)) : Fm 5 :=
  Fm.anyOf ((tmpls R ex).map (tmplF (.var 4) (.var 3) (.var 2) (.var 1)))

/-- The condition at a cell `(x, y)` (the variables `1` and `0`, with the guard `n` in the
variable `2`): its boundary edges have the frame colors `0` or `1`, and the stage has no fact
`(p, 0)` at its corners. -/
def potOkF : Fm 3 :=
  .and (Fm.allOf (allSides.map fun d =>
      .or (inSF (.var 2) (nbXE d (.var 1)) (nbYE d (.var 0)))
        (.or (markF (.var 2) (.var 1) (.var 0) d (.const 0))
          (markF (.var 2) (.var 1) (.var 0) d (.const 1)))))
    (Fm.allOf (([0, 1, 2, 3] : List (Fin 4)).map fun i =>
      noFactF (.var 2) (.add (.var 1) (.const (cdx i))) (.add (.var 0) (.const (cdy i)))
        (.const 0)))

/-! ## The system of a word -/

/-- The system of differences of a word: the templates that apply to its cells, as
constraints on the values at the corners. -/
def potCons (R : Reader) (ex : Bool → Bool → List (Fin 4 × Fin 4 × Int)) (u : Word) :
    Con (Nat × Nat) → Prop
  | .diff p q k => ∃ x y : Nat, wordCells u ((x : Int), (y : Int)) ∧ ∃ t ∈ tmpls R ex,
      t.Applies (wordCells u) (frameOfWord u) ((x : Int), (y : Int)) ∧
      p = cornerN x y t.tgt ∧ q = cornerN x y t.src ∧ k = t.k
  | _ => False

/-- The variables of the system: the corners of the cells. -/
def potVar (u : Word) (p : Nat × Nat) : Prop :=
  ∃ x y : Nat, wordCells u ((x : Int), (y : Int)) ∧ ∃ i, p = cornerN x y i

section Word

variable {R : Reader} {ex : Bool → Bool → List (Fin 4 × Fin 4 × Int)}

theorem cell_lt {u W : Word} {n x y : Nat} (hR : Reads u W n) (h : InSW W n x y) :
    x < u.length ∧ y < u.length := by
  have := wordCells_bound u _ ((hR.cell x y).mp h)
  simp only at this
  omega

/-- The kind of a side required by a template, read in a word. -/
theorem st_iff {u W : Word} {n : Nat} (hR : Reads u W n) (hF : FrameOK u) {x y : Nat}
    (hc : wordCells u ((x : Int), (y : Int))) (t : Tmpl) :
    (∀ f, t.st = some f → OutSW W n (nbX t.side x) (nbY t.side y) ∧ MarkW W n x y t.side f) ↔
      (∀ f, t.st = some f → ¬ wordCells u (neighbor ((x : Int), (y : Int)) t.side) ∧
        frameOfWord u ((x : Int), (y : Int)) t.side = f) := by
  obtain ⟨h1, h2⟩ := one_le_of_wordCells hc
  constructor
  · intro h f hf
    obtain ⟨ho, hm⟩ := h f hf
    have hn := (hR.out_neighbor t.side h1 h2).mp ho
    exact ⟨hn, ((wordMarks_iff_frameOfWord hF hc hn f).mp ((hR.mark x y t.side f).mp hm)).symm⟩
  · intro h f hf
    obtain ⟨hn, hfr⟩ := h f hf
    exact ⟨(hR.out_neighbor t.side h1 h2).mpr hn,
      (hR.mark x y t.side f).mpr ((wordMarks_iff_frameOfWord hF hc hn f).mpr hfr.symm)⟩

/-- **The rule of the templates.** In a word that reads `u`, the formula `potRuleF` holds at
`(x, y, w)` exactly if a rule of the system of `u` derives the fact `((x, y), w)` from the facts
of the word. -/
theorem eval_potRuleF {u W : Word} {n : Nat} (hR : Reads u W n) (hF : FrameOK u)
    (x y w : Nat) :
    (potRuleF R ex).eval W (solveEnv n x y w 0) ↔
      RuleStep (potCons R ex u) (FactW W n) (x, y) w := by
  simp only [RuleStep, potCons, false_and, exists_false, or_false]
  simp only [potRuleF, Fm.eval_anyOf, List.mem_map]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, hev⟩
    simp only [tmplF, Fm.eval_and, Fm.eval_le, NumExpr.eval, eval_cellTmplF, extend_zero,
      extend_at_one, extend_at_two, extend_at_three, extend_at_four] at hev
    obtain ⟨hx, hy, hin, hpx, hpy, hst, w₀, hw₀, hbit, hk⟩ := hev
    have hc := (hR.cell _ _).mp hin
    have hlt := cell_lt hR hin
    have := hR.len
    refine ⟨cornerN (x - cdx t.tgt) (y - cdy t.tgt) t.src, t.k, w₀,
      ⟨x - cdx t.tgt, y - cdy t.tgt, hc, t, ht, ⟨?_, ?_, (st_iff hR hF hc t).mp hst⟩, ?_, rfl,
        rfl⟩, ⟨?_, ?_, by omega, hbit⟩, hk⟩
    · rw [pb_natCast]; exact hpx
    · rw [pb_natCast]; exact hpy
    · simp only [cornerN, Prod.mk.injEq]
      omega
    · simp only [cornerN]
      have := cdx_le t.src
      omega
    · simp only [cornerN]
      have := cdy_le t.src
      omega
  · rintro ⟨q, k, w₀, ⟨cx, cy, hc, t, ht, ⟨hpx, hpy, hst⟩, hp, rfl, rfl⟩, hfact, hk⟩
    refine ⟨_, ⟨t, ht, rfl⟩, ?_⟩
    simp only [cornerN, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨-, -, hw₀, hbit⟩ := hfact
    simp only [tmplF, Fm.eval_and, Fm.eval_le, NumExpr.eval, eval_cellTmplF, extend_zero,
      extend_at_one, extend_at_two, extend_at_three, extend_at_four, Nat.add_sub_cancel]
    rw [pb_natCast] at hpx hpy
    exact ⟨Nat.le_add_left _ _, Nat.le_add_left _ _, (hR.cell _ _).mpr hc, hpx, hpy,
      (st_iff hR hF hc t).mpr hst, w₀, by omega, hbit, hk⟩

theorem eval_potOkF {u W : Word} {n : Nat} (hR : Reads u W n) (hF : FrameOK u) {x y : Nat}
    (hc : wordCells u ((x : Int), (y : Int))) :
    potOkF.eval W (extend y (extend x (fun _ => n))) ↔
      FrameBin (wordCells u) (frameOfWord u) ((x : Int), (y : Int)) ∧
        ∀ i, ¬ CBit W n (cornerN x y i).1 (cornerN x y i).2 0 0 := by
  obtain ⟨h1, h2⟩ := one_le_of_wordCells hc
  rw [potOkF, Fm.eval_and, eval_allOf_sides]
  simp only [Fm.eval_or, eval_inSF, eval_nbXE,
    eval_nbYE, eval_markF, Fm.eval_allOf, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, eval_noFactF, NumExpr.eval, extend_zero, extend_at_one,
    extend_at_two]
  apply and_congr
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
  · constructor
    · intro h i
      have := h i (by match i with | 0 => simp | 1 => simp | 2 => simp | 3 => simp)
      exact this
    · intro h i _
      exact h i

end Word

/-! ## The number of cells -/

theorem length_cellList_le (u : Word) : (cellList u).length ≤ u.length * u.length := by
  unfold cellList
  have := length_flatMap_le (k := u.length) (List.range u.length)
    (f := fun x => (List.range u.length).filterMap fun y => if cellBit u x y then
      some ((x : Int), (y : Int)) else none) (fun x _ => by
        have := List.length_filterMap_le (fun y => if cellBit u x y then
          some ((x : Int), (y : Int)) else none) (List.range u.length)
        rw [List.length_range] at this
        exact this)
  rw [List.length_range] at this
  exact this

/-! ## The tiling problem -/

/-- The padding: `2 |u|² + 5` zeros. -/
def potPad : NumExpr 1 := .add (.mul (.const 2) (.mul (.var 0) (.var 0))) (.const 5)

theorem length_pad_potPad (u : Word) :
    (pad potPad u).length = u.length + (2 * (u.length * u.length) + 5) := by
  rw [length_pad]
  rfl

section Main

variable {R : Reader} {ex : Bool → Bool → List (Fin 4 × Fin 4 × Int)} {T : List WangTile}

/-- The system of a word has a solution below the guard exactly if the stage has no fact
`(p, 0)` at a corner of a cell. -/
theorem potSolve_iff (u : Word) (hFu : FrameOK u) :
    (∃ g : Nat × Nat → Nat, (∀ p, g p < (pad potPad u).length) ∧
      ∀ c, potCons R ex u c → c.Holds g) ↔
    ∀ p, potVar u p → ¬ CBit (relWordM potPad (solveBody (potRuleF R ex)) u)
      (pad potPad u).length p.1 p.2 0 0 := by
  have hlen := length_pad_potPad u
  refine solve_iff (potRuleF R ex) (pad potPad u) (potCons R ex u) (by omega) (potVar u)
    ?_ ?_ ?_ ?_
  · rintro p ⟨x, y, hc, i, rfl⟩
    have := wordCells_bound u _ hc
    simp only at this
    simp only [cornerN]
    have := cdx_le i
    have := cdy_le i
    omega
  · intro c hc p hp
    cases c with
    | diff a b k =>
      obtain ⟨x, y, hxy, t, -, -, rfl, rfl, rfl⟩ := hc
      rcases hp with rfl | rfl
      · exact ⟨x, y, hxy, t.tgt, rfl⟩
      · exact ⟨x, y, hxy, t.src, rfl⟩
    | par => exact absurd hc id
    | maxle => exact absurd hc id
    | step => exact absurd hc id
  · intro W hW x y w _ _ _ h
    exact (eval_potRuleF (reads_pad potPad u hW.extends) hFu x y w).mp h
  · intro x y w _ _ h
    exact (eval_potRuleF (reads_relWordM potPad _ u) hFu x y w).mpr h

/-- **The test of the algorithm.** For a region with a well-formed frame, every cell passes
the test `potOkF` on the stage exactly if the region has a tiling with the frame. -/
theorem pot_check_iff (hloc : LocalSpec R ex T) (hflat : FlatSpec R T)
    (hbin : ∀ t ∈ T, IsBinary t) (hoff : OffSpec R) {u : Word} (hreg : IsRegion (wordCells u))
    (hF : FrameOK u) :
    (∀ x y : Nat, x ≤ (pad potPad u).length → y ≤ (pad potPad u).length →
      InSW (relWordM potPad (solveBody (potRuleF R ex)) u) (pad potPad u).length x y →
      potOkF.eval (relWordM potPad (solveBody (potRuleF R ex)) u)
        (extend y (extend x (fun _ => (pad potPad u).length)))) ↔
    ∃ tile, IsWangTiling T (wordCells u) (frameOfWord u) tile := by
  have hR := reads_relWordM potPad (solveBody (potRuleF R ex)) u
  have hlen := length_pad_potPad u
  have hsolve := potSolve_iff (R := R) (ex := ex) u hF
  -- the test, cell by cell
  have htest : (∀ x y : Nat, x ≤ (pad potPad u).length → y ≤ (pad potPad u).length →
      InSW (relWordM potPad (solveBody (potRuleF R ex)) u) (pad potPad u).length x y →
      potOkF.eval (relWordM potPad (solveBody (potRuleF R ex)) u)
        (extend y (extend x (fun _ => (pad potPad u).length)))) ↔
      (∀ c, wordCells u c → FrameBin (wordCells u) (frameOfWord u) c) ∧
      ∀ p, potVar u p → ¬ CBit (relWordM potPad (solveBody (potRuleF R ex)) u)
        (pad potPad u).length p.1 p.2 0 0 := by
    constructor
    · intro h
      refine ⟨fun c hc => ?_, ?_⟩
      · obtain ⟨x, y, rfl, -, -, hx, hy⟩ := exists_natCell hc
        exact ((eval_potOkF hR hF hc).mp (h x y (by omega) (by omega) ((hR.cell x y).mpr hc))).1
      · rintro p ⟨x, y, hc, i, rfl⟩
        have := wordCells_bound u _ hc
        simp only at this
        exact ((eval_potOkF hR hF hc).mp (h x y (by omega) (by omega)
          ((hR.cell x y).mpr hc))).2 i
    · rintro ⟨h1, h2⟩ x y _ _ hin
      have hc := (hR.cell x y).mp hin
      exact (eval_potOkF hR hF hc).mpr ⟨h1 _ hc, fun i => h2 _ ⟨x, y, hc, i, rfl⟩⟩
  rw [htest, ← hsolve]
  constructor
  · -- a solution gives a tiling
    rintro ⟨hfb, g, -, hg⟩
    let H : Point → Int := fun p => (g (p.1.toNat, p.2.toNat) : Int)
    have hcv : ∀ x y : Nat, ∀ i, cval H ((x : Int), (y : Int)) i = (g (cornerN x y i) : Int) := by
      intro x y i
      simp only [cval, H, corner_natCast, Int.toNat_natCast]
    refine ⟨rtile R H, isWangTiling_of_cellOK hloc (fun c hc => ?_)⟩
    obtain ⟨x, y, rfl, -, -, -, -⟩ := exists_natCell hc
    refine (tmplOK_iff (hfb _ hc)).mp (fun t ht happ => ?_)
    have := hg (.diff (cornerN x y t.tgt) (cornerN x y t.src) t.k)
      ⟨x, y, hc, t, ht, happ, rfl, rfl, rfl⟩
    simp only [Con.Holds] at this
    rw [hcv, hcv]
    omega
  · -- a tiling gives a solution
    rintro ⟨tile, ht⟩
    have hfb : ∀ c, wordCells u c → FrameBin (wordCells u) (frameOfWord u) c := by
      intro c hc d hn
      rw [← ((ht c hc).2 d).2 hn]
      obtain ⟨b1, b2, b3, b4⟩ := hbin _ (ht c hc).1
      cases d <;> simp only [WangTile.color] <;> omega
    refine ⟨hfb, ?_⟩
    obtain ⟨H, hH⟩ := exists_cellOK hloc hflat hbin hreg ht
    obtain ⟨H', hH', hbd⟩ := exists_bounded hoff hreg (cellList u) (fun c => mem_cellList.symm)
      hH
    have hL := length_cellList_le u
    refine ⟨fun p => min (H' ((p.1 : Int), (p.2 : Int))).toNat ((pad potPad u).length - 1),
      fun p => Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega), ?_⟩
    intro c hc
    cases c with
    | diff p q k =>
      obtain ⟨x, y, hxy, t, ht', happ, rfl, rfl, rfl⟩ := hc
      have hok := (tmplOK_iff (hfb _ hxy)).mpr (hH' _ hxy) t ht' happ
      have b1 := hbd _ hxy t.tgt
      have b2 := hbd _ hxy t.src
      simp only [cval, corner_natCast] at hok b1 b2
      simp only [Con.Holds]
      have : (u.length : Int) * u.length ≥ ((cellList u).length : Int) := by
        exact_mod_cast hL
      omega
    | par => exact absurd hc id
    | maxle => exact absurd hc id
    | step => exact absurd hc id

/-- **Palettes read from a function on the corners are in P.** If a reader with offsets `0`
or `1` and extra difference conditions describe the tiles of `T`, and the numbers of the edges
are flat for the tiles of `T`, the tiling problem of `T` is in P. -/
theorem wangTiling_inP_of_reader (R : Reader) (ex : Bool → Bool → List (Fin 4 × Fin 4 × Int))
    (T : List WangTile) (hloc : LocalSpec R ex T) (hflat : FlatSpec R T)
    (hbin : ∀ t ∈ T, IsBinary t) (hoff : OffSpec R) : InP (WangTiling T) := by
  have hcheck := inP_of_cellCheckM potPad (solveBody (potRuleF R ex)) potOkF
    (P := fun u => ∀ x y : Nat, x ≤ (pad potPad u).length → y ≤ (pad potPad u).length →
      InSW (relWordM potPad (solveBody (potRuleF R ex)) u) (pad potPad u).length x y →
      potOkF.eval (relWordM potPad (solveBody (potRuleF R ex)) u)
        (extend y (extend x (fun _ => (pad potPad u).length)))) (fun _ => Iff.rfl)
  refine InP.congr (InP.and regionTest_inP (InP.and inP_frameOK hcheck)) (fun u => ?_)
  rw [wangTiling_iff]
  constructor
  · rintro ⟨hreg, hF, hc⟩
    exact ⟨hreg, hF, (pot_check_iff hloc hflat hbin hoff hreg hF).mp hc⟩
  · rintro ⟨hreg, hF, ht⟩
    exact ⟨hreg, hF, (pot_check_iff hloc hflat hbin hoff hreg hF).mpr ht⟩

end Main

end Tiling.Wang4
