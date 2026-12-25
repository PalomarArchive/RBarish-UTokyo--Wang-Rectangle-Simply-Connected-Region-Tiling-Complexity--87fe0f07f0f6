module

public import Tiling.Rect2.MachGreedy
import Lean.Elab.Tactic.Omega

/-!
# Tilings by one rectangle are decided in polynomial time

The machine for the rectangle `a × b` computes the row pieces and the column pieces of the set
of the input (`AX`, `AY`) as one relation of quadruples by one stage of a monotone rule
(`anchorBody`): the quadruple `(0, px, x, y)` says `AX a S px (x, y)` and the quadruple
`(1, py, x, y)` says `AY b S py (x, y)` (`anchor_exact`). Then every cell is tested by a formula
(`AnchorOKW`), which says that the rectangle at the anchor of the cell lies in the set and that
its cells have the same anchor. By the characterization of tilings by one rectangle, the
language `TileLang [(a, b)]` is in P for all sizes (`inP_tileLang_one`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Finite conjunctions -/

theorem eval_allOf_range {k : Nat} (f : Nat → Fm k) (N : Nat) (w : Word) (env : Env k) :
    (Fm.allOf ((List.range N).map f)).eval w env ↔ ∀ i, i < N → (f i).eval w env := by
  rw [Fm.eval_allOf]
  constructor
  · intro h i hi
    exact h _ (List.mem_map_of_mem (List.mem_range.mpr hi))
  · intro h g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    exact h i (List.mem_range.mp hi)

theorem eval_anyOf_range {k : Nat} (f : Nat → Fm k) (N : Nat) (w : Word) (env : Env k) :
    (Fm.anyOf ((List.range N).map f)).eval w env ↔ ∃ i, i < N ∧ (f i).eval w env := by
  rw [Fm.eval_anyOf]
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    exact ⟨i, List.mem_range.mp hi, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨f i, List.mem_map_of_mem (List.mem_range.mpr hi), h⟩

/-- The set of a word is finite. -/
theorem isFinite_wordCells (u : Word) : IsFinite (wordCells u) :=
  ⟨boxCells u.length, fun c hc => (mem_boxCells u.length c).mpr (by
    have := wordCells_bound u c hc
    unfold InBox
    omega)⟩

/-! ## The rule -/

/-- The rule of the row pieces at the quadruple `(0, p, x, y)`. -/
def AXRuleW (a : Nat) (w : Word) (n p x y : Nat) : Prop :=
  (p = x ∧ InSW w n x y ∧ OutSW w n (x - 1) y) ∨
  (1 ≤ x ∧ InSW w n x y ∧ CBit w n 0 p (x - 1) y ∧ x < p + a) ∨
  (1 ≤ x ∧ p = x ∧ InSW w n x y ∧ ∃ q, q < n + 1 ∧ CBit w n 0 q (x - 1) y ∧ x = q + a)

/-- The rule of the column pieces at the quadruple `(1, p, x, y)`. -/
def AYRuleW (b : Nat) (w : Word) (n p x y : Nat) : Prop :=
  (p = y ∧ InSW w n x y ∧ OutSW w n x (y - 1)) ∨
  (1 ≤ y ∧ InSW w n x y ∧ CBit w n 1 p x (y - 1) ∧ y < p + b) ∨
  (1 ≤ y ∧ p = y ∧ InSW w n x y ∧ ∃ q, q < n + 1 ∧ CBit w n 1 q x (y - 1) ∧ y = q + b)

section formulas

variable {k : Nat}

/-- The formula of `AXRuleW`. -/
def axRuleF (a : Nat) (n p x y : NumExpr k) : Fm k :=
  .or (.and (Fm.eq p x) (.and (inSF n x y) (outSF n (.sub x (.const 1)) y)))
    (.or (.and (.le (.const 1) x) (.and (inSF n x y)
        (.and (relF n (.const 0) p (.sub x (.const 1)) y) (Fm.lt x (.add p (.const a))))))
      (.and (.le (.const 1) x) (.and (Fm.eq p x) (.and (inSF n x y)
        (.ex (.add n (.const 1)) (.and (relF n.lift (.const 0) (.var 0) (.sub x.lift (.const 1))
          y.lift) (Fm.eq x.lift (.add (.var 0) (.const a)))))))))

/-- The formula of `AYRuleW`. -/
def ayRuleF (b : Nat) (n p x y : NumExpr k) : Fm k :=
  .or (.and (Fm.eq p y) (.and (inSF n x y) (outSF n x (.sub y (.const 1)))))
    (.or (.and (.le (.const 1) y) (.and (inSF n x y)
        (.and (relF n (.const 1) p x (.sub y (.const 1))) (Fm.lt y (.add p (.const b))))))
      (.and (.le (.const 1) y) (.and (Fm.eq p y) (.and (inSF n x y)
        (.ex (.add n (.const 1)) (.and (relF n.lift (.const 1) (.var 0) x.lift
          (.sub y.lift (.const 1))) (Fm.eq y.lift (.add (.var 0) (.const b)))))))))

theorem eval_axRuleF (a : Nat) (w : Word) (n p x y : NumExpr k) (env : Env k) :
    (axRuleF a n p x y).eval w env ↔
      AXRuleW a w (n.eval env) (p.eval env) (x.eval env) (y.eval env) := by
  simp only [axRuleF, AXRuleW, Fm.eval_or, Fm.eval_and, Fm.eval_eq, Fm.eval_le, Fm.eval_lt,
    eval_inSF, eval_outSF, eval_relF, Fm.eval_ex, NumExpr.eval, NumExpr.eval_lift, extend_zero]

theorem eval_ayRuleF (b : Nat) (w : Word) (n p x y : NumExpr k) (env : Env k) :
    (ayRuleF b n p x y).eval w env ↔
      AYRuleW b w (n.eval env) (p.eval env) (x.eval env) (y.eval env) := by
  simp only [ayRuleF, AYRuleW, Fm.eval_or, Fm.eval_and, Fm.eval_eq, Fm.eval_le, Fm.eval_lt,
    eval_inSF, eval_outSF, eval_relF, Fm.eval_ex, NumExpr.eval, NumExpr.eval_lift, extend_zero]

end formulas

/-- **The rule of the anchors**, in the variables `y`, `x`, `p`, `ph` and `n`. -/
def anchorBody (a b : Nat) : Fm 5 :=
  .or (.and (Fm.eq (.var 3) (.const 0)) (axRuleF a (.var 4) (.var 2) (.var 1) (.var 0)))
    (.and (Fm.eq (.var 3) (.const 1)) (ayRuleF b (.var 4) (.var 2) (.var 1) (.var 0)))

theorem eval_anchorBody (a b : Nat) (w : Word) (n ph p x y : Nat) :
    (anchorBody a b).eval w (extend y (extend x (extend p (extend ph (fun _ => n))))) ↔
      (ph = 0 ∧ AXRuleW a w n p x y) ∨ (ph = 1 ∧ AYRuleW b w n p x y) := by
  simp only [anchorBody, Fm.eval_or, Fm.eval_and, Fm.eval_eq, eval_axRuleF, eval_ayRuleF,
    NumExpr.eval, extend_zero, extend_at_one, extend_at_two, extend_at_three, extend_at_four]

/-! ## Exactness -/

/-- The meaning of the quadruples of the relation of the anchors. -/
def AnchorSem (a b : Nat) (u : Word) (ph p x y : Nat) : Prop :=
  (ph = 0 ∧ AX a (wordCells u) (p : Int) ((x : Int), (y : Int))) ∨
  (ph = 1 ∧ AY b (wordCells u) (p : Int) ((x : Int), (y : Int)))

theorem natCast_sub_one {x : Nat} (h : 1 ≤ x) : ((x - 1 : Nat) : Int) = (x : Int) - 1 := by omega

section exact

variable {a b k : Nat} {u w : Word}

theorem axCBit_of_AX (hw : Staged quadsM (pad (.const k) u) w)
    (hcl : ∀ ph p x y, ph ≤ (pad (.const k) u).length → p ≤ (pad (.const k) u).length →
      x ≤ (pad (.const k) u).length → y ≤ (pad (.const k) u).length →
      (anchorBody a b).eval w (extend y (extend x (extend p (extend ph
        (fun _ => (pad (.const k) u).length))))) → CBit w (pad (.const k) u).length ph p x y)
    {px : Int} {c : Cell} (h : AX a (wordCells u) px c) :
    ∀ p x y : Nat, px = p → c = ((x : Int), (y : Int)) →
      CBit w (pad (.const k) u).length 0 p x y := by
  have hn := length_pad_const k u
  have hcell := inSW_of_staged hw
  have bnd : ∀ {x y : Nat}, wordCells u ((x : Int), (y : Int)) → 1 ≤ x ∧ 1 ≤ y ∧ x < u.length ∧
      y < u.length := fun hc => by have := wordCells_bound u _ hc; dsimp only at this; omega
  induction h with
  | @start c hS hnS =>
    intro p x y hp hc
    subst hc
    have hb := bnd hS
    apply hcl 0 p x y (by omega) (by omega) (by omega) (by omega)
    rw [eval_anchorBody]
    refine Or.inl ⟨rfl, Or.inl ⟨by dsimp only at hp; omega, (hcell x y).mpr hS, ?_⟩⟩
    rw [outSW_iff hw, natCast_sub_one hb.1]
    exact hnS
  | @cont px c h' hS hlt ih =>
    intro p x y hp hc
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    dsimp only at h1 h2
    have hS' : wordCells u ((x : Int), (y : Int)) := by rw [← hc]; exact hS
    have hb := bnd hS'
    have hst : wordCells u ((p : Int), (y : Int)) := by
      have := AX.start_mem h'
      rw [hp, h2] at this
      exact this
    have hb' := bnd hst
    have hprev := ih p (x - 1) y hp (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    apply hcl 0 p x y (by omega) (by omega) (by omega) (by omega)
    rw [eval_anchorBody]
    exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨by omega, (hcell x y).mpr hS', hprev, by omega⟩)⟩
  | @next px c h' hS heq ih =>
    intro p x y hp hc
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    dsimp only at h1 h2
    have hS' : wordCells u ((x : Int), (y : Int)) := by rw [← hc]; exact hS
    have hb := bnd hS'
    have hst := AX.start_mem h'
    have hb' := bnd (x := px.toNat) (y := y) (by
      rw [show ((px.toNat : Nat) : Int) = px by have := (wordCells_bound u _ hst).1; omega,
        show ((y : Nat) : Int) = c.2 by omega]; exact hst)
    have hprev := ih px.toNat (x - 1) y (by omega)
      (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    apply hcl 0 p x y (by omega) (by omega) (by omega) (by omega)
    rw [eval_anchorBody]
    refine Or.inl ⟨rfl, Or.inr (Or.inr ⟨by omega, by omega, (hcell x y).mpr hS',
      px.toNat, by omega, hprev, by omega⟩)⟩

theorem ayCBit_of_AY (hw : Staged quadsM (pad (.const k) u) w)
    (hcl : ∀ ph p x y, ph ≤ (pad (.const k) u).length → p ≤ (pad (.const k) u).length →
      x ≤ (pad (.const k) u).length → y ≤ (pad (.const k) u).length →
      (anchorBody a b).eval w (extend y (extend x (extend p (extend ph
        (fun _ => (pad (.const k) u).length))))) → CBit w (pad (.const k) u).length ph p x y)
    {py : Int} {c : Cell} (h : AX b (Topo.transpose (wordCells u)) py c) :
    ∀ p x y : Nat, py = p → c = ((y : Int), (x : Int)) →
      CBit w (pad (.const k) u).length 1 p x y := by
  have hn := length_pad_const k u
  have hcell := inSW_of_staged hw
  have bnd : ∀ {x y : Nat}, wordCells u ((x : Int), (y : Int)) → 1 ≤ x ∧ 1 ≤ y ∧ x < u.length ∧
      y < u.length := fun hc => by have := wordCells_bound u _ hc; dsimp only at this; omega
  induction h with
  | @start c hS hnS =>
    intro p x y hp hc
    subst hc
    have hb := bnd hS
    apply hcl 1 p x y (by omega) (by omega) (by omega) (by omega)
    rw [eval_anchorBody]
    refine Or.inr ⟨rfl, Or.inl ⟨by dsimp only at hp; omega, (hcell x y).mpr hS, ?_⟩⟩
    rw [outSW_iff hw, natCast_sub_one hb.2.1]
    exact hnS
  | @cont py c h' hS hlt ih =>
    intro p x y hp hc
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    dsimp only at h1 h2
    have hS' : wordCells u ((x : Int), (y : Int)) := by
      have : Topo.transpose (wordCells u) ((y : Int), (x : Int)) := by rw [← hc]; exact hS
      exact this
    have hb := bnd hS'
    have hprev := ih p x (y - 1) hp (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    have hst := AX.start_mem h'
    have hb' := bnd (x := x) (y := p) (by
      have : Topo.transpose (wordCells u) ((p : Int), (x : Int)) := by
        rw [← hp, show ((x : Nat) : Int) = c.2 by omega]; exact hst
      exact this)
    apply hcl 1 p x y (by omega) (by omega) (by omega) (by omega)
    rw [eval_anchorBody]
    exact Or.inr ⟨rfl, Or.inr (Or.inl ⟨by omega, (hcell x y).mpr hS', hprev, by omega⟩)⟩
  | @next py c h' hS heq ih =>
    intro p x y hp hc
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    dsimp only at h1 h2
    have hS' : wordCells u ((x : Int), (y : Int)) := by
      have : Topo.transpose (wordCells u) ((y : Int), (x : Int)) := by rw [← hc]; exact hS
      exact this
    have hb := bnd hS'
    have hst := AX.start_mem h'
    have hb' := bnd (x := x) (y := py.toNat) (by
      have hst' : wordCells u (c.2, py) := hst
      have := (wordCells_bound u _ hst').2.2.1
      have : Topo.transpose (wordCells u) (((py.toNat : Nat) : Int), (x : Int)) := by
        rw [show ((py.toNat : Nat) : Int) = py by omega, show ((x : Nat) : Int) = c.2 by omega]
        exact hst
      exact this)
    have hprev := ih py.toNat x (y - 1) (by omega)
      (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    apply hcl 1 p x y (by omega) (by omega) (by omega) (by omega)
    rw [eval_anchorBody]
    refine Or.inr ⟨rfl, Or.inr (Or.inr ⟨by omega, by omega, (hcell x y).mpr hS',
      py.toNat, by omega, hprev, by omega⟩)⟩

/-- **The relation of the stage consists of the row pieces and the column pieces.** -/
theorem anchor_exact (k : Nat) (u : Word) {ph p x y : Nat}
    (hph : ph ≤ (pad (.const k) u).length) (hp : p ≤ (pad (.const k) u).length)
    (hx : x ≤ (pad (.const k) u).length) (hy : y ≤ (pad (.const k) u).length) :
    CBit (relWord k (anchorBody a b) u) (pad (.const k) u).length ph p x y ↔
      AnchorSem a b u ph p x y := by
  refine relStage_exact (anchorBody a b) _ (AnchorSem a b u) ?_ ?_ hph hp hx hy
  · intro w hw hs ph p x y _ _ _ _ hbody
    have hcell := inSW_of_staged hw
    rw [eval_anchorBody] at hbody
    rcases hbody with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
    · refine Or.inl ⟨rfl, ?_⟩
      rcases hr with ⟨rfl, hin, hout⟩ | ⟨hx1, hin, hbit, hlt⟩ | ⟨hx1, hpx, hin, q, hq, hbit, heq⟩
      · have hS := (hcell _ _).mp hin
        have hb := (wordCells_bound u _ hS)
        dsimp only at hb
        rw [outSW_iff hw, natCast_sub_one (by omega)] at hout
        exact AX.start hS hout
      · have hS := (hcell _ _).mp hin
        rcases hs 0 p (x - 1) y (by omega) (by omega) (by omega) (by omega) hbit with
          ⟨_, hprev⟩ | ⟨h, _⟩
        · rw [natCast_sub_one hx1] at hprev
          have := AX.cont hprev (by dsimp only; rw [show (x : Int) - 1 + 1 = x by omega]; exact hS)
            (by dsimp only; omega)
          rwa [show ((x : Int) - 1 + 1, ((x - 1, (y : Int)) : Cell).2) =
            ((x : Int), (y : Int)) from Prod.ext (by dsimp only; omega) rfl] at this
        · omega
      · rw [hpx]
        have hS := (hcell _ _).mp hin
        rcases hs 0 q (x - 1) y (by omega) (by omega) (by omega) (by omega) hbit with
          ⟨_, hprev⟩ | ⟨h, _⟩
        · rw [natCast_sub_one hx1] at hprev
          have := AX.next hprev (by dsimp only; rw [show (x : Int) - 1 + 1 = x by omega]; exact hS)
            (by dsimp only; omega)
          rwa [show ((x : Int) - 1 + 1, ((x - 1, (y : Int)) : Cell).2) =
            ((x : Int), (y : Int)) from Prod.ext (by dsimp only; omega) rfl,
            show ((x : Int) - 1 + 1) = (x : Int) by omega] at this
        · omega
    · refine Or.inr ⟨rfl, ?_⟩
      rcases hr with ⟨rfl, hin, hout⟩ | ⟨hy1, hin, hbit, hlt⟩ | ⟨hy1, hpy, hin, q, hq, hbit, heq⟩
      · have hS := (hcell _ _).mp hin
        have hb := (wordCells_bound u _ hS)
        dsimp only at hb
        rw [outSW_iff hw, natCast_sub_one (by omega)] at hout
        exact AY.start hS hout
      · have hS := (hcell _ _).mp hin
        rcases hs 1 p x (y - 1) (by omega) (by omega) (by omega) (by omega) hbit with
          ⟨h, _⟩ | ⟨_, hprev⟩
        · omega
        · rw [natCast_sub_one hy1] at hprev
          have := AY.cont hprev (by dsimp only; rw [show (y : Int) - 1 + 1 = y by omega]; exact hS)
            (by dsimp only; omega)
          rwa [show ((((x : Int), (y : Int) - 1) : Cell).1, (y : Int) - 1 + 1) =
            ((x : Int), (y : Int)) from Prod.ext rfl (by dsimp only; omega)] at this
      · rw [hpy]
        have hS := (hcell _ _).mp hin
        rcases hs 1 q x (y - 1) (by omega) (by omega) (by omega) (by omega) hbit with
          ⟨h, _⟩ | ⟨_, hprev⟩
        · omega
        · rw [natCast_sub_one hy1] at hprev
          have := AY.next hprev (by dsimp only; rw [show (y : Int) - 1 + 1 = y by omega]; exact hS)
            (by dsimp only; omega)
          rwa [show ((((x : Int), (y : Int) - 1) : Cell).1, (y : Int) - 1 + 1) =
            ((x : Int), (y : Int)) from Prod.ext rfl (by dsimp only; omega),
            show ((y : Int) - 1 + 1) = (y : Int) by omega] at this
  · intro w hw hcl ph p x y _ _ _ _ hsem
    rcases hsem with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact axCBit_of_AX hw hcl h p x y rfl rfl
    · exact ayCBit_of_AY hw hcl h p x y rfl rfl

end exact

/-! ## The test of the cells -/

/-- The cell `(px + i, py + j)` of the rectangle at the anchor `(px, py)` belongs to the set
and has the anchor `(px, py)`. -/
def RectCellW (w : Word) (n px py i j : Nat) : Prop :=
  px + i ≤ n ∧ py + j ≤ n ∧ InSW w n (px + i) (py + j) ∧ CBit w n 0 px (px + i) (py + j) ∧
    CBit w n 1 py (px + i) (py + j)

/-- The test of the cell `(x, y)` on the word of the stage. -/
def AnchorOKW (a b : Nat) (w : Word) (n x y : Nat) : Prop :=
  ∃ px, px < n + 1 ∧ ∃ py, py < n + 1 ∧ CBit w n 0 px x y ∧ CBit w n 1 py x y ∧
    ∀ i, i < a → ∀ j, j < b → RectCellW w n px py i j

section formulas

variable {k : Nat}

/-- The formula of `RectCellW`. -/
def rectCellF (n px py : NumExpr k) (i j : Nat) : Fm k :=
  .and (.le (.add px (.const i)) n) (.and (.le (.add py (.const j)) n)
    (.and (inSF n (.add px (.const i)) (.add py (.const j)))
      (.and (relF n (.const 0) px (.add px (.const i)) (.add py (.const j)))
        (relF n (.const 1) py (.add px (.const i)) (.add py (.const j))))))

theorem eval_rectCellF (w : Word) (n px py : NumExpr k) (i j : Nat) (env : Env k) :
    (rectCellF n px py i j).eval w env ↔
      RectCellW w (n.eval env) (px.eval env) (py.eval env) i j := by
  simp only [rectCellF, RectCellW, Fm.eval_and, Fm.eval_le, eval_inSF, eval_relF, NumExpr.eval]

end formulas

/-- The formula of the test of a cell, in the variables `y`, `x` and `n`. -/
def anchorOKF (a b : Nat) : Fm 3 :=
  .ex (.add (.var 2) (.const 1)) (.ex (.add (.var 3) (.const 1))
    (.and (relF (.var 4) (.const 0) (.var 1) (.var 3) (.var 2))
      (.and (relF (.var 4) (.const 1) (.var 0) (.var 3) (.var 2))
        (Fm.allOf ((List.range a).map fun i => Fm.allOf ((List.range b).map fun j =>
          rectCellF (.var 4) (.var 1) (.var 0) i j))))))

theorem eval_anchorOKF (a b : Nat) (w : Word) (n x y : Nat) :
    (anchorOKF a b).eval w (extend y (extend x (fun _ => n))) ↔ AnchorOKW a b w n x y := by
  simp only [anchorOKF, AnchorOKW, Fm.eval_ex, Fm.eval_and, eval_relF, eval_allOf_range,
    eval_rectCellF, NumExpr.eval, extend_zero, extend_at_one, extend_at_two, extend_at_three,
    extend_at_four]

/-- **The test of a cell is the test of anchors.** -/
theorem anchorOKW_iff {a b : Nat} (u : Word) {x y : Nat}
    (hc : wordCells u ((x : Int), (y : Int))) :
    AnchorOKW a b (relWord 0 (anchorBody a b) u) (pad (.const 0) u).length x y ↔
      AnchorOK a b (wordCells u) ((x : Int), (y : Int)) := by
  have hn := length_pad_const 0 u
  have hb0 := wordCells_bound u _ hc
  dsimp only at hb0
  have ex := fun {ph p x y : Nat} (h1 : ph ≤ (pad (.const 0) u).length)
    (h2 : p ≤ (pad (.const 0) u).length) (h3 : x ≤ (pad (.const 0) u).length)
    (h4 : y ≤ (pad (.const 0) u).length) => anchor_exact (a := a) (b := b) 0 u h1 h2 h3 h4
  have hcell := inSW_relWord 0 (anchorBody a b) u
  constructor
  · rintro ⟨px, hpx, py, hpy, h1, h2, hall⟩
    rcases (ex (by omega) (by omega) (by omega) (by omega)).mp h1 with ⟨_, h1⟩ | ⟨h, _⟩
    · rcases (ex (by omega) (by omega) (by omega) (by omega)).mp h2 with ⟨h, _⟩ | ⟨_, h2⟩
      · omega
      · refine ⟨px, py, h1, h2, fun i j hi hj => ?_⟩
        obtain ⟨b1, b2, hin, r1, r2⟩ := hall i hi j hj
        have hS := (hcell _ _).mp hin
        rcases (ex (by omega) (by omega) b1 b2).mp r1 with ⟨_, r1⟩ | ⟨h, _⟩
        · rcases (ex (by omega) (by omega) b1 b2).mp r2 with ⟨h, _⟩ | ⟨_, r2⟩
          · omega
          · push_cast at hS r1 r2
            exact ⟨hS, r1, r2⟩
        · omega
    · omega
  · rintro ⟨px, py, h1, h2, hall⟩
    have s1 := (wordCells_bound u _ (AX.start_mem h1))
    have s2 := (wordCells_bound u _ (AY.start_mem h2))
    dsimp only at s1 s2
    refine ⟨px.toNat, by omega, py.toNat, by omega, ?_, ?_, fun i hi j hj => ?_⟩
    · refine (ex (by omega) (by omega) (by omega) (by omega)).mpr (Or.inl ⟨rfl, ?_⟩)
      rwa [show ((px.toNat : Nat) : Int) = px by omega]
    · refine (ex (by omega) (by omega) (by omega) (by omega)).mpr (Or.inr ⟨rfl, ?_⟩)
      rwa [show ((py.toNat : Nat) : Int) = py by omega]
    · obtain ⟨hS, r1, r2⟩ := hall i j hi hj
      have e : ((px + (i : Int), py + (j : Int)) : Cell) =
          (((px.toNat + i : Nat) : Int), ((py.toNat + j : Nat) : Int)) :=
        Prod.ext (by dsimp only; omega) (by dsimp only; omega)
      rw [e] at hS r1 r2
      have s3 := wordCells_bound u _ hS
      dsimp only at s3
      refine ⟨by omega, by omega, (hcell _ _).mpr hS, ?_, ?_⟩
      · refine (ex (by omega) (by omega) (by omega) (by omega)).mpr (Or.inl ⟨rfl, ?_⟩)
        rwa [show ((px.toNat : Nat) : Int) = px by omega]
      · refine (ex (by omega) (by omega) (by omega) (by omega)).mpr (Or.inr ⟨rfl, ?_⟩)
        rwa [show ((py.toNat : Nat) : Int) = py by omega]

/-! ## Membership in P -/

/-- The words without cells form a language in P. -/
theorem inP_noCell : InP (fun u : Word => ∀ c, ¬ wordCells u c) := by
  apply InP.congr (InP.compl inP_someCell)
  intro u
  constructor
  · intro h c hc
    obtain ⟨x, y, rfl, -⟩ := exists_natCast_of_wordCells hc
    exact h ⟨x, y, (wordCells_natCast u x y).mp hc⟩
  · rintro h ⟨x, y, hxy⟩
    exact h _ ((wordCells_natCast u x y).mpr hxy)

/-- **Tilings by one rectangle are decided in polynomial time**, for all sizes. -/
theorem inP_tileLang_one (a b : Nat) : InP (TileLang [(a, b)]) := by
  by_cases hab : 0 < a ∧ 0 < b
  · apply inP_of_cellCheck 0 (anchorBody a b) (anchorOKF a b)
    intro u
    unfold TileLang
    rw [tileable_one_iff_anchorOK hab.1 hab.2 (posCells_wordCells u) (isFinite_wordCells u)]
    have hn := length_pad_const 0 u
    constructor
    · intro h x y _ _ hin
      rw [eval_anchorOKF]
      have hc := (inSW_relWord 0 (anchorBody a b) u x y).mp hin
      exact (anchorOKW_iff u hc).mpr (h _ hc)
    · intro h c hc
      obtain ⟨x, y, rfl, _, _, hx, hy⟩ := exists_natCast_of_wordCells hc
      have := h x y (by omega) (by omega) ((inSW_relWord 0 (anchorBody a b) u x y).mpr hc)
      rw [eval_anchorOKF] at this
      exact (anchorOKW_iff u hc).mp this
  · apply InP.congr inP_noCell
    intro u
    unfold TileLang
    constructor
    · intro h
      exact tileable_of_empty _ _ h
    · rintro ⟨placed, hp⟩ c
      exact not_mem_of_zero a b hab hp c

end Tiling.Rect2
