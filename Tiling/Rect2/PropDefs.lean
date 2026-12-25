module

public import Tiling.Rect2.ExtLemma
public import Tiling.Rect2.ExtDecomp
public import Tiling.Rect2.GenHigh
public import Tiling.Rect2.BarAlgo
import Lean.Elab.Tactic.Omega

/-!
# Proposed stairs and their tests

Let `D` be a finite set of cells and `R = m × n`, `T = r × s` the two tiles; write `W = m r`. Labels
`β₁` in the first group `⟨H, V | H^m = V^s = 1⟩` and `β₂` in the second group
`⟨h, v | h^r = v^n = 1⟩` are given at the boundary points of `D`; the *normalized second label* at
a point is `β₂(x, y) h^(-x)` (`nlab`).

The *chosen edge* is the east edge at `(xt, yt)`, with `D` below it, whose height (the distance of
its node from the root of the tree of cosets) is maximal among all exterior edges (`TopEdge`). Its
node has the low element `p = β₁(xt, yt) H^(-e)` (`lowElt`), where `H^e` is the last syllable of
`β₁(xt, yt)` if it is a power of `H` (and `e = 0` otherwise); an abscissa `x` is *low* if
`m ∣ x - xt + e`. The copy of `R` whose top contains the chosen edge and whose vertical sides are
low has its left side at `lowR = xt - e`.

A *proposed stair* of `k` runs (`PropOK`) goes from a lower exterior edge at `(xl, y₀)` (with `D`
above it) to the chosen edge. The run `i` is the rectangle `[A i, A i + W) × [ord i, ord (i + 1))`
(`RunCell`), proposed to be tiled by `m` columns of `L i` copies of `T`, where
`ord i = y₀ + s (L 0 + ⋯ + L (i - 1))`. The tests:

* every run lies in `D`, has between `1` and `n - 1` layers, and has a low left end;
* consecutive left ends differ, by less than `W` in absolute value;
* the lower edge lies on the bottom of the first run, the chosen edge on the top of the last run;
* at every exterior horizontal edge on the bottom or the top of a run with left end `A`, the
  first label is `p H^(x - A)` and the normalized second label is the prescribed value
  `pval i = B₀ Z_{A 0}^{L 0} ⋯ Z_{A (i - 1)}^{L (i - 1)}` (`Z_c = h^c v^s h^(-c)`), where `B₀` is
  the normalized second label at the lower edge.

The cells of the runs (`StairCell`) lie in `D`, are tiled by the proposed copies of `T`, form a
connected set, and contain a cell next to a cell outside `D` (the lower edge).

`BVals sizes D o β`: `β` agrees at the boundary points with every labeling, with value `1` at `o`,
of every tiling of `D` by `sizes`. Labels computed by walking along the boundary from `o`
(`BLabels`) have this property (`BLabels.bvals`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

variable {m n r s : Nat}

/-! ### Labels at the chosen edge -/

/-- The normalized second label at the point `(x, y)`: `β₂(x, y) h^(-x)`. -/
def nlab {r n : Nat} (β₂ : Cell → FP r n) (x y : Int) : FP r n := (β₂ (x, y)).hz (-x)

/-- The low element of the horizontal node at the point `(xt, yt)`. -/
def lowElt {m s : Nat} (β₁ : Cell → FP m s) (xt yt : Int) : FP m s :=
  FP.strip true (β₁ (xt, yt))

/-- The low abscissa at the point `(xt, yt)` that is at most `xt` and greater than `xt - m`. -/
def lowR {m s : Nat} (β₁ : Cell → FP m s) (xt yt : Int) : Int :=
  xt - (FP.lastExp true (β₁ (xt, yt)) : Int)

theorem lowElt_eq {m s : Nat} (β₁ : Cell → FP m s) (xt yt : Int) :
    lowElt β₁ xt yt = (β₁ (xt, yt)).hz (-(FP.lastExp true (β₁ (xt, yt)) : Int)) :=
  FP.strip_eq_act true _

theorem lowElt_hz {m s : Nat} (β₁ : Cell → FP m s) (xt yt : Int) :
    (lowElt β₁ xt yt).hz (FP.lastExp true (β₁ (xt, yt)) : Int) = β₁ (xt, yt) := by
  rw [lowElt_eq, FP.hz_add, Int.add_left_neg, FP.hz_zero]

theorem lastExp_lt {m s : Nat} (hm : 0 < m) (g : FP m s) : FP.lastExp true g < m := by
  obtain ⟨w, hw⟩ := g
  cases w with
  | nil => show 0 < m; exact hm
  | cons x w =>
    show (if x.1 = true then x.2 else 0) < m
    by_cases hx : x.1 = true
    · rw [ite_eq_left hx]
      have := hw.2.1
      rw [hx] at this
      exact this
    · rw [ite_eq_right hx]; exact hm

/-! ### Runs and stairs -/

/-- The cell `c` lies in the run `i` of the stair with left ends `A`, numbers of layers `L` and
lowest ordinate `y₀`: the rectangle `[A i, A i + m r) × [ord i, ord (i + 1))`. -/
def RunCell (m r s : Nat) (A : Nat → Int) (L : Nat → Nat) (y₀ : Int) (i : Nat) (c : Cell) :
    Prop :=
  A i ≤ c.1 ∧ c.1 < A i + m * r ∧ ord s y₀ L i ≤ c.2 ∧ c.2 < ord s y₀ L (i + 1)

/-- The cell `c` lies in one of the first `k` runs of the stair. -/
def StairCell (m r s : Nat) (k : Nat) (A : Nat → Int) (L : Nat → Nat) (y₀ : Int) (c : Cell) :
    Prop :=
  ∃ i, i < k ∧ RunCell m r s A L y₀ i c

theorem runCell_iff (A : Nat → Int) (L : Nat → Nat) (y₀ : Int) (i : Nat) (c : Cell) :
    RunCell m r s A L y₀ i c ↔ InRect (m * r) (L i * s) (A i, ord s y₀ L i) c := by
  unfold RunCell InRect
  rw [ord_succ]
  dsimp only
  rw [Int.natCast_mul, Int.natCast_mul, Int.mul_comm (L i : Int) (s : Int)]

theorem stairCell_succ (k : Nat) (A : Nat → Int) (L : Nat → Nat) (y₀ : Int) (c : Cell) :
    StairCell m r s (k + 1) A L y₀ c ↔ StairCell m r s k A L y₀ c ∨ RunCell m r s A L y₀ k c := by
  constructor
  · rintro ⟨i, hi, hc⟩
    by_cases e : i = k
    · subst e; exact Or.inr hc
    · exact Or.inl ⟨i, by omega, hc⟩
  · rintro (⟨i, hi, hc⟩ | hc)
    · exact ⟨i, by omega, hc⟩
    · exact ⟨k, by omega, hc⟩

theorem stairCell_zero (A : Nat → Int) (L : Nat → Nat) (y₀ : Int) (c : Cell) :
    ¬ StairCell m r s 0 A L y₀ c := fun ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _)

/-- The cells of the earlier runs lie below the run `k`. -/
theorem stairCell_below {A : Nat → Int} {L : Nat → Nat} {y₀ : Int} {k : Nat} {c : Cell}
    (h : StairCell m r s k A L y₀ c) : c.2 < ord s y₀ L k := by
  obtain ⟨i, hi, hc⟩ := h
  have := ord_mono s y₀ L (show i + 1 ≤ k by omega)
  have := hc.2.2.2
  omega

/-- The runs of a stair are tiled by the proposed copies of `T`. -/
theorem tileable_stair (hr : 0 < r) (hs : 0 < s) (A : Nat → Int) (L : Nat → Nat) (y₀ : Int) :
    ∀ k, Tileable [(r, s)] (StairCell m r s k A L y₀) := by
  intro k
  induction k with
  | zero => exact tileable_of_empty _ _ (stairCell_zero A L y₀)
  | succ k ih =>
    have hrun : Tileable [(r, s)] (RunCell m r s A L y₀ k) := by
      refine ⟨_, tiling_congr (grid_tiling (k := m) (l := L k) hr hs (A k) (ord s y₀ L k))
        (fun c => ?_)⟩
      rw [runCell_iff, Nat.mul_comm m r]
    refine Tileable.union ih hrun (fun c h1 h2 => ?_) (stairCell_succ k A L y₀)
    have := stairCell_below h1
    have := h2.2.2.1
    omega

/-- The union of consecutive runs that overlap horizontally is connected. -/
theorem connected_stair (hs : 0 < s) (hW : 0 < m * r) {A : Nat → Int} {L : Nat → Nat}
    {y₀ : Int} : ∀ k, (∀ i, i < k → 0 < L i) →
      (∀ i, i + 1 < k → A (i + 1) - A i < m * r ∧ A i - A (i + 1) < m * r) →
      Connected (StairCell m r s k A L y₀) := by
  have hrun : ∀ i, Connected (RunCell m r s A L y₀ i) := by
    intro i c d hc hd
    rw [runCell_iff] at hc hd
    exact (joined_rect _ _ _ c d hc hd).mono (fun z hz => (runCell_iff A L y₀ i z).mpr hz)
  have hW' : (0 : Int) < m * r := by
    have := Int.natCast_mul m r
    omega
  intro k
  induction k with
  | zero => intro _ _ c d hc; exact absurd hc (stairCell_zero A L y₀ c)
  | succ k ih =>
    intro hL hstep
    cases k with
    | zero =>
      intro c d hc hd
      rw [stairCell_succ] at hc hd
      rcases hc with hc | hc
      · exact absurd hc (stairCell_zero A L y₀ c)
      rcases hd with hd | hd
      · exact absurd hd (stairCell_zero A L y₀ d)
      exact (hrun 0 c d hc hd).mono (fun z hz => (stairCell_succ 0 A L y₀ z).mpr (Or.inr hz))
    | succ k =>
      have e : ∀ c, StairCell m r s (k + 1 + 1) A L y₀ c ↔
          StairCell m r s (k + 1) A L y₀ c ∨ RunCell m r s A L y₀ (k + 1) c :=
        stairCell_succ (k + 1) A L y₀
      have hc' : ord s y₀ L k < ord s y₀ L (k + 1) := by
        rw [ord_succ]
        have := Int.mul_pos (show (0 : Int) < s by omega) (show (0 : Int) < L k by
          have := hL k (by omega); omega)
        omega
      have hc'' : ord s y₀ L (k + 1) < ord s y₀ L (k + 1 + 1) := by
        rw [ord_succ s y₀ L (k + 1)]
        have := Int.mul_pos (show (0 : Int) < s by omega) (show (0 : Int) < L (k + 1) by
          have := hL (k + 1) (by omega); omega)
        omega
      have hst := hstep k (by omega)
      have hu := connected_union (ih (fun i hi => hL i (by omega))
          (fun i hi => hstep i (by omega))) (hrun (k + 1))
        (a := (max (A k) (A (k + 1)), ord s y₀ L (k + 1) - 1))
        (b := (max (A k) (A (k + 1)), ord s y₀ L (k + 1)))
        ⟨k, by omega, by unfold RunCell; dsimp only; omega⟩
        (by unfold RunCell; dsimp only; omega)
        (by unfold Adjacent; dsimp only; omega)
      intro c d hc hd
      exact (hu c d ((e c).mp hc) ((e d).mp hd)).mono (fun z hz => (e z).mpr hz)

/-! ### The tests of a proposed stair -/

/-- **A proposed stair passes the tests.** The stair has `k` runs with left ends `A i`, numbers of
layers `L i` and lowest ordinate `y₀`; it goes from the lower exterior edge at `(xl, y₀)` to the
chosen edge at `(xt, yt)`. -/
structure PropOK (m n r s : Nat) (D : Cell → Prop) (β₁ : Cell → FP m s) (β₂ : Cell → FP r n)
    (xt yt xl : Int) (k : Nat) (A : Nat → Int) (L : Nat → Nat) (y₀ : Int) : Prop where
  /-- There is at least one run. -/
  pos : 0 < k
  /-- Every run has between `1` and `n - 1` layers. -/
  len : ∀ i, i < k → 0 < L i ∧ L i < n
  /-- Consecutive left ends differ, by less than `m r` in absolute value. -/
  step : ∀ i, i + 1 < k → A (i + 1) ≠ A i ∧ A (i + 1) - A i < m * r ∧ A i - A (i + 1) < m * r
  /-- Every left end is low. -/
  low : ∀ i, i < k → (m : Int) ∣ A i - xt + FP.lastExp true (β₁ (xt, yt))
  /-- All runs lie in `D`. -/
  cells : ∀ i, i < k → ∀ x y, A i ≤ x → x < A i + m * r → ord s y₀ L i ≤ y →
    y < ord s y₀ L (i + 1) → D (x, y)
  /-- The lower edge lies on the bottom of the first run, with a cell outside `D` below it. -/
  lo : A 0 ≤ xl ∧ xl < A 0 + m * r ∧ ¬ D (xl, y₀ - 1)
  /-- The chosen edge lies on the top of the last run. -/
  hi : A (k - 1) ≤ xt ∧ xt < A (k - 1) + m * r ∧ ord s y₀ L k = yt
  /-- The labels at the exterior edges on the top of a run. -/
  top : ∀ i, i < k → ∀ x, A i ≤ x → x < A i + m * r → ¬ D (x, ord s y₀ L (i + 1)) →
    β₁ (x, ord s y₀ L (i + 1)) = (lowElt β₁ xt yt).hz (x - A i) ∧
    nlab β₂ x (ord s y₀ L (i + 1)) = pval s (nlab β₂ xl y₀) A L (i + 1)
  /-- The labels at the exterior edges on the bottom of a run. -/
  bot : ∀ i, i < k → ∀ x, A i ≤ x → x < A i + m * r → ¬ D (x, ord s y₀ L i - 1) →
    β₁ (x, ord s y₀ L i) = (lowElt β₁ xt yt).hz (x - A i) ∧
    nlab β₂ x (ord s y₀ L i) = pval s (nlab β₂ xl y₀) A L i

namespace PropOK

variable {D : Cell → Prop} {β₁ : Cell → FP m s} {β₂ : Cell → FP r n} {xt yt xl : Int} {k : Nat}
  {A : Nat → Int} {L : Nat → Nat} {y₀ : Int}

/-- The cells of a stair that passes the tests lie in `D`. -/
theorem mem (h : PropOK m n r s D β₁ β₂ xt yt xl k A L y₀) {c : Cell}
    (hc : StairCell m r s k A L y₀ c) : D c := by
  obtain ⟨i, hi, h1, h2, h3, h4⟩ := hc
  exact h.cells i hi c.1 c.2 h1 h2 h3 h4

/-- The lower edge: the cell above it belongs to the stair, the cell below it lies outside `D`. -/
theorem lower (h : PropOK m n r s D β₁ β₂ xt yt xl k A L y₀) (hs : 0 < s) :
    StairCell m r s k A L y₀ (xl, y₀) ∧ ¬ D (xl, y₀ - 1) := by
  refine ⟨⟨0, h.pos, h.lo.1, h.lo.2.1, ?_, ?_⟩, h.lo.2.2⟩
  · exact Int.le_refl _
  · show y₀ < ord s y₀ L 0 + s * L 0
    have := Int.mul_pos (show (0 : Int) < s by omega)
      (show (0 : Int) < L 0 by have := (h.len 0 h.pos).1; omega)
    show y₀ < y₀ + s * L 0
    omega

/-- The cells of a stair that passes the tests form a connected set. -/
theorem connected (h : PropOK m n r s D β₁ β₂ xt yt xl k A L y₀) (hm : 0 < m) (hr : 0 < r)
    (hs : 0 < s) : Connected (StairCell m r s k A L y₀) :=
  connected_stair hs (Nat.mul_pos hm hr) k (fun i hi => (h.len i hi).1)
    (fun i hi => ⟨(h.step i hi).2.1, (h.step i hi).2.2⟩)

end PropOK

/-! ### The chosen edge and the boundary values -/

/-- **The chosen edge.** The east edge at `(xt, yt)` is exterior with `D` below it, and its height
for the root of kind `ρ` is maximal among the heights of all exterior edges of `D`. -/
structure TopEdge {m s : Nat} (ρ : Bool) (D : Cell → Prop) (β₁ : Cell → FP m s) (xt yt : Int) :
    Prop where
  /-- The cell below the edge belongs to `D`. -/
  below : D (xt, yt - 1)
  /-- The cell above the edge does not belong to `D`. -/
  above : ¬ D (xt, yt)
  /-- The heights of the horizontal exterior edges are at most the height of the edge. -/
  maxE : ∀ x y, ExtE D x y → htE ρ β₁ x y ≤ htE ρ β₁ xt yt
  /-- The heights of the vertical exterior edges are at most the height of the edge. -/
  maxN : ∀ x y, ExtN D x y → htN ρ β₁ x y ≤ htE ρ β₁ xt yt

/-- `β` gives the values at the boundary points of every labeling, with value `1` at `o`, of every
tiling of `D` by rectangles with sizes in `sizes`. -/
def BVals {a b : Nat} (sizes : List (Nat × Nat)) (D : Cell → Prop) (o : Cell)
    (β : Cell → FP a b) : Prop :=
  ∀ (placed : List (Nat × Nat × Cell)) (lam : Cell → FP a b), IsRectTiling sizes D placed →
    IsLabeling D placed lam → lam o = FP.one → ∀ x y, IsBoundaryPoint D x y → lam (x, y) = β (x, y)

/-- Labels computed by walking along the boundary from `o` are boundary values of every
labeling with value `1` at `o`. -/
theorem BLabels.bvals {a b : Nat} {sizes : List (Nat × Nat)} {D : Cell → Prop} {o : Cell}
    {β : Cell → FP a b} (h : BLabels D o β) : BVals sizes D o β := by
  intro placed lam hT hl ho x y hp
  obtain ⟨l, h1, h2, h3⟩ := h x y hp
  have key : ∀ (l : List (Cell × FP a b)) (e e' : Cell × FP a b), l.head? = some e →
      l.getLast? = some e' →
      (∀ st, st ∈ Topo.steps l → Topo.BEdge D st.1.1 st.2.1 ∧
        st.2.2 = bmove st.1.1 st.2.1 st.1.2) →
      lam e.1 = e.2 → lam e'.1 = e'.2 := by
    intro l
    induction l with
    | nil => intro e e' he; simp at he
    | cons c l ih =>
      intro e e' he he' hst hl0
      simp only [List.head?_cons, Option.some.injEq] at he
      subst he
      cases l with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at he'
        subst he'
        exact hl0
      | cons d l =>
        have hcd := hst (c, d) (by rw [Topo.steps_cons_cons]; exact List.mem_cons_self)
        have hd : lam d.1 = d.2 := by rw [hl.bEdge hT hcd.1, hl0, ← hcd.2]
        exact ih d e' rfl (by rw [List.getLast?_cons_cons] at he'; exact he')
          (fun st hs => hst st (by rw [Topo.steps_cons_cons]; exact List.mem_cons_of_mem _ hs)) hd
  exact key l (o, FP.one) ((x, y), β (x, y)) h1 h2 h3 ho

/-- The left end of an exterior east edge is a boundary point. -/
theorem isBoundaryPoint_of_extE {D : Cell → Prop} {x y : Int} (h : ExtE D x y) :
    IsBoundaryPoint D x y := by
  unfold IsBoundaryPoint IsPoint IsInner
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Or.inl h1, fun h => h2 h.2.2.2⟩
  · exact ⟨Or.inr (Or.inr (Or.inr h2)), fun h => h1 h.1⟩

/-- The lower end of an exterior north edge is a boundary point. -/
theorem isBoundaryPoint_of_extN {D : Cell → Prop} {x y : Int} (h : ExtN D x y) :
    IsBoundaryPoint D x y := by
  unfold IsBoundaryPoint IsPoint IsInner
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Or.inl h1, fun h => h2 h.2.1⟩
  · exact ⟨Or.inr (Or.inl h2), fun h => h1 h.1⟩

/-- The height of the chosen edge is at least `1`. -/
theorem TopEdge.one_le {ρ : Bool} {D : Cell → Prop} {β₁ : Cell → FP m s} {xt yt : Int}
    (h : TopEdge ρ D β₁ xt yt) (hfin : ∃ cells : List Cell, ∀ c, D c → c ∈ cells) :
    1 ≤ htE ρ β₁ xt yt := by
  obtain ⟨x, y, hxy⟩ := exists_ext_pos ρ β₁ hfin ⟨_, h.below⟩
  rcases hxy with ⟨he, hp⟩ | ⟨he, hp⟩
  · have := h.maxE x y he; omega
  · have := h.maxN x y he; omega

end Tiling.Rect2
