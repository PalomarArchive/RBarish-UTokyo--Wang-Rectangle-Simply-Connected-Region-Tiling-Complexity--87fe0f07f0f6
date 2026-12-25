module

public import Tiling.Rect2.ProcLayers
import Lean.Elab.Tactic.Omega

/-!
# The search for a proposed stair, and one round in normal position as a function

For a lower exterior edge `(xl, yl)` (with `D` above it) the search (`searchFrom`) computes the
normalized second labels `B₀` at the lower edge and `B_hi` at the chosen edge, and the
decomposition of `B₀⁻¹ B_hi` as `Z_{c₁}^{L₁} ⋯ Z_{c_k}^{L_k}` with colors in `[0, r)`, consecutive
colors distinct and `0 < L_j < n` (`zdecompS`); this fixes the colors and the numbers of layers of
the runs. If the total height `s (L₁ + ⋯ + L_k)` is the difference of the ordinates, the layered
search (`Layers.reach`) looks for left ends, and a reachable left end of the last layer under the
chosen edge gives a proposal (`Layers.back`).

* `searchFrom_sound`: a found proposal passes the tests;
* `searchFrom_complete`: if a proposal from the lower edge passes the tests, the search finds one;
  the colors and the numbers of layers of every proposal that passes the tests are those of the
  decomposition, which is unique.

`nround` is one round in normal position: it tries all lower edges (`nsearch`), removes the cells
of the stair found, or else the copy of `R` at `(lowR, yt - n)` if it lies in the set, or else
rejects. `nround_some` and `nround_none` relate it to `NStep` and `NReject`.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

variable {m n r s : Nat}

/-! ### Auxiliary facts on block lists -/

/-- The color of the block `j` of a block list (`0` beyond the end). -/
def blkC (l : List (Int × Nat)) (j : Nat) : Int := (l.getD j (0, 1)).1

/-- The length of the block `j` of a block list (`1` beyond the end). -/
def blkL (l : List (Int × Nat)) (j : Nat) : Nat := (l.getD j (0, 1)).2

theorem getD_map_range {α : Type} (f : Nat → α) {k j : Nat} (h : j < k) (d : α) :
    ((List.range k).map f).getD j d = f j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem zValid_getD {r n : Nat} : ∀ (l : List (Int × Nat)), ZValid r n l →
    ∀ j, j < l.length → ZBlock r n (l.getD j (0, 1))
  | [], _, j, hj => absurd hj (Nat.not_lt_zero _)
  | x :: l, h, j, hj => by
    cases j with
    | zero => exact h.1
    | succ j =>
      rw [List.getD_cons_succ]
      exact zValid_getD l h.2.2 j (by simp only [List.length_cons] at hj; omega)

theorem zValid_range {r n : Nat} (f : Nat → Int × Nat) :
    ∀ k, (∀ i, i < k → ZBlock r n (f i)) → (∀ i, i + 1 < k → (f i).1 ≠ (f (i + 1)).1) →
      ZValid r n ((List.range k).map f) := by
  intro k
  induction k with
  | zero => intro _ _; trivial
  | succ k ih =>
    intro h1 h2
    rw [List.range_succ, List.map_append, List.map_singleton, zValid_append_single]
    refine ⟨ih (fun i hi => h1 i (by omega)) (fun i hi => h2 i (by omega)), h1 k (by omega),
      fun y hy => ?_⟩
    cases k with
    | zero => simp at hy
    | succ k =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.getLast?_append,
        List.getLast?_singleton] at hy
      simp only [Option.some_or, Option.some.injEq] at hy
      rw [← hy]
      exact h2 k (by omega)

theorem tword_eq_zexpand (c : Nat → Int) (L : Nat → Nat) :
    ∀ k, tword c L k = zexpand ((List.range k).map (fun i => (c i, L i)))
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, zexpand_append, zexpand_single,
      ← tword_eq_zexpand c L k]
    rfl

theorem pval_congr {r n : Nat} (s : Nat) (B₀ : FP r n) {A A' : Nat → Int} {L L' : Nat → Nat} :
    ∀ i, (∀ j, j < i → A j % (r : Int) = A' j % (r : Int)) → (∀ j, j < i → L j = L' j) →
      pval s B₀ A L i = pval s B₀ A' L' i
  | 0, _, _ => rfl
  | i + 1, hA, hL => by
    rw [pval_succ, pval_succ, pval_congr s B₀ i (fun j hj => hA j (by omega))
      (fun j hj => hL j (by omega)), hL i (by omega)]
    exact FP.qz_congr_c _ (hA i (by omega)) _

theorem ord_congr (s : Nat) (y₀ : Int) {L L' : Nat → Nat} :
    ∀ i, (∀ j, j < i → L j = L' j) → ord s y₀ L i = ord s y₀ L' i
  | 0, _ => rfl
  | i + 1, hL => by
    rw [ord_succ, ord_succ, ord_congr s y₀ i (fun j hj => hL j (by omega)), hL i (by omega)]

theorem FP.zw_mulE {p q : Nat} (g : FP p q) (s : Nat) (u : List Int) :
    g.zw s u = g.mulE ((FP.one : FP p q).zw s u) := by
  rw [FP.zw_eq_qw, FP.zw_eq_qw, FP.qw_eq_apL, FP.qw_eq_apL, FP.apL_eq_mulE]

theorem FP.invE_mulE_mulE {p q : Nat} (g h : FP p q) : g.invE.mulE (g.mulE h) = h := by
  rw [← FP.mulE_assoc, FP.invE_mulE, FP.one_mulE]

/-- Left ends that are congruent modulo `m`, differ, and differ by less than `m r` have different
colors. -/
theorem color_ne {m r : Nat} (hmr : Nat.Coprime m r) {A A' : Int}
    (hd : (m : Int) ∣ A' - A) (hne : A' ≠ A) (h1 : A' - A < m * r) (h2 : A - A' < m * r) :
    A % (r : Int) ≠ A' % (r : Int) := by
  intro he
  have hrd : (r : Int) ∣ A' - A :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he.symm)
  obtain ⟨q, hq⟩ := hd
  have hrq : (r : Int) ∣ q := dvd_of_coprime_mul hmr (by rw [← hq]; exact hrd)
  obtain ⟨q', hq'⟩ := hrq
  rw [hq', ← Int.mul_assoc] at hq
  apply not_dvd_of_abs_lt (p := m * r) (d := A' - A) (by omega)
    (by rw [Int.natCast_mul]; omega) (by rw [Int.natCast_mul]; omega)
  exact ⟨q', by rw [Int.natCast_mul]; exact hq⟩

/-! ### The search from one lower edge -/

/-- The layers of the search from the lower edge `(xl, yl)` for the block list `l`. -/
def mkLayers (C : List Cell) (β₁ : Cell → FP m s) (β₂ : Cell → FP r n) (xt yt xl yl : Int)
    (l : List (Int × Nat)) : Layers m n r s :=
  ⟨C, β₁, β₂, xt, yt, xl, yl, nlab β₂ xl yl, blkC l, blkL l⟩

/-- **The search from the lower edge `(xl, yl)`**: the number of runs, the left ends and the
numbers of layers of a proposed stair, if one is found. -/
def searchFrom (m n r s : Nat) (C : List Cell) (β₁ : Cell → FP m s) (β₂ : Cell → FP r n)
    (xt yt xl yl : Int) : Option (Nat × (Nat → Int) × (Nat → Nat)) :=
  match zdecompS r n s ((nlab β₂ xl yl).invE.mulE (nlab β₂ xt yt)) with
  | none => none
  | some l =>
    if ord s yl (blkL l) l.length = yt then
      match ((mkLayers C β₁ β₂ xt yt xl yl l).reach (l.length - 1)).find?
          (fun A => decide (A ≤ xt ∧ xt < A + m * r)) with
      | some A => some (l.length, (mkLayers C β₁ β₂ xt yt xl yl l).back (l.length - 1) A, blkL l)
      | none => none
    else none

variable {C : List Cell} {β₁ : Cell → FP m s} {β₂ : Cell → FP r n} {xt yt : Int}

/-- **A path of left ends that pass the local tests is a proposal that passes the tests.** For a
lower edge `(xl, yl)` with no cell below it, the block list `l` of the decomposition of `B₀⁻¹ B_hi`
with total height `yt - yl`, and left ends `A i` (`i < k`, `k` the number of blocks) that pass the
local tests of their layers, contain the lower edge in the first run and the chosen edge in the last
run, and differ consecutively by less than `W` without being equal. -/
theorem propOK_of_path (hg : IsGenPair m n r s) {xl yl : Int} (hxl : (xl, yl - 1) ∉ C)
    {l : List (Int × Nat)}
    (hz : zdecompS r n s ((nlab β₂ xl yl).invE.mulE (nlab β₂ xt yt)) = some l)
    (hord : ord s yl (blkL l) l.length = yt) {A : Nat → Int}
    (hok : ∀ i, i < l.length → (mkLayers C β₁ β₂ xt yt xl yl l).LayerOK i (A i))
    (hlo : A 0 ≤ xl ∧ xl < A 0 + m * r)
    (hhi : A (l.length - 1) ≤ xt ∧ xt < A (l.length - 1) + m * r)
    (hadj : ∀ i, i + 1 < l.length →
      A (i + 1) ≠ A i ∧ A (i + 1) - A i < m * r ∧ A i - A (i + 1) < m * r) :
    PropOK m n r s (· ∈ C) β₁ β₂ xt yt xl l.length A (blkL l) yl := by
  obtain ⟨hm2, hn2, hr2, hs2, hmr, hns⟩ := hg
  obtain ⟨hl0, hlv, _⟩ := (zdecompS_spec (by omega) (by omega) hns _ l).mp hz
  have hlen : 0 < l.length := List.length_pos_iff.mpr hl0
  have hblk : ∀ j, j < l.length → 0 < blkL l j ∧ blkL l j < n ∧ 0 ≤ blkC l j ∧ blkC l j < r := by
    intro j hj
    have := zValid_getD l hlv j hj
    exact ⟨this.2.2.1, this.2.2.2, this.1, this.2.1⟩
  -- the prescribed values with the colors of the left ends
  have hpv : ∀ i, i ≤ l.length →
      pval s (nlab β₂ xl yl) A (blkL l) i = (mkLayers C β₁ β₂ xt yt xl yl l).pv i := by
    intro i hi
    apply pval_congr s _ i _ (fun _ _ => rfl)
    intro j hj
    show A j % (r : Int) = blkC l j % (r : Int)
    rw [(hok j (by omega)).color]
    have := hblk j (by omega)
    exact (Int.emod_eq_of_lt this.2.2.1 this.2.2.2).symm
  refine ⟨hlen, fun i hi => ⟨(hblk i hi).1, (hblk i hi).2.1⟩,
    fun i hi => ⟨(hadj i hi).1, (hadj i hi).2.1, (hadj i hi).2.2⟩,
    fun i hi => (hok i hi).low, fun i hi x y h1 h2 h3 h4 => (hok i hi).cells x y h1 h2 h3 h4,
    ⟨hlo.1, hlo.2, hxl⟩, ⟨hhi.1, hhi.2, hord⟩,
    fun i hi x h1 h2 h3 => ?_, fun i hi x h1 h2 h3 => ?_⟩
  · have := (hok i hi).top x h1 h2 h3
    rw [← hpv (i + 1) (by omega)] at this
    exact this
  · have := (hok i hi).bot x h1 h2 h3
    rw [← hpv i (by omega)] at this
    exact this

/-- **Soundness of the search**: a found proposal passes the tests. -/
theorem searchFrom_sound (hg : IsGenPair m n r s) {xl yl : Int} (hxl : (xl, yl - 1) ∉ C)
    {k : Nat} {A : Nat → Int} {L : Nat → Nat}
    (h : searchFrom m n r s C β₁ β₂ xt yt xl yl = some (k, A, L)) :
    PropOK m n r s (· ∈ C) β₁ β₂ xt yt xl k A L yl := by
  have hm : 0 < m := by have := hg.1; omega
  have hr : 0 < r := by have := hg.2.2.1; omega
  have hs : 0 < s := by have := hg.2.2.2.1; omega
  have hn : 0 < n := by have := hg.2.1; omega
  unfold searchFrom at h
  cases hz : zdecompS r n s ((nlab β₂ xl yl).invE.mulE (nlab β₂ xt yt)) with
  | none => rw [hz] at h; cases h
  | some l =>
    rw [hz] at h
    simp only at h
    have hlv := ((zdecompS_spec hr hn hg.2.2.2.2.2 _ l).mp hz).2.1
    by_cases hord : ord s yl (blkL l) l.length = yt
    · rw [ite_eq_left hord] at h
      cases hf : ((mkLayers C β₁ β₂ xt yt xl yl l).reach (l.length - 1)).find?
          (fun A => decide (A ≤ xt ∧ xt < A + m * r)) with
      | none => rw [hf] at h; cases h
      | some Al =>
        rw [hf] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hlen : 0 < l.length :=
          List.length_pos_iff.mpr ((zdecompS_spec hr hn hg.2.2.2.2.2 _ l).mp hz).1
        have hL : ∀ j, 0 < blkL l j := by
          intro j
          by_cases hj : j < l.length
          · exact (zValid_getD l hlv j hj).2.2.1
          · unfold blkL
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
            exact Nat.one_pos
        have hfA := List.find?_some hf
        rw [decide_eq_true_eq] at hfA
        have hAl := ((mkLayers C β₁ β₂ xt yt xl yl l).mem_reach hm hr hs hL _ Al).mp
          (List.mem_of_find?_eq_some hf)
        obtain ⟨hb1, hb2, hb3⟩ :=
          (mkLayers C β₁ β₂ xt yt xl yl l).back_spec hm hr hs hL _ Al hAl
        have h0 := hb2 0 (by omega)
        refine propOK_of_path hg hxl hz hord (fun i hi => ?_) ⟨h0.2.1, h0.2.2⟩
          (by rw [hb1]; exact hfA) (fun i hi => ?_)
        · have := hb2 i (by omega)
          cases i with
          | zero => exact this.1
          | succ i => exact this.1
        · obtain ⟨e1, e2, e3⟩ := hb3 i (by omega)
          exact ⟨fun e => e1 e.symm, e2, e3⟩
    · rw [ite_eq_right hord] at h
      cases h

/-- **Completeness of the search**: if a proposal from the lower edge `(xl, y₀)` passes the tests,
the search from this edge finds one. -/
theorem searchFrom_complete (hg : IsGenPair m n r s) (hout : (xt, yt) ∉ C) {xl : Int} {k : Nat}
    {A : Nat → Int} {L : Nat → Nat} {y₀ : Int}
    (h : PropOK m n r s (· ∈ C) β₁ β₂ xt yt xl k A L y₀) :
    searchFrom m n r s C β₁ β₂ xt yt xl y₀ ≠ none := by
  obtain ⟨hm2, hn2, hr2, hs2, hmr, hns⟩ := hg
  have hk := h.pos
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  -- the block list of the proposal
  let f : Nat → Int × Nat := fun i => (A i % (r : Int), L i)
  have hlen : ((List.range (j + 1)).map f).length = j + 1 := by
    rw [List.length_map, List.length_range]
  have hC : ∀ i, i < j + 1 → blkC ((List.range (j + 1)).map f) i = A i % (r : Int) :=
    fun i hi => by unfold blkC; rw [getD_map_range f hi]
  have hLj : ∀ i, i < j + 1 → blkL ((List.range (j + 1)).map f) i = L i :=
    fun i hi => by unfold blkL; rw [getD_map_range f hi]
  have hLpos : ∀ i, 0 < blkL ((List.range (j + 1)).map f) i := by
    intro i
    by_cases hi : i < j + 1
    · rw [hLj i hi]; exact (h.len i hi).1
    · unfold blkL
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen]; omega)]
      exact Nat.one_pos
  have hvalid : ZValid r n ((List.range (j + 1)).map f) := by
    refine zValid_range f (j + 1) (fun i hi => ⟨Int.emod_nonneg _ (by omega),
      Int.emod_lt_of_pos _ (by omega), (h.len i hi).1, (h.len i hi).2⟩) (fun i hi => ?_)
    obtain ⟨h1, h2, h3⟩ := h.step i hi
    have hd := Int.dvd_sub (h.low (i + 1) hi) (h.low i (by omega))
    rw [show A (i + 1) - xt + (FP.lastExp true (β₁ (xt, yt)) : Int) -
      (A i - xt + (FP.lastExp true (β₁ (xt, yt)) : Int)) = A (i + 1) - A i by omega] at hd
    exact color_ne hmr hd h1 h2 h3
  -- the value at the chosen edge
  have htopv : nlab β₂ xt yt = pval s (nlab β₂ xl y₀) A L (j + 1) := by
    have hyt := h.hi.2.2
    have hx1 : A j ≤ xt := by have := h.hi.1; rwa [Nat.add_sub_cancel] at this
    have hx2 : xt < A j + m * r := by have := h.hi.2.1; rwa [Nat.add_sub_cancel] at this
    have := (h.top j (by omega) xt hx1 hx2 (by rw [hyt]; exact hout)).2
    rwa [hyt] at this
  have hprod : zprod s ((List.range (j + 1)).map f) =
      (nlab β₂ xl y₀).invE.mulE (nlab β₂ xt yt) := by
    rw [htopv, pval_eq_zw, tword_eq_zexpand, FP.zw_mulE, FP.invE_mulE_mulE]
    rfl
  have hz : zdecompS r n s ((nlab β₂ xl y₀).invE.mulE (nlab β₂ xt yt)) =
      some ((List.range (j + 1)).map f) :=
    (zdecompS_spec (by omega) (by omega) hns _ _).mpr
      ⟨List.ne_nil_of_length_pos (by rw [hlen]; omega), hvalid, hprod⟩
  have hord : ord s y₀ (blkL ((List.range (j + 1)).map f))
      ((List.range (j + 1)).map f).length = yt := by
    rw [hlen, ord_congr s y₀ (j + 1) (fun i hi => hLj i hi)]
    exact h.hi.2.2
  unfold searchFrom
  rw [hz]
  simp only
  rw [ite_eq_left hord, hlen, Nat.add_sub_cancel]
  -- the left ends of the proposal are reachable
  let P := mkLayers C β₁ β₂ xt yt xl y₀ ((List.range (j + 1)).map f)
  have hy : ∀ i, i ≤ j + 1 → P.y i = ord s y₀ L i := fun i hi =>
    ord_congr s y₀ i (fun i' hi' => hLj i' (by omega))
  have hpv : ∀ i, i ≤ j + 1 → P.pv i = pval s (nlab β₂ xl y₀) A L i := fun i hi =>
    pval_congr s _ i (fun i' hi' => by
      show blkC _ i' % (r : Int) = _
      rw [hC i' (by omega), Int.emod_emod]) (fun i' hi' => hLj i' (by omega))
  have hok : ∀ i, i < j + 1 → P.LayerOK i (A i) := by
    intro i hi
    refine ⟨(hC i hi).symm, h.low i hi, fun x y h1 h2 h3 h4 => ?_, fun x h1 h2 h3 => ?_,
      fun x h1 h2 h3 => ?_⟩
    · rw [hy i (by omega)] at h3
      rw [hy (i + 1) (by omega)] at h4
      exact h.cells i hi x y h1 h2 h3 h4
    · show β₁ _ = (lowElt β₁ xt yt).hz _ ∧ nlab β₂ x (P.y (i + 1)) = P.pv (i + 1)
      rw [hy (i + 1) (by omega), hpv (i + 1) (by omega)]
      rw [hy (i + 1) (by omega)] at h3
      exact h.top i hi x h1 h2 h3
    · show β₁ _ = (lowElt β₁ xt yt).hz _ ∧ nlab β₂ x (P.y i) = P.pv i
      rw [hy i (by omega), hpv i (by omega)]
      rw [hy i (by omega)] at h3
      exact h.bot i hi x h1 h2 h3
  have hreach : ∀ i, i < j + 1 → P.Reach i (A i) := by
    intro i
    induction i with
    | zero => intro hi; exact ⟨hok 0 hi, h.lo.1, h.lo.2.1⟩
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2, h3⟩ := h.step i hi
      exact ⟨hok (i + 1) hi, A i, ih (by omega), fun e => h1 e.symm, h2, h3⟩
  have hmem := (P.mem_reach (by omega) (by omega) (by omega) hLpos j (A j)).mpr
    (hreach j (by omega))
  have hfind : (P.reach j).find? (fun A => decide (A ≤ xt ∧ xt < A + m * r)) ≠ none := by
    intro hn
    have := List.find?_eq_none.mp hn (A j) hmem
    have hx1 : A j ≤ xt := by have := h.hi.1; rwa [Nat.add_sub_cancel] at this
    have hx2 : xt < A j + m * r := by have := h.hi.2.1; rwa [Nat.add_sub_cancel] at this
    exact this (decide_eq_true ⟨hx1, hx2⟩)
  show (match (P.reach j).find? (fun A => decide (A ≤ xt ∧ xt < A + m * r)) with
    | some A => some (j + 1, P.back j A, blkL ((List.range (j + 1)).map f))
    | none => none) ≠ none
  cases hf : (P.reach j).find? (fun A => decide (A ≤ xt ∧ xt < A + m * r)) with
  | none => exact absurd hf hfind
  | some A' => simp


/-- **The search as a relation.** For a lower edge `(xl, yl)` (with no cell below it) and a chosen
edge with no cell above it, some proposal from the lower edge passes the tests exactly if the
decomposition of `B₀⁻¹ B_hi` exists, its total height is `yt - yl`, and some reachable left end of
the last layer lies under the chosen edge. -/
theorem exists_propOK_iff (hg : IsGenPair m n r s) (hout : (xt, yt) ∉ C) {xl yl : Int}
    (hxl : (xl, yl - 1) ∉ C) :
    (∃ k A L, PropOK m n r s (· ∈ C) β₁ β₂ xt yt xl k A L yl) ↔
      ∃ l, zdecompS r n s ((nlab β₂ xl yl).invE.mulE (nlab β₂ xt yt)) = some l ∧
        ord s yl (blkL l) l.length = yt ∧ ∃ A, (mkLayers C β₁ β₂ xt yt xl yl l).Reach
          (l.length - 1) A ∧ A ≤ xt ∧ xt < A + m * r := by
  have hm : 0 < m := by have := hg.1; omega
  have hr : 0 < r := by have := hg.2.2.1; omega
  have hs : 0 < s := by have := hg.2.2.2.1; omega
  have hn : 0 < n := by have := hg.2.1; omega
  have hLpos : ∀ l : List (Int × Nat), ZValid r n l → ∀ j, 0 < blkL l j := by
    intro l hl j
    by_cases hj : j < l.length
    · exact (zValid_getD l hl j hj).2.2.1
    · unfold blkL
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      exact Nat.one_pos
  constructor
  · rintro ⟨k, A, L, hP⟩
    have hne := searchFrom_complete hg hout hP
    unfold searchFrom at hne
    cases hz : zdecompS r n s ((nlab β₂ xl yl).invE.mulE (nlab β₂ xt yt)) with
    | none => rw [hz] at hne; exact absurd rfl hne
    | some l =>
      rw [hz] at hne
      simp only at hne
      have hlv := ((zdecompS_spec hr hn hg.2.2.2.2.2 _ l).mp hz).2.1
      by_cases hord : ord s yl (blkL l) l.length = yt
      · rw [ite_eq_left hord] at hne
        refine ⟨l, rfl, hord, ?_⟩
        cases hf : ((mkLayers C β₁ β₂ xt yt xl yl l).reach (l.length - 1)).find?
            (fun A => decide (A ≤ xt ∧ xt < A + m * r)) with
        | none => rw [hf] at hne; exact absurd rfl hne
        | some A =>
          have h1 := List.find?_some hf
          rw [decide_eq_true_eq] at h1
          exact ⟨A, ((mkLayers C β₁ β₂ xt yt xl yl l).mem_reach hm hr hs (hLpos l hlv) _ A).mp
            (List.mem_of_find?_eq_some hf), h1.1, h1.2⟩
      · rw [ite_eq_right hord] at hne; exact absurd rfl hne
  · rintro ⟨l, hz, hord, A, hA, h1, h2⟩
    have hlv := ((zdecompS_spec hr hn hg.2.2.2.2.2 _ l).mp hz).2.1
    have hmem := ((mkLayers C β₁ β₂ xt yt xl yl l).mem_reach hm hr hs (hLpos l hlv) _ A).mpr hA
    cases hf : ((mkLayers C β₁ β₂ xt yt xl yl l).reach (l.length - 1)).find?
        (fun A => decide (A ≤ xt ∧ xt < A + m * r)) with
    | none => exact absurd (decide_eq_true ⟨h1, h2⟩) (List.find?_eq_none.mp hf A hmem)
    | some A' =>
      have hs' : searchFrom m n r s C β₁ β₂ xt yt xl yl = some (l.length,
          (mkLayers C β₁ β₂ xt yt xl yl l).back (l.length - 1) A', blkL l) := by
        unfold searchFrom
        rw [hz]
        simp only
        rw [ite_eq_left hord, hf]
      exact ⟨_, _, _, searchFrom_sound hg hxl hs'⟩

/-! ### The search over all lower edges, and one round in normal position -/

/-- The lower exterior edges: the cells without a cell of the list below them. -/
def lowerEdges (C : List Cell) : List Cell := C.filter (fun c => !decide ((c.1, c.2 - 1) ∈ C))

theorem mem_lowerEdges {C : List Cell} {c : Cell} :
    c ∈ lowerEdges C ↔ c ∈ C ∧ (c.1, c.2 - 1) ∉ C := by
  unfold lowerEdges
  rw [List.mem_filter]
  simp

/-- **The search over all lower edges**: a lower edge, the number of runs, the left ends and the
numbers of layers of a proposed stair that passes the tests, if one is found. -/
def nsearch (m n r s : Nat) (C : List Cell) (β₁ : Cell → FP m s) (β₂ : Cell → FP r n)
    (xt yt : Int) : Option (Int × Int × Nat × (Nat → Int) × (Nat → Nat)) :=
  (lowerEdges C).findSome? (fun c =>
    (searchFrom m n r s C β₁ β₂ xt yt c.1 c.2).map (fun t => (c.1, c.2, t)))

theorem nsearch_some (hg : IsGenPair m n r s) {xl yl : Int} {k : Nat} {A : Nat → Int}
    {L : Nat → Nat} (h : nsearch m n r s C β₁ β₂ xt yt = some (xl, yl, k, A, L)) :
    PropOK m n r s (· ∈ C) β₁ β₂ xt yt xl k A L yl := by
  obtain ⟨c, hc, hf⟩ := List.exists_of_findSome?_eq_some h
  cases hs : searchFrom m n r s C β₁ β₂ xt yt c.1 c.2 with
  | none => rw [hs] at hf; cases hf
  | some t =>
    rw [hs] at hf
    obtain ⟨k', A', L'⟩ := t
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hf
    exact searchFrom_sound hg (mem_lowerEdges.mp hc).2 hs

theorem nsearch_none (hg : IsGenPair m n r s) (hout : (xt, yt) ∉ C)
    (h : nsearch m n r s C β₁ β₂ xt yt = none) :
    ∀ xl k A L y₀, ¬ PropOK m n r s (· ∈ C) β₁ β₂ xt yt xl k A L y₀ := by
  intro xl k A L y₀ hP
  have hs : 0 < s := by have := hg.2.2.2.1; omega
  obtain ⟨h1, h2⟩ := hP.lower hs
  have hc : ((xl, y₀) : Cell) ∈ lowerEdges C := mem_lowerEdges.mpr ⟨hP.mem h1, h2⟩
  have := (List.findSome?_eq_none_iff.mp h) _ hc
  apply searchFrom_complete hg hout hP
  cases hs' : searchFrom m n r s C β₁ β₂ xt yt xl y₀ with
  | none => rfl
  | some t => rw [hs'] at this; cases this

/-- Membership in a run is decidable. -/
instance {m r s : Nat} {A : Nat → Int} {L : Nat → Nat} {y₀ : Int} {i : Nat} {c : Cell} :
    Decidable (RunCell m r s A L y₀ i c) := by
  unfold RunCell; infer_instance

/-- The cells of the first `k` runs of a stair, computed. -/
def stairB (m r s k : Nat) (A : Nat → Int) (L : Nat → Nat) (y₀ : Int) (c : Cell) : Bool :=
  (List.range k).any (fun i => decide (RunCell m r s A L y₀ i c))

theorem stairB_iff {k : Nat} {A : Nat → Int} {L : Nat → Nat} {y₀ : Int} {c : Cell} :
    stairB m r s k A L y₀ c = true ↔ StairCell m r s k A L y₀ c := by
  unfold stairB StairCell
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, hi, h⟩; exact ⟨i, List.mem_range.mp hi, of_decide_eq_true h⟩
  · rintro ⟨i, hi, h⟩; exact ⟨i, List.mem_range.mpr hi, decide_eq_true h⟩

/-- **One round in normal position**: the cells to remove, or `none` to reject. -/
def nround (m n r s : Nat) (C : List Cell) (β₁ : Cell → FP m s) (β₂ : Cell → FP r n)
    (xt yt : Int) : Option (Cell → Bool) :=
  match nsearch m n r s C β₁ β₂ xt yt with
  | some (_, yl, k, A, L) => some (stairB m r s k A L yl)
  | none =>
    if rectIn m n (lowR β₁ xt yt, yt - n) C then
      some (fun c => decide (InRect m n (lowR β₁ xt yt, yt - n) c))
    else none

/-- A round in normal position that removes a set follows `NStep`. -/
theorem nround_some (hg : IsGenPair m n r s) (hout : (xt, yt) ∉ C) {X : Cell → Bool}
    (h : nround m n r s C β₁ β₂ xt yt = some X) :
    NStep m n r s (· ∈ C) β₁ β₂ xt yt (fun c => X c = true) := by
  unfold nround at h
  cases hs : nsearch m n r s C β₁ β₂ xt yt with
  | some t =>
    obtain ⟨xl, yl, k, A, L⟩ := t
    rw [hs] at h
    simp only [Option.some.injEq] at h
    subst h
    exact Or.inl ⟨xl, k, A, L, yl, nsearch_some hg hs, fun c => stairB_iff⟩
  | none =>
    rw [hs] at h
    simp only at h
    by_cases hR : rectIn m n (lowR β₁ xt yt, yt - n) C = true
    · rw [ite_eq_left hR] at h
      simp only [Option.some.injEq] at h
      subst h
      exact Or.inr ⟨nsearch_none hg hout hs, (rectIn_iff _ _ _ _).mp hR,
        fun c => decide_eq_true_iff⟩
    · rw [ite_eq_right hR] at h
      cases h

/-- A round in normal position that rejects follows `NReject`. -/
theorem nround_none (hg : IsGenPair m n r s) (hout : (xt, yt) ∉ C)
    (h : nround m n r s C β₁ β₂ xt yt = none) : NReject m n r s (· ∈ C) β₁ β₂ xt yt := by
  unfold nround at h
  cases hs : nsearch m n r s C β₁ β₂ xt yt with
  | some t =>
    obtain ⟨xl, yl, k, A, L⟩ := t
    rw [hs] at h
    cases h
  | none =>
    rw [hs] at h
    simp only at h
    by_cases hR : rectIn m n (lowR β₁ xt yt, yt - n) C = true
    · rw [ite_eq_left hR] at h
      cases h
    · exact ⟨nsearch_none hg hout hs, fun h' => hR ((rectIn_iff _ _ _ _).mpr h')⟩

end Tiling.Rect2
