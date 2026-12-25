module

public import Tiling.Rect2.PropRuns
import Lean.Elab.Tactic.Omega

/-!
# The tests are necessary: the descent in the minimal tiling gives a proposal

Let the east edge at `(xt, yt)` be a chosen edge of a tiled region and take a minimal context
(`MinCtx`). By the analysis of a highest exterior edge, the tile below the chosen edge is a copy of
`R` with low vertical sides, whose left side is then at `lowR`, or a copy of `T` in a block of `m`
copies of `T` with low ends. In the second case the descent gives a stair of blocks down to an
exterior edge; grouped into maximal runs (`stair_to_runs`) it is a proposed stair that passes all
tests (`MinCtx.propOK_or_R`):

* the first labels along the bottom and the top of every block are `p H^(x - A)`, because
  consecutive blocks share a horizontal segment and their left ends are congruent modulo `m`
  (`LabTiling.runs_lam`);
* the normalized second labels along the bottom and the top of every run are the prescribed values,
  because they are constant along an actual horizontal side and are multiplied by `Z_A^L` along the
  left side of a run of `L` layers (`GTiling.runs_norm₂`);
* no run has `n` layers, by the exclusion of `n` stacked blocks.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

variable {m n r s : Nat} {D : Cell → Prop}

/-- The cells of a block lie in the tiled set. -/
theorem HasBlock.mem {sizes : List (Nat × Nat)} {placed : List (Nat × Nat × Cell)}
    (hT : IsRectTiling sizes D placed) (hr : 0 < r) {A y₀ : Int}
    (hB : HasBlock m r s placed A y₀) {x y : Int} (h1 : A ≤ x) (h2 : x < A + m * r)
    (h3 : y₀ ≤ y) (h4 : y < y₀ + s) : D (x, y) := by
  obtain ⟨c, hc, hc1, hc2⟩ := exists_block (m := m) hr h1 h2
  exact tiling_mem hT (hB c hc) (by unfold Covers InRect; dsimp only; rw [Int.mul_comm]; omega)

/-- The first labels along the bottom and the top of the runs of a stair of blocks whose left
corners carry the label `p`. -/
theorem LabTiling.runs_lam (T : LabTiling m n r s D) (hm : 0 < m) (hr : 0 < r) (hs : 0 < s)
    {kk : Nat} {AA : Nat → Int} {LL : Nat → Nat} {yl : Int} {p : FP m s}
    (hblk : ∀ i, i < kk → ∀ l, l < LL i → HasBlock m r s T.placed (AA i) (ord s yl LL i + s * l) ∧
      T.lam (AA i, ord s yl LL i + s * l) = p)
    (hL : ∀ i, i < kk → 0 < LL i) :
    ∀ i, i < kk → ∀ x, AA i ≤ x → x ≤ AA i + m * r →
      T.lam (x, ord s yl LL i) = p.hz (x - AA i) ∧
      T.lam (x, ord s yl LL (i + 1)) = p.hz (x - AA i) := by
  intro i hi x h1 h2
  have hb := hblk i hi 0 (hL i hi)
  rw [Int.natCast_zero, Int.mul_zero, Int.add_zero] at hb
  have ht := hblk i hi (LL i - 1) (by have := hL i hi; omega)
  have e : ord s yl LL i + s * ((LL i - 1 : Nat) : Int) + s = ord s yl LL (i + 1) := by
    rw [ord_succ, Int.natCast_sub (hL i hi), Int.mul_sub, Int.natCast_one, Int.mul_one]; omega
  constructor
  · rw [T.block_bottom hr hs hb.1 x h1 h2, hb.2]
  · have := T.block_top hm hr hs ht.1 x h1 h2
    rw [e, ht.2] at this
    exact this

/-- The normalized second labels along the bottom and the top of the runs of a stair of blocks
are the prescribed values. -/
theorem GTiling.runs_norm₂ (G : GTiling m n r s D) (hm : 0 < m) (hr : 0 < r) (hs : 0 < s)
    {kk : Nat} {AA : Nat → Int} {LL : Nat → Nat} {yl : Int} {B₀ : FP r n}
    (hblk : ∀ i, i < kk → ∀ l, l < LL i → HasBlock m r s G.placed (AA i) (ord s yl LL i + s * l))
    (hL : ∀ i, i < kk → 0 < LL i)
    (hstep : ∀ i, i + 1 < kk → AA (i + 1) - AA i < m * r ∧ AA i - AA (i + 1) < m * r)
    (h0 : G.norm₂ (AA 0) yl = B₀) :
    ∀ i, i < kk → ∀ x, AA i ≤ x → x ≤ AA i + m * r →
      G.norm₂ x (ord s yl LL i) = pval s B₀ AA LL i ∧
      G.norm₂ x (ord s yl LL (i + 1)) = pval s B₀ AA LL (i + 1) := by
  have hW : (0 : Int) ≤ m * r := Int.mul_nonneg (by omega) (by omega)
  -- along the left side of a run
  have hwall : ∀ i, i < kk → ∀ l, l ≤ LL i →
      G.norm₂ (AA i) (ord s yl LL i + s * l) =
        (G.norm₂ (AA i) (ord s yl LL i)).qz (AA i) (s * l) := by
    intro i hi l
    induction l with
    | zero => intro _; rw [Int.natCast_zero, Int.mul_zero, Int.add_zero, FP.qz_zero]
    | succ l ih =>
      intro hl
      have ht := (hblk i hi l (by omega)) 0 hm
      rw [Int.natCast_zero, Int.zero_mul, Int.add_zero] at ht
      have h1 := G.norm₂_left ht (by omega) (y := ord s yl LL i + s * l + s) (by omega) (by omega)
      rw [show ord s yl LL i + (s : Int) * l + s - (ord s yl LL i + s * l) = s by omega,
        ih (by omega), FP.qz_add] at h1
      rw [show ord s yl LL i + (s : Int) * ((l + 1 : Nat) : Int) = ord s yl LL i + s * l + s by
        rw [Int.natCast_add, Int.mul_add, Int.natCast_one, Int.mul_one]; omega, h1,
        Int.natCast_add, Int.mul_add, Int.natCast_one, Int.mul_one]
  -- the bottom and the top of a run are uncut
  have hbot : ∀ i, i < kk → ∀ x, AA i ≤ x → x ≤ AA i + m * r →
      G.norm₂ x (ord s yl LL i) = G.norm₂ (AA i) (ord s yl LL i) := by
    intro i hi x h1 h2
    have hb := hblk i hi 0 (hL i hi)
    rw [Int.natCast_zero, Int.mul_zero, Int.add_zero] at hb
    exact G.norm₂_block_bottom hr hs hb x h1 h2
  have htop : ∀ i, i < kk → ∀ x, AA i ≤ x → x ≤ AA i + m * r →
      G.norm₂ x (ord s yl LL (i + 1)) = (G.norm₂ (AA i) (ord s yl LL i)).qz (AA i) (s * LL i) := by
    intro i hi x h1 h2
    have ht := hblk i hi (LL i - 1) (by have := hL i hi; omega)
    have e : ord s yl LL i + s * ((LL i - 1 : Nat) : Int) + s = ord s yl LL (i + 1) := by
      rw [ord_succ, Int.natCast_sub (hL i hi), Int.mul_sub, Int.natCast_one, Int.mul_one]; omega
    have := G.norm₂_block_top hr hs ht x h1 h2
    rw [e] at this
    rw [this, ord_succ, hwall i hi (LL i) (Nat.le_refl _)]
  -- the values at the left ends
  have hleft : ∀ i, i < kk → G.norm₂ (AA i) (ord s yl LL i) = pval s B₀ AA LL i := by
    intro i
    induction i with
    | zero => intro _; exact h0
    | succ i ih =>
      intro hi
      have hst := hstep i hi
      rw [← hbot (i + 1) hi (max (AA i) (AA (i + 1))) (by omega) (by omega),
        htop i (by omega) (max (AA i) (AA (i + 1))) (by omega) (by omega), ih (by omega)]
      rfl
  intro i hi x h1 h2
  refine ⟨by rw [hbot i hi x h1 h2, hleft i hi], ?_⟩
  rw [htop i hi x h1 h2, hleft i hi]
  rfl

namespace MinCtx

variable {ρ : Bool} {β₁ : Cell → FP m s} {β₂ : Cell → FP r n} (C : MinCtx m n r s D ρ β₁ β₂)
  {xt yt : Int}

/-- The labels at the left corners of the blocks of the descent: all equal to the low element of
the node of the chosen edge, and the left ends are congruent modulo `m`. -/
theorem stair_labels (hm : 0 < m) (hr : 0 < r) (hs : 0 < s) {k : Nat} {As : Nat → Int}
    {p : FP m s} (hall : ∀ j, j ≤ k → HasBlock m r s C.T.placed (As j) (yt - s - (j : Int) * s))
    (hsteps : ∀ j, j < k → (m : Int) ∣ As (j + 1) - As j ∧ As j - (m : Int) * r < As (j + 1) ∧
      As (j + 1) < As j + (m : Int) * r)
    (h0 : C.T.lam (As 0, yt - s) = p) :
    ∀ j, j ≤ k → C.T.lam (As j, yt - s - (j : Int) * s) = p ∧ (m : Int) ∣ As j - As 0 := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [Int.natCast_zero, Int.zero_mul, Int.sub_zero, Int.sub_self]
    exact ⟨h0, Int.dvd_zero _⟩
  | succ j ih =>
    intro hj
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    obtain ⟨hd, hlt1, hlt2⟩ := hsteps j (by omega)
    have hbot := C.T.block_bottom hr hs (hall j (by omega)) (max (As j) (As (j + 1)))
      (by omega) (by omega)
    have htop := C.T.block_top hm hr hs (hall (j + 1) hj) (max (As j) (As (j + 1)))
      (by omega) (by omega)
    have e : yt - s - ((j + 1 : Nat) : Int) * s + s = yt - s - (j : Int) * s := by
      rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]; omega
    rw [e, hbot, ih1] at htop
    have htop' : C.T.lam (As (j + 1), yt - s - ((j + 1 : Nat) : Int) * s) = p := by
      rw [FP.eq_hz_neg htop.symm, FP.hz_add]
      exact FP.hz_of_dvd _ (by
        rwa [show max (As j) (As (j + 1)) - As j + -(max (As j) (As (j + 1)) - As (j + 1)) =
          As (j + 1) - As j by omega])
    refine ⟨htop', ?_⟩
    have := Int.dvd_add hd ih2
    rwa [show As (j + 1) - As j + (As j - As 0) = As (j + 1) - As 0 by omega] at this

/-- **The descent gives a proposal, or the tile at the chosen edge is a copy of `R`.** In a
minimal context of a region, either some proposed stair passes all tests, or the copy of `R`
at `(lowR, yt - n)` is a tile of the minimal tiling. -/
theorem propOK_or_R (hg : IsGenPair m n r s) (htop : TopEdge ρ D β₁ xt yt)
    (hfin : ∃ cells : List Cell, ∀ c, D c → c ∈ cells) :
    (∃ xl k A L y₀, PropOK m n r s D β₁ β₂ xt yt xl k A L y₀) ∨
      (m, n, (lowR β₁ xt yt, yt - n)) ∈ C.T.placed := by
  have hg' := hg
  obtain ⟨hm2, hn2, hr2, hs2, hmr, hns⟩ := hg
  have hm : 0 < m := by omega
  have hr : 0 < r := by omega
  have hs : 0 < s := by omega
  have hbt : IsBoundaryPoint D xt yt :=
    isBoundaryPoint_of_extE (Or.inr ⟨htop.above, htop.below⟩)
  have hM : htE ρ C.T.lam xt yt = htE ρ β₁ xt yt := C.htE_eq hbt
  have hpl := isLow_lowElt htop hfin
  have hTt : C.T.lam (xt, yt) = (lowElt β₁ xt yt).hz (FP.lastExp true (β₁ (xt, yt)) : Int) := by
    rw [C.bd₁ _ _ hbt, lowElt_hz]
  have he := lastExp_lt hm (β₁ (xt, yt))
  rcases C.min.ext_below C.lb hfin hg' (htop.one_le hfin) (C.maxE htop) (C.maxN htop)
      htop.below htop.above hM with ⟨a, ha, ha1, ha2, hlow⟩ | ⟨A₀, hB, hlow, hAt, hA1, hA2⟩
  · -- a copy of `R`: its left side is at `lowR`
    right
    have hlab := C.T.lam_top ha (by omega) xt ha1 (by omega)
    rw [show yt - (n : Int) + n = yt by omega, hTt] at hlab
    have ea : C.T.lam (a, yt) = (lowElt β₁ xt yt).hz
        ((FP.lastExp true (β₁ (xt, yt)) : Int) - (xt - a)) := by
      rw [FP.eq_hz_neg hlab.symm, FP.hz_add]
      exact congrArg _ (by omega)
    rw [ea] at hlow
    have hd := dvd_of_low hm htop hfin hlow
    have e0 : (FP.lastExp true (β₁ (xt, yt)) : Int) - (xt - a) = 0 := by
      apply Classical.byContradiction
      intro hne
      exact not_dvd_of_abs_lt hne (by omega) (by omega) hd
    unfold lowR
    rw [show xt - (FP.lastExp true (β₁ (xt, yt)) : Int) = a by omega]
    exact ha
  · -- a block: the descent
    left
    have htopA := C.T.block_top hm hr hs hB xt hA1 (by omega)
    rw [show yt - (s : Int) + s = yt by omega] at htopA
    have hp0 : C.T.lam (A₀, yt - s) = lowElt β₁ xt yt := by
      apply isLow_unique _ hlow hpl
      unfold lowElt
      rw [nodeOf_strip, ← C.bd₁ _ _ hbt, htopA, nodeOf_hz]
    have hMC : height ρ (nodeOf true (C.T.lam (A₀, yt - s))) = htE ρ β₁ xt yt := by
      have := height_lowElt (ρ := ρ) (β₁ := β₁) (xt := xt) (yt := yt) 0
      rw [FP.hz_zero] at this
      rw [hp0]
      exact this
    obtain ⟨k, As, hAs0, hall, hsteps, xc, hxc1, hxc2, hxc3⟩ :=
      C.min.exists_stair C.lb hfin hg' (htop.one_le hfin) (C.maxE htop) (C.maxN htop) hB hlow hMC
    have hlabs := C.stair_labels hm hr hs (p := lowElt β₁ xt yt) (fun j hj => (hall j hj).1)
      hsteps (by rw [hAs0]; exact hp0)
    -- the class of `A₀`
    have hA₀ : (m : Int) ∣ A₀ - xt + FP.lastExp true (β₁ (xt, yt)) := by
      rw [hTt, hp0] at htopA
      have := (FP.hz_eq_hz_iff hm).mp htopA
      have := Int.dvd_neg.mpr this
      rwa [show -(xt - A₀ - (FP.lastExp true (β₁ (xt, yt)) : Int)) =
        A₀ - xt + FP.lastExp true (β₁ (xt, yt)) by omega] at this
    -- grouping into runs
    obtain ⟨kk, AA, LL, hkk, hLpos, hord, hQ, hstepr, hAA0, hAAk⟩ :=
      stair_to_runs (W := (m : Int) * r) (Q := fun A y => HasBlock m r s C.T.placed A y ∧
        C.T.lam (A, y) = lowElt β₁ xt yt ∧ (m : Int) ∣ A - A₀) (k := k) (As := As) (yt := yt) s
        (fun j hj => ⟨(hall j hj).1, (hlabs j hj).1, by rw [← hAs0]; exact (hlabs j hj).2⟩)
        (fun j hj => ⟨by have := hsteps j hj; omega, by have := hsteps j hj; omega⟩)
    generalize hyl : yt - s - (k : Int) * s = yl at hord hQ hxc3
    have hblkT : ∀ i, i < kk → ∀ l, l < LL i →
        HasBlock m r s C.T.placed (AA i) (ord s yl LL i + s * l) ∧
          C.T.lam (AA i, ord s yl LL i + s * l) = lowElt β₁ xt yt :=
      fun i hi l hl => ⟨(hQ i hi l hl).1, (hQ i hi l hl).2.1⟩
    have hblkG : ∀ i, i < kk → ∀ l, l < LL i →
        HasBlock m r s C.G.placed (AA i) (ord s yl LL i + s * l) :=
      fun i hi l hl => by rw [C.placed]; exact (hQ i hi l hl).1
    -- the cells of the runs
    have hcells : ∀ i, i < kk → ∀ x y, AA i ≤ x → x < AA i + m * r → ord s yl LL i ≤ y →
        y < ord s yl LL (i + 1) → D (x, y) := by
      intro i hi x y h1 h2 h3 h4
      rw [ord_succ, Int.mul_comm (s : Int)] at h4
      obtain ⟨l, hl, hl1, hl2⟩ := exists_block (m := LL i) hs h3 h4
      exact HasBlock.mem C.T.tiling hr (hblkT i hi l hl).1 h1 h2 hl1 hl2
    have hord0 : ord s yl LL 0 = yl := rfl
    have hD0 : D (xc, yl) := hcells 0 hkk xc yl (by rw [hAA0]; exact hxc1)
      (by rw [hAA0]; exact hxc2) (Int.le_refl _)
      (by have := ord_lt_succ hs (hLpos 0 hkk) yl (L := LL); rwa [hord0] at this)
    have hbc : IsBoundaryPoint D xc yl := isBoundaryPoint_of_extE (Or.inl ⟨hD0, hxc3⟩)
    have hG0 : C.G.norm₂ (AA 0) yl = nlab β₂ xc yl := by
      have hb := hblkG 0 hkk 0 (hLpos 0 hkk)
      rw [Int.natCast_zero, Int.mul_zero, Int.add_zero, hord0] at hb
      rw [← C.G.norm₂_block_bottom hr hs hb xc (by rw [hAA0]; exact hxc1)
        (by rw [hAA0]; omega), C.norm₂_eq hbc]
    have hlam := C.T.runs_lam hm hr hs hblkT hLpos
    have hnrm := C.G.runs_norm₂ hm hr hs hblkG hLpos (fun i hi => (hstepr i hi).2) hG0
    refine ⟨xc, kk, AA, LL, yl, ⟨hkk, fun i hi => ⟨hLpos i hi, ?_⟩, hstepr, fun i hi => ?_,
      hcells, ⟨by rw [hAA0]; exact hxc1, by rw [hAA0]; exact hxc2, hxc3⟩,
      ⟨by rw [hAAk, hAs0]; exact hA1, by rw [hAAk, hAs0]; exact hA2, hord⟩,
      fun i hi x h1 h2 h3 => ?_, fun i hi x h1 h2 h3 => ?_⟩⟩
    · -- no run has `n` layers
      apply Classical.byContradiction
      intro hn'
      have hb0 := (hblkT i hi 0 (hLpos i hi)).2
      rw [Int.natCast_zero, Int.mul_zero, Int.add_zero] at hb0
      exact C.min.no_stack hg' (A := AA i) (y₀ := ord s yl LL i)
        (fun j hj => by rw [Int.mul_comm]; exact (hblkT i hi j (by omega)).1)
        (by rw [hb0]; exact hpl)
    · -- low left ends
      have hb := (hQ i hi 0 (hLpos i hi)).2.2
      have := Int.dvd_add hb hA₀
      rwa [show AA i - A₀ + (A₀ - xt + (FP.lastExp true (β₁ (xt, yt)) : Int)) =
        AA i - xt + FP.lastExp true (β₁ (xt, yt)) by omega] at this
    · -- the tests on the top of a run
      have hlt := ord_lt_succ hs (hLpos i hi) yl (L := LL)
      have hin : D (x, ord s yl LL (i + 1) - 1) := hcells i hi x _ h1 h2 (by omega) (by omega)
      have hbp : IsBoundaryPoint D x (ord s yl LL (i + 1)) :=
        isBoundaryPoint_of_extE (Or.inr ⟨h3, hin⟩)
      refine ⟨by rw [← C.bd₁ _ _ hbp]; exact (hlam i hi x h1 (by omega)).2, ?_⟩
      rw [← C.norm₂_eq hbp]
      exact (hnrm i hi x h1 (by omega)).2
    · -- the tests on the bottom of a run
      have hlt := ord_lt_succ hs (hLpos i hi) yl (L := LL)
      have hin : D (x, ord s yl LL i) := hcells i hi x _ h1 h2 (Int.le_refl _) hlt
      have hbp : IsBoundaryPoint D x (ord s yl LL i) :=
        isBoundaryPoint_of_extE (Or.inl ⟨hin, h3⟩)
      refine ⟨by rw [← C.bd₁ _ _ hbp]; exact (hlam i hi x h1 (by omega)).1, ?_⟩
      rw [← C.norm₂_eq hbp]
      exact (hnrm i hi x h1 (by omega)).1

end MinCtx

end Tiling.Rect2
