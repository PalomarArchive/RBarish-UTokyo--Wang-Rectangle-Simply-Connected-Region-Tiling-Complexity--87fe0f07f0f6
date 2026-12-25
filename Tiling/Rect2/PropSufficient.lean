module

public import Tiling.Rect2.PropDefs
import Lean.Elab.Tactic.Omega

/-!
# The tests suffice: a proposed stair is cut out of the minimal tiling

Let `D` be a region with a tiling by `R = m × n` and `T = r × s`, let `β₁`, `β₂` be its boundary
values for a base point `o` (`BVals`), and let the east edge at `(xt, yt)` be a chosen edge
(`TopEdge`). A *minimal context* (`MinCtx`) consists of a labeled tiling that is minimal for the
root of kind `ρ` (`LabTiling.IsMin`), a second labeling of the same tiling, and the agreement of
both labelings with `β₁`, `β₂` at the boundary points; it exists for every tiled region
(`exists_minCtx`).

At an exterior horizontal edge with `D` below it (above it) whose first label is `p H^(x - A)`,
where `p` is the low element of the node of the chosen edge, the analysis of a highest exterior
edge gives an actual side of one copy of `R` or of a block of `m` copies of `T`; its left end is
congruent to `A` modulo `m`, and with the normalized second label of the edge it is an anchor in
the sense of the extraction lemma (`MinCtx.anchor_below`, `MinCtx.anchor_above`). Hence a stair
that passes the tests satisfies the hypotheses of the extraction lemma (`MinCtx.stairHyp`), all its
proposed tiles are tiles of the minimal tiling (`MinCtx.stair_tiles`), and the cells of `D` outside
the stair have a tiling (`MinCtx.tileable_diff_stair`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

variable {m n r s : Nat} {D' : Cell → Prop}

/-- **A minimal context.** A labeled tiling of `D` that is minimal for the root of kind `ρ` and the
lower bound `B` of the coordinates, a labeling of the same tiling in the second group, and the
agreement of the two labelings with the boundary values `β₁`, `β₂`. -/
structure MinCtx (m n r s : Nat) (D : Cell → Prop) (ρ : Bool) (β₁ : Cell → FP m s)
    (β₂ : Cell → FP r n) where
  /-- The minimal labeled tiling. -/
  T : LabTiling m n r s D
  /-- The same tiling with both labelings. -/
  G : GTiling m n r s D
  /-- The lower bound of the coordinates used in the secondary sum. -/
  B : Int
  /-- The labeled tiling is minimal. -/
  min : T.IsMin ρ B
  /-- `B` bounds the coordinates of the cells from below. -/
  lb : ∀ c, D c → B ≤ c.1 ∧ B ≤ c.2
  /-- Both describe the same tiling. -/
  placed : G.placed = T.placed
  /-- The first labelings agree. -/
  lam₁ : G.lam₁ = T.lam
  /-- The first labeling has the boundary values `β₁`. -/
  bd₁ : ∀ x y, IsBoundaryPoint D x y → T.lam (x, y) = β₁ (x, y)
  /-- The second labeling has the boundary values `β₂`. -/
  bd₂ : ∀ x y, IsBoundaryPoint D x y → G.lam₂ (x, y) = β₂ (x, y)

/-- **Minimal contexts exist** for every tiled region and boundary values at a boundary point. -/
theorem exists_minCtx {D : Cell → Prop} (hD : IsRegion D)
    (htile : Tileable (genSizes m n r s) D) {o : Cell} (ho : IsBoundaryPoint D o.1 o.2)
    {β₁ : Cell → FP m s} {β₂ : Cell → FP r n} (hb₁ : BVals (genSizes m n r s) D o β₁)
    (hb₂ : BVals (genSizes m n r s) D o β₂) (ρ : Bool) : Nonempty (MinCtx m n r s D ρ β₁ β₂) := by
  obtain ⟨placed, hT⟩ := htile
  obtain ⟨B, hB⟩ := exists_lower_bound hD.2.1
  obtain ⟨T, hmin, hTo, G, hG1, hG2, hG3⟩ := exists_min_gtiling hD hT ho ρ B
  exact ⟨⟨T, G, B, hmin, hB, hG1, hG2, hb₁ T.placed T.lam T.tiling T.label hTo,
    hb₂ G.placed G.lam₂ G.tiling G.label₂ hG3⟩⟩

/-! ### Labels along the sides of a tile -/

theorem LabTiling.lam_top (T : LabTiling m n r s D') {w h : Nat} {a b : Int}
    (ht : (w, h, (a, b)) ∈ T.placed) (hh : 0 < h) :
    ∀ x, a ≤ x → x ≤ a + w → T.lam (x, b + h) = (T.lam (a, b + h)).hz (x - a) :=
  T.label.hrun (fun _ h1 h2 => tEdgeE_top T.tiling ht hh h1 h2)

theorem LabTiling.lam_bottom (T : LabTiling m n r s D') {w h : Nat} {a b : Int}
    (ht : (w, h, (a, b)) ∈ T.placed) (hh : 0 < h) :
    ∀ x, a ≤ x → x ≤ a + w → T.lam (x, b) = (T.lam (a, b)).hz (x - a) :=
  T.label.hrun (fun _ h1 h2 => tEdgeE_bottom T.tiling ht hh h1 h2)

/-- The normalized second label is constant along the bottom of a block. -/
theorem GTiling.norm₂_block_bottom (G : GTiling m n r s D') (hr : 0 < r) (hs : 0 < s)
    {A y₀ : Int} (hB : HasBlock m r s G.placed A y₀) :
    ∀ x, A ≤ x → x ≤ A + m * r → G.norm₂ x y₀ = G.norm₂ A y₀ := by
  have hrow : ∀ c, c < m → (r, s, (A + r * c, y₀)) ∈ G.placed := fun c hc => by
    rw [Int.mul_comm]; exact hB c hc
  intro x h1 h2
  by_cases hx : x = A + m * r
  · have := G.norm₂_run_bottom hs hrow m (Nat.le_refl _)
    rw [show A + (r : Int) * (m : Nat) = x by rw [hx, Int.mul_comm]] at this
    exact this
  · obtain ⟨c, hc, hc1, hc2⟩ := exists_block (m := m) hr h1 (by omega)
    rw [G.norm₂_bottom (hrow c hc) hs (x := x) hc1 (by omega)]
    exact G.norm₂_run_bottom hs hrow c (by omega)

/-- The normalized second label is constant along the top of a block. -/
theorem GTiling.norm₂_block_top (G : GTiling m n r s D') (hr : 0 < r) (hs : 0 < s)
    {A y₀ : Int} (hB : HasBlock m r s G.placed A y₀) :
    ∀ x, A ≤ x → x ≤ A + m * r → G.norm₂ x (y₀ + s) = G.norm₂ A (y₀ + s) := by
  have hrow : ∀ c, c < m → (r, s, (A + r * c, y₀)) ∈ G.placed := fun c hc => by
    rw [Int.mul_comm]; exact hB c hc
  intro x h1 h2
  by_cases hx : x = A + m * r
  · have := G.norm₂_run_top hs hrow m (Nat.le_refl _)
    rw [show A + (r : Int) * (m : Nat) = x by rw [hx, Int.mul_comm]] at this
    exact this
  · obtain ⟨c, hc, hc1, hc2⟩ := exists_block (m := m) hr h1 (by omega)
    rw [G.norm₂_top (hrow c hc) hs (x := x) hc1 (by omega)]
    exact G.norm₂_run_top hs hrow c (by omega)

namespace MinCtx

variable {D : Cell → Prop} {ρ : Bool} {β₁ : Cell → FP m s} {β₂ : Cell → FP r n}
  (C : MinCtx m n r s D ρ β₁ β₂)

theorem norm₂_eq {x y : Int} (h : IsBoundaryPoint D x y) : C.G.norm₂ x y = nlab β₂ x y := by
  unfold GTiling.norm₂ nlab; rw [C.bd₂ x y h]

theorem htE_eq {x y : Int} (h : IsBoundaryPoint D x y) : htE ρ C.T.lam x y = htE ρ β₁ x y := by
  unfold htE; rw [C.bd₁ x y h]

theorem htN_eq {x y : Int} (h : IsBoundaryPoint D x y) : htN ρ C.T.lam x y = htN ρ β₁ x y := by
  unfold htN; rw [C.bd₁ x y h]

variable {xt yt : Int}

/-- The bounds for the heights of the exterior edges in the minimal tiling. -/
theorem maxE (htop : TopEdge ρ D β₁ xt yt) :
    ∀ x y, ExtE D x y → htE ρ C.T.lam x y ≤ htE ρ β₁ xt yt := fun x y he => by
  rw [C.htE_eq (isBoundaryPoint_of_extE he)]; exact htop.maxE x y he

theorem maxN (htop : TopEdge ρ D β₁ xt yt) :
    ∀ x y, ExtN D x y → htN ρ C.T.lam x y ≤ htE ρ β₁ xt yt := fun x y he => by
  rw [C.htN_eq (isBoundaryPoint_of_extN he)]; exact htop.maxN x y he

/-- The low element of the node of the chosen edge is low. -/
theorem isLow_lowElt (htop : TopEdge ρ D β₁ xt yt)
    (hfin : ∃ cells : List Cell, ∀ c, D c → c ∈ cells) : IsLow ρ true (lowElt β₁ xt yt) := by
  have h := htop.one_le hfin
  unfold htE at h
  exact isLow_rep (N := nodeOf true (β₁ (xt, yt))) (by omega)

theorem height_lowElt (a : Int) :
    height ρ (nodeOf true ((lowElt β₁ xt yt).hz a)) = htE ρ β₁ xt yt := by
  unfold htE lowElt; rw [nodeOf_hz, nodeOf_strip]

/-- A label of the form `p H^a` that is low has `m ∣ a`. -/
theorem dvd_of_low (hm : 0 < m) (htop : TopEdge ρ D β₁ xt yt)
    (hfin : ∃ cells : List Cell, ∀ c, D c → c ∈ cells) {a : Int}
    (h : IsLow ρ true ((lowElt β₁ xt yt).hz a)) : (m : Int) ∣ a :=
  (isLow_hz_iff hm (isLow_lowElt htop hfin) a).mp h

/-! ### Anchors at exterior edges -/

/-- **An anchor at an exterior edge with `D` below it.** -/
theorem anchor_below (hg : IsGenPair m n r s) (htop : TopEdge ρ D β₁ xt yt)
    (hfin : ∃ cells : List Cell, ∀ c, D c → c ∈ cells) {A x y : Int} {V : FP r n}
    (hx1 : A ≤ x) (hx2 : x < A + m * r) (hin : D (x, y - 1)) (hout : ¬ D (x, y))
    (h1 : β₁ (x, y) = (lowElt β₁ xt yt).hz (x - A)) (h2 : nlab β₂ x y = V)
    (hsup : ∀ x', A ≤ x' → x' < A + m * r → D (x', y - 1)) : Anchor C.G A y V := by
  obtain ⟨hm, hn, hr, hs, _, _⟩ := hg
  have hbp : IsBoundaryPoint D x y := isBoundaryPoint_of_extE (Or.inr ⟨hout, hin⟩)
  have hTx : C.T.lam (x, y) = (lowElt β₁ xt yt).hz (x - A) := by rw [C.bd₁ x y hbp, h1]
  have hM : htE ρ C.T.lam x y = htE ρ β₁ xt yt := by
    unfold htE; rw [hTx]; exact height_lowElt (x - A)
  have hnorm : C.G.norm₂ x y = V := by rw [C.norm₂_eq hbp, h2]
  have hsupp : ∀ x', A ≤ x' → x' < A + m * r → D (x', if false then y else y - 1) := by
    simpa using hsup
  rcases C.min.ext_below C.lb hfin ⟨hm, hn, hr, hs, by assumption, by assumption⟩
      (htop.one_le hfin) (C.maxE htop) (C.maxN htop) hin hout hM with
    ⟨a, ha, ha1, ha2, hlow⟩ | ⟨A', hB, hlow, hAA, hA1, hA2⟩
  · have hlab := C.T.lam_top ha (by omega) x ha1 (by omega)
    rw [show y - (n : Int) + n = y by omega, hTx] at hlab
    have ea : C.T.lam (a, y) = (lowElt β₁ xt yt).hz (a - A) := by
      rw [FP.eq_hz_neg hlab.symm, FP.hz_add]; congr 1; omega
    rw [ea] at hlow
    have hd := dvd_of_low (by omega) htop hfin hlow
    have ha' : (m, n, (a, y - n)) ∈ C.G.placed := by rw [C.placed]; exact ha
    refine ⟨a, false, true, hd, by omega, by simp only [ite_true]; omega,
      fun _ => by simpa using ha', fun h => absurd h (by decide), ?_, hsupp⟩
    rw [← hnorm]
    have := C.G.norm₂_top ha' (by omega) (x := x) ha1 (by omega)
    rw [show y - (n : Int) + n = y by omega] at this
    exact this.symm
  · have hB' : HasBlock m r s C.G.placed A' (y - s) := by rw [C.placed]; exact hB
    have hlab := C.T.block_top (by omega) (by omega) (by omega) hB x hA1 (by omega)
    rw [show y - (s : Int) + s = y by omega, hTx] at hlab
    have ea : C.T.lam (A', y - s) = (lowElt β₁ xt yt).hz (A' - A) := by
      rw [FP.eq_hz_neg hlab.symm, FP.hz_add]; congr 1; omega
    rw [ea] at hlow
    have hd := dvd_of_low (by omega) htop hfin hlow
    refine ⟨A', false, false, hd, by omega, by simp only [Bool.false_eq_true, ite_false]; omega,
      fun h => absurd h (by decide), fun _ i hi => ?_, ?_, hsupp⟩
    · simp only [Bool.false_eq_true, ite_false]
      rw [Int.mul_comm]; exact hB' i hi
    · rw [← hnorm]
      have := C.G.norm₂_block_top (by omega) (by omega) hB' x hA1 (by omega)
      rw [show y - (s : Int) + s = y by omega] at this
      exact this.symm

/-- **An anchor at an exterior edge with `D` above it.** -/
theorem anchor_above (hg : IsGenPair m n r s) (htop : TopEdge ρ D β₁ xt yt)
    (hfin : ∃ cells : List Cell, ∀ c, D c → c ∈ cells) {A x y : Int} {V : FP r n}
    (hx1 : A ≤ x) (hx2 : x < A + m * r) (hin : D (x, y)) (hout : ¬ D (x, y - 1))
    (h1 : β₁ (x, y) = (lowElt β₁ xt yt).hz (x - A)) (h2 : nlab β₂ x y = V)
    (hsup : ∀ x', A ≤ x' → x' < A + m * r → D (x', y)) : Anchor C.G A y V := by
  obtain ⟨hm, hn, hr, hs, _, _⟩ := hg
  have hbp : IsBoundaryPoint D x y := isBoundaryPoint_of_extE (Or.inl ⟨hin, hout⟩)
  have hTx : C.T.lam (x, y) = (lowElt β₁ xt yt).hz (x - A) := by rw [C.bd₁ x y hbp, h1]
  have hM : htE ρ C.T.lam x y = htE ρ β₁ xt yt := by
    unfold htE; rw [hTx]; exact height_lowElt (x - A)
  have hnorm : C.G.norm₂ x y = V := by rw [C.norm₂_eq hbp, h2]
  have hsupp : ∀ x', A ≤ x' → x' < A + m * r → D (x', if true then y else y - 1) := by
    simpa using hsup
  rcases C.min.ext_above C.lb hfin ⟨hm, hn, hr, hs, by assumption, by assumption⟩
      (htop.one_le hfin) (C.maxE htop) (C.maxN htop) hin hout hM with
    ⟨a, ha, ha1, ha2, hlow⟩ | ⟨A', hB, hlow, hA1, hA2⟩
  · have hlab := C.T.lam_bottom ha (by omega) x ha1 (by omega)
    rw [hTx] at hlab
    have ea : C.T.lam (a, y) = (lowElt β₁ xt yt).hz (a - A) := by
      rw [FP.eq_hz_neg hlab.symm, FP.hz_add]; congr 1; omega
    rw [ea] at hlow
    have hd := dvd_of_low (by omega) htop hfin hlow
    have ha' : (m, n, (a, y)) ∈ C.G.placed := by rw [C.placed]; exact ha
    refine ⟨a, true, true, hd, by omega, by simp only [ite_true]; omega,
      fun _ => by simpa using ha', fun h => absurd h (by decide), ?_, hsupp⟩
    rw [← hnorm]
    exact (C.G.norm₂_bottom ha' (by omega) (x := x) ha1 (by omega)).symm
  · have hB' : HasBlock m r s C.G.placed A' y := by rw [C.placed]; exact hB
    have hlab := C.T.block_bottom (by omega) (by omega) hB x hA1 (by omega)
    rw [hTx] at hlab
    have ea : C.T.lam (A', y) = (lowElt β₁ xt yt).hz (A' - A) := by
      rw [FP.eq_hz_neg hlab.symm, FP.hz_add]; congr 1; omega
    rw [ea] at hlow
    have hd := dvd_of_low (by omega) htop hfin hlow
    refine ⟨A', true, false, hd, by omega, by simp only [Bool.false_eq_true, ite_false]; omega,
      fun h => absurd h (by decide), fun _ i hi => ?_, ?_, hsupp⟩
    · simp only [ite_true]
      rw [Int.mul_comm]; exact hB' i hi
    · rw [← hnorm]
      exact (C.G.norm₂_block_bottom (by omega) (by omega) hB' x hA1 (by omega)).symm

theorem ord_lt_succ (hs : 0 < s) {L : Nat → Nat} {i : Nat} (hL : 0 < L i) (y₀ : Int) :
    ord s y₀ L i < ord s y₀ L (i + 1) := by
  rw [ord_succ]
  have := Int.mul_pos (show (0 : Int) < s by omega) (show (0 : Int) < L i by omega)
  omega

/-- **The hypotheses of the extraction lemma** hold for a stair that passes the tests. -/
theorem stairHyp (hg : IsGenPair m n r s) (htop : TopEdge ρ D β₁ xt yt)
    (hfin : ∃ cells : List Cell, ∀ c, D c → c ∈ cells) {xl : Int} {k : Nat} {A : Nat → Int}
    {L : Nat → Nat} {y₀ : Int} (h : PropOK m n r s D β₁ β₂ xt yt xl k A L y₀) :
    StairHyp C.G k A L y₀ (nlab β₂ xl y₀) := by
  have hs : 0 < s := by have := hg.2.2.2.1; omega
  refine ⟨h.len, fun i hi => ?_, h.cells, fun hk => ?_, fun hk => ?_, fun i hi hx => ?_,
    fun i hi hx => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.step i hi
    have := Int.dvd_sub (h.low (i + 1) hi) (h.low i (by omega))
    rw [show A (i + 1) - xt + (FP.lastExp true (β₁ (xt, yt)) : Int) -
      (A i - xt + (FP.lastExp true (β₁ (xt, yt)) : Int)) = A (i + 1) - A i by omega] at this
    exact ⟨this, h1, h2, h3⟩
  · have h01 := ord_lt_succ hs (h.len 0 hk).1 y₀ (i := 0)
    have hb := h.bot 0 hk xl h.lo.1 h.lo.2.1 h.lo.2.2
    exact C.anchor_above hg htop hfin h.lo.1 h.lo.2.1
      (h.cells 0 hk xl y₀ h.lo.1 h.lo.2.1 (Int.le_refl _) h01) h.lo.2.2 hb.1 hb.2
      (fun x' h1 h2 => h.cells 0 hk x' y₀ h1 h2 (Int.le_refl _) h01)
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have hlt := ord_lt_succ hs (h.len i (by omega)).1 y₀
    have hyt := h.hi.2.2
    have hout : ¬ D (xt, ord s y₀ L (i + 1)) := by rw [hyt]; exact htop.above
    have hin : D (xt, ord s y₀ L (i + 1) - 1) := by rw [hyt]; exact htop.below
    have h1 : A i ≤ xt := by have := h.hi.1; rwa [Nat.add_sub_cancel] at this
    have h2 : xt < A i + m * r := by have := h.hi.2.1; rwa [Nat.add_sub_cancel] at this
    have ht := h.top i (by omega) xt h1 h2 hout
    exact C.anchor_below hg htop hfin h1 h2 hin hout ht.1 ht.2
      (fun x' h1 h2 => h.cells i (by omega) x' _ h1 h2 (by omega) (by omega))
  · obtain ⟨x, h1, h2, h3⟩ := hx
    have hlt := ord_lt_succ hs (h.len i (by omega)).1 y₀
    have ht := h.top i (by omega) x h1 h2 h3
    exact C.anchor_below hg htop hfin h1 h2
      (h.cells i (by omega) x _ h1 h2 (by omega) (by omega)) h3 ht.1 ht.2
      (fun x' h1 h2 => h.cells i (by omega) x' _ h1 h2 (by omega) (by omega))
  · obtain ⟨x, h1, h2, h3⟩ := hx
    have hlt := ord_lt_succ hs (h.len (i + 1) hi).1 y₀
    have hb := h.bot (i + 1) hi x h1 h2 h3
    exact C.anchor_above hg htop hfin h1 h2
      (h.cells (i + 1) hi x _ h1 h2 (Int.le_refl _) hlt) h3 hb.1 hb.2
      (fun x' h1 h2 => h.cells (i + 1) hi x' _ h1 h2 (Int.le_refl _) hlt)

/-- **The proposed tiles are tiles of the minimal tiling.** -/
theorem stair_tiles (hg : IsGenPair m n r s) (htop : TopEdge ρ D β₁ xt yt)
    (hfin : ∃ cells : List Cell, ∀ c, D c → c ∈ cells) {xl : Int} {k : Nat} {A : Nat → Int}
    {L : Nat → Nat} {y₀ : Int} (h : PropOK m n r s D β₁ β₂ xt yt xl k A L y₀) :
    ∀ i, i < k → ∀ c, c < m → ∀ l, l < L i →
      (r, s, (A i + r * c, ord s y₀ L i + s * l)) ∈ C.T.placed := by
  intro i hi c hc l hl
  have := (C.G.extraction hg k A L y₀ _ (C.stairHyp hg htop hfin h) i hi).1 c hc l hl
  rw [C.placed] at this
  exact this

/-- The cells of a run are covered by its proposed tiles. -/
theorem runCell_cover (hr : 0 < r) (hs : 0 < s) {A : Nat → Int} {L : Nat → Nat} {y₀ : Int}
    {i : Nat} {c : Cell} (hc : RunCell m r s A L y₀ i c) :
    ∃ cc, cc < m ∧ ∃ l, l < L i ∧ Covers (r, s, (A i + r * cc, ord s y₀ L i + s * l)) c := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  obtain ⟨cc, hcc, hc1, hc2⟩ := exists_block (m := m) hr h1 h2
  rw [ord_succ, Int.mul_comm (s : Int)] at h4
  obtain ⟨l, hl, hl1, hl2⟩ := exists_block (m := L i) hs h3 h4
  exact ⟨cc, hcc, l, hl, by unfold Covers InRect; dsimp only; omega⟩

/-- A proposed tile covers only cells of its run. -/
theorem runCell_of_covers {A : Nat → Int} {L : Nat → Nat} {y₀ : Int} {i cc l : Nat}
    (hcc : cc < m) (hl : l < L i) {c : Cell}
    (hc : Covers (r, s, (A i + r * cc, ord s y₀ L i + s * l)) c) : RunCell m r s A L y₀ i c := by
  unfold Covers InRect at hc
  dsimp only at hc
  have e1 := mul_succ_le (a := r) hcc
  have e2 := mul_succ_le (a := s) hl
  have e3 := mul_nonneg' cc r
  have e4 := mul_nonneg' l s
  rw [Int.mul_comm (r : Int)] at hc
  rw [Int.mul_comm (s : Int)] at hc
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [ord_succ, Int.mul_comm (s : Int)]
  omega

include C in
/-- **The cells outside a stair that passes the tests have a tiling.** -/
theorem tileable_diff_stair (hg : IsGenPair m n r s) (htop : TopEdge ρ D β₁ xt yt)
    (hfin : ∃ cells : List Cell, ∀ c, D c → c ∈ cells) {xl : Int} {k : Nat} {A : Nat → Int}
    {L : Nat → Nat} {y₀ : Int} (h : PropOK m n r s D β₁ β₂ xt yt xl k A L y₀) :
    Tileable (genSizes m n r s) (fun c => D c ∧ ¬ StairCell m r s k A L y₀ c) := by
  classical
  have hr : 0 < r := by have := hg.2.2.1; omega
  have hs : 0 < s := by have := hg.2.2.2.1; omega
  have hts := C.stair_tiles hg htop hfin h
  refine ⟨_, tiling_diff C.T.tiling (fun t => decide (∃ i, i < k ∧ ∃ cc, cc < m ∧ ∃ l, l < L i ∧
    t = (r, s, (A i + r * cc, ord s y₀ L i + s * l)))) (fun c => ⟨fun hc => ?_, ?_⟩)⟩
  · obtain ⟨i, hi, hc⟩ := hc
    obtain ⟨cc, hcc, l, hl, hcov⟩ := runCell_cover hr hs hc
    exact ⟨_, hts i hi cc hcc l hl, decide_eq_true ⟨i, hi, cc, hcc, l, hl, rfl⟩, hcov⟩
  · rintro ⟨t, _, hP, hc⟩
    obtain ⟨i, hi, cc, hcc, l, hl, rfl⟩ := of_decide_eq_true hP
    exact ⟨i, hi, runCell_of_covers hcc hl hc⟩

/-- **The cells outside a tile of the minimal tiling have a tiling.** -/
theorem tileable_diff_tile {t : Nat × Nat × Cell} (ht : t ∈ C.T.placed) :
    (∀ c, Covers t c → D c) ∧ Tileable (genSizes m n r s) (fun c => D c ∧ ¬ Covers t c) := by
  classical
  refine ⟨fun c hc => tiling_mem C.T.tiling ht hc, _, tiling_diff C.T.tiling
    (fun t' => decide (t' = t)) (fun c => ⟨fun hc => ⟨t, ht, decide_eq_true rfl, hc⟩, ?_⟩)⟩
  rintro ⟨t', _, hP, hc⟩
  rw [of_decide_eq_true hP] at hc
  exact hc

end MinCtx

end Tiling.Rect2
