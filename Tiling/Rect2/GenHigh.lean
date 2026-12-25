module

public import Tiling.Rect2.GenDescent
import Lean.Elab.Tactic.Omega

/-!
# A highest exterior edge

Let `T` be a minimal labeled tiling of a finite set `D` with a lower bound of the coordinates of
its cells, and let `M ≥ 1` bound the heights of the exterior edges. Then all edges of the tiling
have height at most `M + 1` (`LabTiling.IsMin.height_le`), and:

* **The two forms.** At an exterior horizontal edge of height `M`, the tile of `D` at the edge is
  a copy of `R` whose two vertical sides are low (their abscissas are low for the node of the edge),
  or a copy of `T` that belongs to a block of `m` copies of `T` with low ends whose bottom or top
  contains the edge (`IsMin.ext_below` for an edge with `D` below it, `IsMin.ext_above` for an edge
  with `D` above it). In either case an actual horizontal side of width `m` or `m r` with low ends
  contains the edge.
* **No `n` stacked blocks.** `n` blocks with the same left end and a low left end, stacked on top
  of each other, fill a rectangle of width `m r` and height `n s` that the copies of `R` also tile;
  the vertical sides of these copies of `R` have the lower neighbor of the node of the blocks as
  node, so the primary sum would decrease (`IsMin.no_stack`).
* **The descent.** Below a block of height `M` with a low left end there is an exterior edge, or
  another such block whose left end is congruent modulo `m` and differs by less than `m r`
  (`IsMin.descent`); iterating, every such block is the top of a finite stair of blocks whose last
  block has an exterior edge on its bottom (`IsMin.exists_stair`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

namespace MaxCtx

variable {m n r s : Nat} {D : Cell → Prop} {ρ : Bool} {T : LabTiling m n r s D} {K : Nat}

/-- **A tile with a horizontal side whose node has height `K - 1`.** Under the hypotheses of the
analysis of the largest height `K`, let the label at the left end of the bottom or of the top of
a tile have a horizontal node of height `K - 1`. If the tile is a copy of `R`, this label is the low
element of the node; if it is a copy of `T`, the tile belongs to a block with a low left end and the
same bottom. -/
theorem side_forms (h : MaxCtx ρ T K) {w hh : Nat} {a b y' : Int}
    (ht : (w, hh, (a, b)) ∈ T.placed) (hy : y' = b ∨ y' = b + hh)
    (hK : height ρ (nodeOf true (T.lam (a, y'))) + 1 = K) :
    (w = m ∧ hh = n ∧ IsLow ρ true (T.lam (a, y'))) ∨
    (w = r ∧ hh = s ∧ ∃ A, HasBlock m r s T.placed A b ∧ IsLow ρ true (T.lam (A, b)) ∧
      height ρ (nodeOf true (T.lam (A, b))) + 1 = K ∧ A ≤ a ∧ a + r ≤ A + (m : Int) * r ∧
      (r : Int) ∣ a - A) := by
  have hg := h.gen
  obtain ⟨hm, hn, hr, hs, hmr, _⟩ := hg
  have hmr' : m ≠ r := by
    intro e; unfold Nat.Coprime at hmr; rw [e, Nat.gcd_self] at hmr; omega
  have hc := T.tile_cases ht
  dsimp only at hc
  have hw : 2 ≤ w := by omega
  have hh2 : 2 ≤ hh := by omega
  -- the labels along the horizontal side on the line `y'`
  have hrun : ∀ x, a ≤ x → x ≤ a + w → T.lam (x, y') = (T.lam (a, y')).hz (x - a) := by
    refine T.label.hrun (fun x h1 h2 => ?_)
    rcases hy with rfl | rfl
    · exact tEdgeE_bottom T.tiling ht (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega)
    · exact tEdgeE_top T.tiling ht (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega)
  -- the vertical sides
  have hleft : ∀ y, b ≤ y → y ≤ b + hh → T.lam (a, y) = (T.lam (a, b)).vz (y - b) :=
    T.label.vrun (fun y h1 h2 => tEdgeN_left T.tiling ht (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega))
  have hright : ∀ y, b ≤ y → y ≤ b + hh → T.lam (a + w, y) = (T.lam (a + w, b)).vz (y - b) :=
    T.label.vrun (fun y h1 h2 => tEdgeN_right T.tiling ht (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega))
  -- a wall that is not low has height `K`
  have hwall : ∀ wl, (wl = a ∨ wl = a + w) → ¬ IsLow ρ true (T.lam (wl, y')) →
      TEdgeN D T.placed wl b ∧ htN ρ T.lam wl b = K := by
    intro wl hwl hnl
    have e1 : nodeOf false (T.lam (wl, y')) = nodeOf false (T.lam (wl, b)) := by
      rcases hwl with rfl | rfl
      · rw [hleft y' (by omega) (by omega), nodeOf_vz]
      · rw [hright y' (by omega) (by omega), nodeOf_vz]
    have e2 : nodeOf true (T.lam (wl, y')) = nodeOf true (T.lam (a, y')) := by
      rw [hrun wl (by omega) (by omega), nodeOf_hz]
    refine ⟨?_, ?_⟩
    · rcases hwl with rfl | rfl
      · exact tEdgeN_left T.tiling ht (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; omega)
      · exact tEdgeN_right T.tiling ht (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; omega)
    · unfold htN
      rw [← e1]
      rcases height_adj ρ true (T.lam (wl, y')) with h' | h'
      · have h2 : height ρ (nodeOf false (T.lam (wl, y'))) =
            height ρ (nodeOf true (T.lam (wl, y'))) + 1 := h'
        rw [h2, e2]; exact hK
      · exact absurd h' hnl
  rcases hc with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · -- a copy of `R`: its left end is low
    subst w hh
    left
    refine ⟨rfl, rfl, ?_⟩
    apply Classical.byContradiction
    intro hnl
    obtain ⟨he, hK'⟩ := hwall a (Or.inl rfl) hnl
    obtain ⟨y₀, h1, h2, hT1, _, _⟩ := h.side he hK'
    have e := tiling_eq_of_covers T.tiling hT1 ht (c := (a, b))
      (by unfold Covers InRect; dsimp only; omega) (by unfold Covers InRect; dsimp only; omega)
    exact hmr' (congrArg Prod.fst e).symm
  · -- a copy of `T`: it lies in a block
    subst w hh
    right
    refine ⟨rfl, rfl, ?_⟩
    obtain ⟨wl, hwl, hnl⟩ : ∃ wl, (wl = a ∨ wl = a + r) ∧ ¬ IsLow ρ true (T.lam (wl, y')) := by
      by_cases hl : IsLow ρ true (T.lam (a, y'))
      · refine ⟨a + r, Or.inr rfl, fun hl' => not_dvd_r h.gen ?_⟩
        have := (isLow_hz_iff (by omega) hl r).mp (by
          rw [← show T.lam (a + r, y') = (T.lam (a, y')).hz r by
            rw [hrun (a + r) (by omega) (by omega), show a + (r : Int) - a = r by omega]]
          exact hl')
        exact this
      · exact ⟨a, Or.inl rfl, hl⟩
    obtain ⟨he, hK'⟩ := hwall wl hwl hnl
    obtain ⟨A, y₀, hB, hlow, hC, hy1, hy2, hA1, hA2, hdr⟩ := h.block_of_side he hK'
    have hdA : (r : Int) ≤ wl - A := Int.le_of_dvd (by omega) hdr
    obtain ⟨k, hk, h3, h4⟩ := LabTiling.block_index (m := m) (r := r) (by omega) (A := A)
      (x := a) (by rcases hwl with rfl | rfl <;> omega) (by rcases hwl with rfl | rfl <;> omega)
    have e := tiling_eq_of_covers T.tiling (hB k hk) ht (c := (a, b))
      (by unfold Covers InRect; dsimp only; omega) (by unfold Covers InRect; dsimp only; omega)
    have e1 : A + (k : Int) * r = a := congrArg (fun t => t.2.2.1) e
    have e2 : y₀ = b := congrArg (fun t => t.2.2.2) e
    rw [e2] at hB hlow hC
    have hx := mul_succ_le (a := r) hk
    refine ⟨A, hB, hlow, hC, by have := mul_nonneg' k r; omega, by omega,
      ⟨(k : Int), by rw [Int.mul_comm]; omega⟩⟩

end MaxCtx

namespace LabTiling

variable {m n r s : Nat} {D : Cell → Prop} {ρ : Bool} {T : LabTiling m n r s D}

/-- The hypotheses of the analysis of the largest height `M + 1` hold for a minimal labeled
tiling whose exterior edges have heights at most `M ≥ 1`. -/
theorem IsMin.maxCtx {B : Int} (hmin : T.IsMin ρ B) (hlb : ∀ c, D c → B ≤ c.1 ∧ B ≤ c.2)
    (hfin : ∃ cells : List Cell, ∀ c, D c → c ∈ cells) (hg : IsGenPair m n r s) {M : Nat}
    (hM : 1 ≤ M) (hME : ∀ x y, ExtE D x y → htE ρ T.lam x y ≤ M)
    (hMN : ∀ x y, ExtN D x y → htN ρ T.lam x y ≤ M) : MaxCtx ρ T (M + 1) := by
  obtain ⟨h1, h2⟩ := hmin.height_le hlb hfin hg hM hME hMN
  exact ⟨hg, by omega, h1, h2, fun x y he => by have := hME x y he; omega,
    fun x y he => by have := hMN x y he; omega⟩

/-- **The two forms at an exterior edge with `D` below it.** In a minimal labeled tiling whose
exterior edges have heights at most `M ≥ 1`, let the east edge at `(x, y)` be exterior with the
cell `(x, y - 1)` in `D`, and let its height be `M`. Then the tile of `D` below the edge is a copy
of `R` at `(a, y - n)` whose upper left corner has the low element of the node of the edge as
label, or a copy of `T` in a block at `(A, y - s)` with a low left end (`λ(A, y) = λ(A, y - s)`). -/
theorem IsMin.ext_below {B : Int} (hmin : T.IsMin ρ B) (hlb : ∀ c, D c → B ≤ c.1 ∧ B ≤ c.2)
    (hfin : ∃ cells : List Cell, ∀ c, D c → c ∈ cells) (hg : IsGenPair m n r s) {M : Nat}
    (hM : 1 ≤ M) (hME : ∀ x y, ExtE D x y → htE ρ T.lam x y ≤ M)
    (hMN : ∀ x y, ExtN D x y → htN ρ T.lam x y ≤ M) {x y : Int} (hin : D (x, y - 1))
    (hout : ¬ D (x, y)) (hMe : htE ρ T.lam x y = M) :
    (∃ a, (m, n, (a, y - n)) ∈ T.placed ∧ a ≤ x ∧ x < a + m ∧ IsLow ρ true (T.lam (a, y))) ∨
    (∃ A, HasBlock m r s T.placed A (y - s) ∧ IsLow ρ true (T.lam (A, y - s)) ∧
      T.lam (A, y) = T.lam (A, y - s) ∧ A ≤ x ∧ x < A + (m : Int) * r) := by
  have h := hmin.maxCtx hlb hfin hg hM hME hMN
  obtain ⟨hm, hn, hr, hs, _, _⟩ := hg
  obtain ⟨⟨w, hh, a, b⟩, ht, hc⟩ := T.cover hin
  have hcs := T.tile_cases ht
  dsimp only at hcs
  unfold Covers InRect at hc
  dsimp only at hc
  have htop : b + hh = y := by
    have : ¬ (y < b + hh) := fun hlt =>
      hout (tiling_mem T.tiling ht (by unfold Covers InRect; dsimp only; omega))
    omega
  have hrun := T.label.hrun (y := y) (x₀ := a) (x₁ := a + w) (fun x' h1 h2 => by
    have := tEdgeE_top T.tiling ht (by dsimp only; omega) (x := x') (by dsimp only; omega)
      (by dsimp only; omega)
    dsimp only at this; rw [htop] at this; exact this) x (by omega) (by omega)
  have hK : height ρ (nodeOf true (T.lam (a, y))) + 1 = M + 1 := by
    unfold htE at hMe; rw [hrun, nodeOf_hz] at hMe; omega
  rcases h.side_forms ht (Or.inr htop.symm) hK with ⟨e1, e2, hl⟩ |
    ⟨e1, e2, A, hB, hlow, _, h1, h2, _⟩
  · left
    subst w hh
    exact ⟨a, by rw [show y - (n : Int) = b by omega]; exact ht, by omega, by omega, hl⟩
  · right
    subst w hh
    have hb : b = y - s := by omega
    rw [hb] at hB hlow
    have htopB := T.block_top (by omega) (by omega) (by omega) hB A (by omega)
      (by have := mul_nonneg' m r; omega)
    rw [show y - (s : Int) + s = y by omega, show A - A = 0 by omega, FP.hz_zero] at htopB
    exact ⟨A, hB, hlow, htopB, by omega, by omega⟩

/-- **The two forms at an exterior edge with `D` above it.** In a minimal labeled tiling whose
exterior edges have heights at most `M ≥ 1`, let the east edge at `(x, y)` be exterior with the
cell `(x, y)` in `D`, and let its height be `M`. Then the tile of `D` above the edge is a copy of
`R` at `(a, y)` whose lower left corner has the low element of the node of the edge as label, or a
copy of `T` in a block at `(A, y)` with a low left end. -/
theorem IsMin.ext_above {B : Int} (hmin : T.IsMin ρ B) (hlb : ∀ c, D c → B ≤ c.1 ∧ B ≤ c.2)
    (hfin : ∃ cells : List Cell, ∀ c, D c → c ∈ cells) (hg : IsGenPair m n r s) {M : Nat}
    (hM : 1 ≤ M) (hME : ∀ x y, ExtE D x y → htE ρ T.lam x y ≤ M)
    (hMN : ∀ x y, ExtN D x y → htN ρ T.lam x y ≤ M) {x y : Int} (hin : D (x, y))
    (hout : ¬ D (x, y - 1)) (hMe : htE ρ T.lam x y = M) :
    (∃ a, (m, n, (a, y)) ∈ T.placed ∧ a ≤ x ∧ x < a + m ∧ IsLow ρ true (T.lam (a, y))) ∨
    (∃ A, HasBlock m r s T.placed A y ∧ IsLow ρ true (T.lam (A, y)) ∧ A ≤ x ∧
      x < A + (m : Int) * r) := by
  have h := hmin.maxCtx hlb hfin hg hM hME hMN
  obtain ⟨hm, hn, hr, hs, _, _⟩ := hg
  obtain ⟨⟨w, hh, a, b⟩, ht, hc⟩ := T.cover hin
  have hcs := T.tile_cases ht
  dsimp only at hcs
  unfold Covers InRect at hc
  dsimp only at hc
  have hbot : b = y := by
    have : ¬ (b < y) := fun hlt =>
      hout (tiling_mem T.tiling ht (by unfold Covers InRect; dsimp only; omega))
    omega
  subst hbot
  have hrun := T.label.hrun (y := b) (x₀ := a) (x₁ := a + w) (fun x' h1 h2 =>
    tEdgeE_bottom T.tiling ht (by dsimp only; omega) (x := x') (by dsimp only; omega)
      (by dsimp only; omega)) x (by omega) (by omega)
  have hK : height ρ (nodeOf true (T.lam (a, b))) + 1 = M + 1 := by
    unfold htE at hMe; rw [hrun, nodeOf_hz] at hMe; omega
  rcases h.side_forms ht (Or.inl rfl) hK with ⟨e1, e2, hl⟩ | ⟨e1, e2, A, hB, hlow, _, h1, h2, _⟩
  · left
    subst w hh
    exact ⟨a, ht, by omega, by omega, hl⟩
  · right
    subst w hh
    exact ⟨A, hB, hlow, by omega, by omega⟩

/-- **No `n` stacked blocks.** In a minimal labeled tiling there are no `n` blocks at
`(A, y₀ + j s)`, `j < n`, whose lowest one has a low left end: the rectangle of width `m r` and
height `n s` that they fill is also tiled by the copies of `R` at `(A + i m, y₀ + j n)`; with the
labels `λ(A, y₀) V^j H^i` the vertical sides of these copies of `R` have the lower neighbor of the
node of the blocks as node, so the exchange decreases the primary sum. -/
theorem IsMin.no_stack {B : Int} (hmin : T.IsMin ρ B) (hg : IsGenPair m n r s) {A y₀ : Int}
    (hS : ∀ j : Nat, j < n → HasBlock m r s T.placed A (y₀ + (j : Int) * s))
    (hlow : IsLow ρ true (T.lam (A, y₀))) : False := by
  obtain ⟨hm, hn, hr, hs, hmr, _⟩ := hg
  have hW : ((m * r : Nat) : Int) = (m : Int) * r := Int.natCast_mul m r
  have hH : ((n * s : Nat) : Int) = (n : Int) * s := Int.natCast_mul n s
  have hW0 := mul_nonneg' m r
  have hH0 := mul_nonneg' n s
  obtain ⟨g₀, hg₀⟩ : ∃ g, T.lam (A, y₀) = g := ⟨_, rfl⟩
  have hB0 := hS 0 (by omega)
  rw [show y₀ + ((0 : Nat) : Int) * s = y₀ by omega] at hB0
  have hlast : ∀ q : Nat, 0 < q → A + ((q - 1 : Nat) : Int) * r + r = A + (q : Int) * r := by
    intro q hq
    have := Int.natCast_add (q - 1) 1
    rw [show q - 1 + 1 = q by omega] at this
    rw [this, Int.add_mul, Int.natCast_one, Int.one_mul]; omega
  -- the labels on the perimeter of the stack
  have hleft : ∀ y, y₀ ≤ y → y ≤ y₀ + (n : Int) * s → T.lam (A, y) = g₀.vz (y - y₀) := by
    rw [← hg₀]
    exact T.label.vrun (fun y' h1 h2 => by
      obtain ⟨j, hj, h3, h4⟩ := block_index (m := n) (r := s) (by omega) (A := y₀) (x := y') h1 h2
      have := hS j hj 0 (by omega)
      rw [show A + ((0 : Nat) : Int) * r = A by omega] at this
      exact tEdgeN_left T.tiling this (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega))
  have hbot : ∀ x, A ≤ x → x ≤ A + (m : Int) * r → T.lam (x, y₀) = g₀.hz (x - A) := by
    intro x h1 h2
    rw [T.block_bottom (by omega) (by omega) hB0 x h1 h2, hg₀]
  have hright : ∀ y, y₀ ≤ y → y ≤ y₀ + (n : Int) * s →
      T.lam (A + (m : Int) * r, y) = g₀.vz (y - y₀) := by
    have hbase : T.lam (A + (m : Int) * r, y₀) = g₀ := by
      rw [hbot _ (by omega) (Int.le_refl _), show A + (m : Int) * r - A = (m : Int) * r by omega,
        FP.hz_of_dvd _ (Int.dvd_mul_right _ _)]
    rw [← hbase]
    exact T.label.vrun (fun y' h1 h2 => by
      obtain ⟨j, hj, h3, h4⟩ := block_index (m := n) (r := s) (by omega) (A := y₀) (x := y') h1 h2
      have := tEdgeN_right T.tiling (hS j hj (m - 1) (by omega)) (by dsimp only; omega)
        (y := y') (by dsimp only; omega) (by dsimp only; omega)
      dsimp only at this
      rw [hlast m (by omega)] at this
      exact this)
  have htop : ∀ x, A ≤ x → x ≤ A + (m : Int) * r →
      T.lam (x, y₀ + (n : Int) * s) = g₀.hz (x - A) := by
    intro x h1 h2
    have hBl := hS (n - 1) (by omega)
    have e1 : y₀ + ((n - 1 : Nat) : Int) * s + s = y₀ + (n : Int) * s := by
      have := Int.natCast_add (n - 1) 1
      rw [show n - 1 + 1 = n by omega] at this
      rw [this, Int.add_mul, Int.natCast_one, Int.one_mul]; omega
    have := T.block_top (by omega) (by omega) (by omega) hBl x h1 h2
    rw [e1] at this
    rw [this, hleft _ (by have := mul_nonneg' (n - 1) s; omega) (by
        have := mul_succ_le (a := s) (show n - 1 < n by omega); omega),
      show y₀ + ((n - 1 : Nat) : Int) * s - y₀ = ((n - 1 : Nat) : Int) * s by omega,
      FP.vz_of_dvd _ (Int.dvd_mul_left _ _)]
  -- the old tiles (the copies of `T` of the stack) and the new tiles (copies of `R`)
  have hmemT := fun u => mem_grid (a := r) (b := s) (k := m) (l := n) (by omega) (by omega)
    (x₀ := A) (y₀ := y₀) u
  have hmemR := fun u => mem_grid (a := m) (b := n) (k := r) (l := s) (by omega) (by omega)
    (x₀ := A) (y₀ := y₀) u
  have hold : ∀ u, u ∈ bricksOf r s (m * r, n * s, (A, y₀)) →
      u ∈ T.placed ∧ ∀ d, Covers u d → InRect (m * r) (n * s) (A, y₀) d := by
    intro u hu
    obtain ⟨k, j, hk, hj, rfl⟩ := (hmemT u).mp hu
    have h1 := mul_succ_le (a := r) hk
    have h2 := mul_succ_le (a := s) hj
    have h3 := mul_nonneg' k r
    have h4 := mul_nonneg' j s
    refine ⟨hS j hj k hk, fun d hd => ?_⟩
    unfold Covers at hd; unfold InRect at hd ⊢; dsimp only at hd ⊢
    rw [hW, hH]
    omega
  have hcov : ∀ c, InRect (m * r) (n * s) (A, y₀) c →
      ∃ u, u ∈ bricksOf r s (m * r, n * s, (A, y₀)) ∧ Covers u c :=
    fun c hc => ((grid_tiling (by omega) (by omega) A y₀).2.2 c).mp hc
  have hsize' : ∀ z, z ∈ ([(m, n)] : List (Nat × Nat)) → z ∈ genSizes m n r s := by
    intro z hz; rw [List.mem_singleton.mp hz]; exact List.mem_cons_self
  have hnew : IsRectTiling (genSizes m n r s) (InRect (m * r) (n * s) (A, y₀))
      (bricksOf m n (r * m, s * n, (A, y₀))) :=
    tiling_mono_sizes (tiling_congr (grid_tiling (by omega) (by omega) A y₀) (fun c => by
      rw [Nat.mul_comm r m, Nat.mul_comm s n])) hsize'
  have hper : ∀ i j : Int, 0 ≤ i → i ≤ ((m * r : Nat) : Int) → 0 ≤ j → j ≤ ((n * s : Nat) : Int) →
      (i = 0 ∨ i = ((m * r : Nat) : Int) ∨ j = 0 ∨ j = ((n * s : Nat) : Int)) →
      T.lam (A + i, y₀ + j) = (g₀.vz j).hz i := by
    intro i j h1 h2 h3 h4 h5
    rw [hW, hH] at *
    rcases h5 with rfl | rfl | rfl | rfl
    · rw [Int.add_zero, hleft _ (by omega) (by omega), FP.hz_zero, show y₀ + j - y₀ = j by omega]
    · rw [hright _ (by omega) (by omega), FP.hz_of_dvd _ (Int.dvd_mul_right _ _),
        show y₀ + j - y₀ = j by omega]
    · rw [Int.add_zero, hbot _ (by omega) (by omega), FP.vz_zero, show A + i - A = i by omega]
    · rw [htop _ (by omega) (by omega), FP.vz_of_dvd _ (Int.dvd_mul_left _ _),
        show A + i - A = i by omega]
  have hL1 : ∀ i j : Int, 0 ≤ i → i < ((m * r : Nat) : Int) → 0 ≤ j → j ≤ ((n * s : Nat) : Int) →
      ¬ SameTile (bricksOf m n (r * m, s * n, (A, y₀))) (A + i, y₀ + j) (A + i, y₀ + j - 1) →
      (g₀.vz j).hz (i + 1) = ((g₀.vz j).hz i).hz 1 := by
    intro i j _ _ _ _ _
    rw [FP.hz_add]
  have hL2 : ∀ i j : Int, 0 ≤ i → i ≤ ((m * r : Nat) : Int) → 0 ≤ j → j < ((n * s : Nat) : Int) →
      ¬ SameTile (bricksOf m n (r * m, s * n, (A, y₀))) (A + i, y₀ + j) (A + i - 1, y₀ + j) →
      (g₀.vz (j + 1)).hz i = ((g₀.vz j).hz i).vz 1 := by
    intro i j h1 h2 h3 h4 hns
    rw [hW] at h2
    rw [hH] at h4
    by_cases hmi : (m : Int) ∣ i
    · rw [FP.hz_of_dvd _ hmi, FP.hz_of_dvd _ hmi, FP.vz_add]
    · exfalso
      apply hns
      have hi0 : i ≠ 0 := by intro e; rw [e] at hmi; exact hmi (Int.dvd_zero _)
      obtain ⟨k, hk, h5, h6⟩ := block_index (m := r) (r := m) (by omega) (A := A)
        (x := A + i - 1) (by omega) (by rw [Int.mul_comm (r : Int)]; omega)
      obtain ⟨l, hl, h7, h8⟩ := block_index (m := s) (r := n) (by omega) (A := y₀)
        (x := y₀ + j) (by omega) (by rw [Int.mul_comm (s : Int)]; omega)
      have h9 : A + i < A + (k : Int) * m + m := by
        apply Classical.byContradiction
        intro hc
        apply hmi
        rw [show i = (k : Int) * m + m by omega]
        exact Int.dvd_add (Int.dvd_mul_left _ _) (Int.dvd_refl _)
      refine ⟨(m, n, (A + (k : Int) * m, y₀ + (l : Int) * n)), (hmemR _).mpr ⟨k, l, hk, hl, rfl⟩,
        ?_, ?_⟩ <;> (unfold InRect; dsimp only; omega)
  obtain ⟨T', hlam', hbd, hprim, _⟩ := T.exchange (by omega) (by omega) (by omega) (by omega)
    hold hcov (grid_nodup (by omega) (by omega) A y₀) hnew (fun i j => (g₀.vz j).hz i) hper
    hL1 hL2 ρ B
  have hclosed : ∀ i j : Int, 0 ≤ i → i ≤ (m : Int) * r → 0 ≤ j → j ≤ (n : Int) * s →
      T'.lam (A + i, y₀ + j) = (g₀.vz j).hz i := by
    intro i j h1 h2 h3 h4
    rw [hlam']
    by_cases hin : A < A + i ∧ A + i < A + ((m * r : Nat) : Int) ∧ y₀ < y₀ + j ∧
        y₀ + j < y₀ + ((n * s : Nat) : Int)
    · rw [ite_eq_left hin, show A + i - A = i by omega, show y₀ + j - y₀ = j by omega]
    · rw [ite_eq_right hin]
      apply hper i j h1 (by rw [hW]; omega) h3 (by rw [hH]; omega)
      rw [hW, hH] at hin ⊢
      omega
  -- the levels
  obtain ⟨hV, hVe⟩ : ∃ v, height ρ (nodeOf false g₀) = v := ⟨_, rfl⟩
  have hC : height ρ (nodeOf true g₀) = hV + 1 := by
    have := hlow; unfold IsLow at this; rw [hg₀] at this
    have e : height ρ (nodeOf false g₀) + 1 = height ρ (nodeOf true g₀) := this
    omega
  have hold_prim : lsum (primTerm ρ T.lam) (bricksOf r s (m * r, n * s, (A, y₀))) =
      m * (n * (r * s * (hV + 1))) := by
    rw [lsum_grid (by omega) (by omega), ← rsum_const m (n * (r * s * (hV + 1)))]
    refine rsum_congr (fun k hk => ?_)
    rw [← rsum_const n (r * s * (hV + 1))]
    refine rsum_congr (fun j hj => ?_)
    have h1 := mul_succ_le (a := r) hk
    have h2 := mul_succ_le (a := s) hj
    have h3 := mul_nonneg' k r
    have h4 := mul_nonneg' j s
    unfold primTerm level
    dsimp only
    have hmr' : r ≠ m := by
      intro e; unfold Nat.Coprime at hmr; rw [e, Nat.gcd_self] at hmr; omega
    rw [ite_eq_right hmr', T.block_bottom (by omega) (by omega) (hS j hj) _ (by omega) (by omega),
      hleft _ (by omega) (by omega), show y₀ + (j : Int) * s - y₀ = (j : Int) * s by omega,
      FP.vz_of_dvd _ (Int.dvd_mul_left _ _), nodeOf_hz, hC]
  have hnew_prim : lsum (primTerm ρ T'.lam) (bricksOf m n (r * m, s * n, (A, y₀))) =
      r * (s * (m * n * hV)) := by
    rw [lsum_grid (by omega) (by omega), ← rsum_const r (s * (m * n * hV))]
    refine rsum_congr (fun i hi => ?_)
    rw [← rsum_const s (m * n * hV)]
    refine rsum_congr (fun j hj => ?_)
    have h1 := mul_succ_le (a := m) hi
    have h2 := mul_succ_le (a := n) hj
    rw [Int.mul_comm (r : Int)] at h1
    rw [Int.mul_comm (s : Int)] at h2
    have h3 := mul_nonneg' i m
    have h4 := mul_nonneg' j n
    unfold primTerm level
    dsimp only
    rw [ite_eq_left rfl, hclosed _ _ (by omega) (by omega) (by omega) (by omega),
      FP.hz_of_dvd _ (Int.dvd_mul_left _ _), nodeOf_vz, hVe]
  rw [hold_prim, hnew_prim] at hprim
  have e1 : r * (s * (m * n * hV)) = (m * n * r * s) * hV := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  have e2 : m * (n * (r * s * (hV + 1))) = (m * n * r * s) * hV + m * n * r * s := by
    rw [show m * (n * (r * s * (hV + 1))) = (m * n * r * s) * (hV + 1) by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm], Nat.mul_succ]
  have hP : 0 < m * n * r * s :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  rw [e1, e2] at hprim
  exact hmin.not_lt T' hbd (Or.inl (by omega))

/-- **The descent below a block of height `M`.** In a minimal labeled tiling whose exterior
edges have heights at most `M ≥ 1`, below a block at `(A, y₀)` with a low left end and a horizontal
node of height `M` there is a cell outside `D`, or a block at `(A', y₀ - s)` with a low left end, a
horizontal node of height `M`, `A' ≡ A (mod m)` and `|A' - A| < m r`. -/
theorem IsMin.descent {B : Int} (hmin : T.IsMin ρ B) (hlb : ∀ c, D c → B ≤ c.1 ∧ B ≤ c.2)
    (hfin : ∃ cells : List Cell, ∀ c, D c → c ∈ cells) (hg : IsGenPair m n r s) {M : Nat}
    (hM : 1 ≤ M) (hME : ∀ x y, ExtE D x y → htE ρ T.lam x y ≤ M)
    (hMN : ∀ x y, ExtN D x y → htN ρ T.lam x y ≤ M) {A y₀ : Int}
    (hB : HasBlock m r s T.placed A y₀) (hlow : IsLow ρ true (T.lam (A, y₀)))
    (hMC : height ρ (nodeOf true (T.lam (A, y₀))) = M) :
    (∃ x, A ≤ x ∧ x < A + (m : Int) * r ∧ ¬ D (x, y₀ - 1)) ∨
    (∃ A', HasBlock m r s T.placed A' (y₀ - s) ∧ IsLow ρ true (T.lam (A', y₀ - s)) ∧
      height ρ (nodeOf true (T.lam (A', y₀ - s))) = M ∧ (m : Int) ∣ A' - A ∧
      A - (m : Int) * r < A' ∧ A' < A + (m : Int) * r) := by
  have h := hmin.maxCtx hlb hfin hg hM hME hMN
  by_cases hD : ∀ x, A ≤ x → x < A + (m : Int) * r → D (x, y₀ - 1)
  · right
    obtain ⟨A', h1, h2, h3, h4⟩ := hmin.block_below hlb h hB hlow (by omega) hD
    exact ⟨A', h1, h2, by omega, h4⟩
  · left
    apply Classical.byContradiction
    intro hn
    exact hD (fun x h1 h2 => Classical.byContradiction (fun hx => hn ⟨x, h1, h2, hx⟩))

/-- **The stair below a block of height `M`.** In a minimal labeled tiling whose exterior edges
have heights at most `M ≥ 1`, every block at `(A, y₀)` with a low left end and a horizontal node of
height `M` is the first of blocks at `(A_j, y₀ - j s)`, `j ≤ k`, with low left ends and horizontal
nodes of height `M`, such that consecutive left ends are congruent modulo `m` and differ by less
than `m r`, and such that a cell just below the last block lies outside `D`. -/
theorem IsMin.exists_stair {B : Int} (hmin : T.IsMin ρ B) (hlb : ∀ c, D c → B ≤ c.1 ∧ B ≤ c.2)
    (hfin : ∃ cells : List Cell, ∀ c, D c → c ∈ cells) (hg : IsGenPair m n r s) {M : Nat}
    (hM : 1 ≤ M) (hME : ∀ x y, ExtE D x y → htE ρ T.lam x y ≤ M)
    (hMN : ∀ x y, ExtN D x y → htN ρ T.lam x y ≤ M) {A y₀ : Int}
    (hB : HasBlock m r s T.placed A y₀) (hlow : IsLow ρ true (T.lam (A, y₀)))
    (hMC : height ρ (nodeOf true (T.lam (A, y₀))) = M) :
    ∃ (k : Nat) (As : Nat → Int), As 0 = A ∧
      (∀ j : Nat, j ≤ k → HasBlock m r s T.placed (As j) (y₀ - (j : Int) * s) ∧
        IsLow ρ true (T.lam (As j, y₀ - (j : Int) * s)) ∧
        height ρ (nodeOf true (T.lam (As j, y₀ - (j : Int) * s))) = M) ∧
      (∀ j : Nat, j < k → (m : Int) ∣ As (j + 1) - As j ∧ As j - (m : Int) * r < As (j + 1) ∧
        As (j + 1) < As j + (m : Int) * r) ∧
      ∃ x, As k ≤ x ∧ x < As k + (m : Int) * r ∧ ¬ D (x, y₀ - (k : Int) * s - 1) := by
  have hs : 2 ≤ s := hg.2.2.2.1
  have hm : 2 ≤ m := hg.1
  have hr : 2 ≤ r := hg.2.2.1
  have key : ∀ N : Nat, ∀ A y₀ : Int, (y₀ - B).toNat ≤ N → HasBlock m r s T.placed A y₀ →
      IsLow ρ true (T.lam (A, y₀)) → height ρ (nodeOf true (T.lam (A, y₀))) = M →
      ∃ (k : Nat) (As : Nat → Int), As 0 = A ∧
        (∀ j : Nat, j ≤ k → HasBlock m r s T.placed (As j) (y₀ - (j : Int) * s) ∧
          IsLow ρ true (T.lam (As j, y₀ - (j : Int) * s)) ∧
          height ρ (nodeOf true (T.lam (As j, y₀ - (j : Int) * s))) = M) ∧
        (∀ j : Nat, j < k → (m : Int) ∣ As (j + 1) - As j ∧ As j - (m : Int) * r < As (j + 1) ∧
          As (j + 1) < As j + (m : Int) * r) ∧
        ∃ x, As k ≤ x ∧ x < As k + (m : Int) * r ∧ ¬ D (x, y₀ - (k : Int) * s - 1) := by
    intro N
    induction N with
    | zero =>
      intro A y₀ hN hB hlow hMC
      rcases hmin.descent hlb hfin hg hM hME hMN hB hlow hMC with ⟨x, h1, h2, h3⟩ |
        ⟨A', hB', _, _, _⟩
      · refine ⟨0, fun _ => A, rfl, fun j hj => ?_, fun j hj => absurd hj (by omega), x, h1, h2,
          by rw [show y₀ - ((0 : Nat) : Int) * s - 1 = y₀ - 1 by omega]; exact h3⟩
        rw [show j = 0 by omega, show y₀ - ((0 : Nat) : Int) * s = y₀ by omega]
        exact ⟨hB, hlow, hMC⟩
      · exfalso
        have hc := tiling_mem T.tiling (hB' 0 (by omega))
          (c := (A' + ((0 : Nat) : Int) * r, y₀ - s)) (by unfold Covers InRect; dsimp only; omega)
        have := (hlb _ hc).2
        dsimp only at this
        omega
    | succ N ih =>
      intro A y₀ hN hB hlow hMC
      rcases hmin.descent hlb hfin hg hM hME hMN hB hlow hMC with ⟨x, h1, h2, h3⟩ |
        ⟨A', hB', hlow', hMC', hd, hlt1, hlt2⟩
      · refine ⟨0, fun _ => A, rfl, fun j hj => ?_, fun j hj => absurd hj (by omega), x, h1, h2,
          by rw [show y₀ - ((0 : Nat) : Int) * s - 1 = y₀ - 1 by omega]; exact h3⟩
        rw [show j = 0 by omega, show y₀ - ((0 : Nat) : Int) * s = y₀ by omega]
        exact ⟨hB, hlow, hMC⟩
      · have hc := tiling_mem T.tiling (hB' 0 (by omega))
          (c := (A' + ((0 : Nat) : Int) * r, y₀ - s)) (by unfold Covers InRect; dsimp only; omega)
        have hB2 := (hlb _ hc).2
        dsimp only at hB2
        obtain ⟨k, As, h0, hall, hstep, x, h1, h2, h3⟩ :=
          ih A' (y₀ - s) (by omega) hB' hlow' hMC'
        have hsucc : ∀ j : Nat, y₀ - ((j + 1 : Nat) : Int) * s = y₀ - s - (j : Int) * s := by
          intro j
          rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]; omega
        refine ⟨k + 1, fun j => if j = 0 then A else As (j - 1), by simp, fun j hj => ?_,
          fun j hj => ?_, x, ?_⟩
        · by_cases hj0 : j = 0
          · rw [hj0, show y₀ - ((0 : Nat) : Int) * s = y₀ by omega]
            exact ⟨hB, hlow, hMC⟩
          · have e : j = (j - 1) + 1 := by omega
            dsimp only
            rw [ite_eq_right hj0, e, hsucc, show j - 1 + 1 - 1 = j - 1 by omega]
            exact hall (j - 1) (by omega)
        · by_cases hj0 : j = 0
          · subst hj0
            dsimp only
            rw [ite_eq_right (by omega), ite_eq_left rfl, show 0 + 1 - 1 = 0 by omega, h0]
            exact ⟨hd, hlt1, hlt2⟩
          · dsimp only
            rw [ite_eq_right (by omega), ite_eq_right hj0, show j + 1 - 1 = (j - 1) + 1 by omega]
            exact hstep (j - 1) (by omega)
        · dsimp only
          rw [ite_eq_right (by omega), show k + 1 - 1 = k by omega, hsucc]
          exact ⟨h1, h2, h3⟩
  exact key (y₀ - B).toNat A y₀ (Nat.le_refl _) hB hlow hMC

end LabTiling

/-- **The largest height of an exterior edge.** For a finite set `D` with at least one cell and
any labeling, there is `M ≥ 1` that bounds the heights of all exterior edges and is the height of
some exterior edge. -/
theorem exists_maxExt {m s : Nat} {D : Cell → Prop} (ρ : Bool) (lam : Cell → FP m s)
    (hfin : ∃ cells : List Cell, ∀ c, D c → c ∈ cells) (hne : ∃ c, D c) :
    ∃ M, 1 ≤ M ∧ (∀ x y, ExtE D x y → htE ρ lam x y ≤ M) ∧
      (∀ x y, ExtN D x y → htN ρ lam x y ≤ M) ∧
      ∃ x y, (ExtE D x y ∧ htE ρ lam x y = M) ∨ (ExtN D x y ∧ htN ρ lam x y = M) := by
  have hfin' := hfin
  obtain ⟨cells, hcells⟩ := hfin
  let U : Nat → Prop := fun k => (∀ x y, ExtE D x y → htE ρ lam x y ≤ k) ∧
    (∀ x y, ExtN D x y → htN ρ lam x y ≤ k)
  have hbound : U (LabTiling.edgeBound ρ lam cells) := by
    refine ⟨fun x y he => ?_, fun x y he => ?_⟩
    · rcases he with ⟨hc, _⟩ | ⟨_, hc⟩
      · have := le_lsum_of_mem (fun c => htE ρ lam c.1 c.2 + htE ρ lam c.1 (c.2 + 1) +
          htN ρ lam c.1 c.2 + htN ρ lam (c.1 + 1) c.2) (hcells _ hc)
        unfold LabTiling.edgeBound; dsimp only at this; omega
      · have := le_lsum_of_mem (fun c => htE ρ lam c.1 c.2 + htE ρ lam c.1 (c.2 + 1) +
          htN ρ lam c.1 c.2 + htN ρ lam (c.1 + 1) c.2) (hcells _ hc)
        unfold LabTiling.edgeBound; dsimp only at this
        rw [show y - 1 + 1 = y by omega] at this
        omega
    · rcases he with ⟨hc, _⟩ | ⟨_, hc⟩
      · have := le_lsum_of_mem (fun c => htE ρ lam c.1 c.2 + htE ρ lam c.1 (c.2 + 1) +
          htN ρ lam c.1 c.2 + htN ρ lam (c.1 + 1) c.2) (hcells _ hc)
        unfold LabTiling.edgeBound; dsimp only at this; omega
      · have := le_lsum_of_mem (fun c => htE ρ lam c.1 c.2 + htE ρ lam c.1 (c.2 + 1) +
          htN ρ lam c.1 c.2 + htN ρ lam (c.1 + 1) c.2) (hcells _ hc)
        unfold LabTiling.edgeBound; dsimp only at this
        rw [show x - 1 + 1 = x by omega] at this
        omega
  obtain ⟨K, hK, hK'⟩ := exists_first (fun k => ¬ U k) ⟨_, fun hn => hn hbound⟩
  have hU : U K := Classical.not_not.mp hK
  obtain ⟨x₀, y₀, hpos⟩ := exists_ext_pos ρ lam hfin' hne
  have hK1 : 1 ≤ K := by
    rcases hpos with ⟨he, hp⟩ | ⟨he, hp⟩
    · have := hU.1 x₀ y₀ he; omega
    · have := hU.2 x₀ y₀ he; omega
  refine ⟨K, hK1, hU.1, hU.2, ?_⟩
  have hnot : ¬ U (K - 1) := hK' (K - 1) (by omega)
  apply Classical.byContradiction
  intro hno
  apply hnot
  refine ⟨fun x y he => ?_, fun x y he => ?_⟩
  · have h1 := hU.1 x y he
    have h2 : htE ρ lam x y ≠ K := fun e => hno ⟨x, y, Or.inl ⟨he, e⟩⟩
    omega
  · have h1 := hU.2 x y he
    have h2 : htN ρ lam x y ≠ K := fun e => hno ⟨x, y, Or.inr ⟨he, e⟩⟩
    omega

/-- A finite set of cells has a lower bound for the coordinates of its cells. -/
theorem exists_lower_bound {D : Cell → Prop} (hfin : ∃ cells : List Cell, ∀ c, D c → c ∈ cells) :
    ∃ B : Int, ∀ c, D c → B ≤ c.1 ∧ B ≤ c.2 := by
  obtain ⟨cells, hcells⟩ := hfin
  have key : ∀ l : List Cell, ∃ B : Int, ∀ c, c ∈ l → B ≤ c.1 ∧ B ≤ c.2 := by
    intro l
    induction l with
    | nil => exact ⟨0, fun c hc => by simp at hc⟩
    | cons d l ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨min B (min d.1 d.2), fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · omega
      · have := hB c hc; omega
  obtain ⟨B, hB⟩ := key cells
  exact ⟨B, fun c hc => hB c (hcells c hc)⟩

/-- **Minimal labeled tilings of a tiled region.** If a region has a tiling by `R` and `T`, it has
a minimal labeled tiling whose label at a given boundary point `o` is `1`, and this labeling is the
first labeling of a labeled tiling with both groups whose second label at `o` is `1`. -/
theorem exists_min_gtiling {m n r s : Nat} {D : Cell → Prop} (hD : IsRegion D)
    {placed : List (Nat × Nat × Cell)} (hT : IsRectTiling (genSizes m n r s) D placed) {o : Cell}
    (ho : IsBoundaryPoint D o.1 o.2) (ρ : Bool) (B : Int) :
    ∃ T : LabTiling m n r s D, T.IsMin ρ B ∧ T.lam o = FP.one ∧
      ∃ G : GTiling m n r s D, G.placed = T.placed ∧ G.lam₁ = T.lam ∧ G.lam₂ o = FP.one := by
  obtain ⟨G₀, _, h1, _⟩ := exists_gtiling hD hT o FP.one FP.one
  obtain ⟨T, hmin, hbd⟩ := exists_isMin ρ B G₀.toLab
  have hTo : T.lam o = FP.one := by
    have := hbd o.1 o.2 ho
    rw [show ((o.1, o.2) : Cell) = o from rfl] at this
    rw [this]; exact h1
  obtain ⟨G, hG1, hG2, hG3⟩ := exists_gtiling_of_label₁ hD T.tiling T.label o FP.one
  exact ⟨T, hmin, hTo, G, hG1, hG2, hG3⟩

end Tiling.Rect2
