module

public import Tiling.Rect2.GenBelow
public import Tiling.Rect2.GenTrans
import Lean.Elab.Tactic.Omega

/-!
# The largest height of an edge of a minimal labeled tiling

Let `T` be a minimal labeled tiling of a finite set `D` (`LabTiling.IsMin`), let the exterior edges
have heights at most `M ≥ 1`, and let `K` be the largest height of an edge of the tiling. If
`K > M`, every block with a low left end whose horizontal node has height `K - 1` lies on another
such block, unless an exterior edge of height `K - 1` lies on its bottom: the copies of `R` that
could lie below it are excluded by minimality (`IsMin.block_below`). If `K ≥ M + 2`, no exterior
edge has height `K - 1`, so a vertical edge of height `K` would give an infinite descent of blocks
in the finite set `D` (`IsMin.no_vertical`). A horizontal edge of height `K` is excluded in the
same way after the exchange of the coordinates and of the names of the tiles, which preserves
minimality. Hence all edges of a minimal labeled tiling have height at most `M + 1`
(`IsMin.height_le`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

namespace LabTiling

variable {m n r s : Nat} {D : Cell → Prop} {ρ : Bool} {T : LabTiling m n r s D}

/-- **The block below a block.** In a minimal labeled tiling, under the hypotheses of the
analysis of the largest height `K`, a block at `(A, y₀)` with a low left end and a horizontal node
of height `K - 1`, all of whose cells just below belong to `D`, lies on a block at `(A', y₀ - s)`
with a low left end, a horizontal node of height `K - 1`, `A' ≡ A (mod m)` and `|A' - A| < m r`. -/
theorem IsMin.block_below {B : Int} (hmin : T.IsMin ρ B) (hlb : ∀ c, D c → B ≤ c.1 ∧ B ≤ c.2)
    {K : Nat} (h : MaxCtx ρ T K) {A y₀ : Int} (hB : HasBlock m r s T.placed A y₀)
    (hlow : IsLow ρ true (T.lam (A, y₀))) (hC : height ρ (nodeOf true (T.lam (A, y₀))) + 1 = K)
    (hD : ∀ x, A ≤ x → x < A + (m : Int) * r → D (x, y₀ - 1)) :
    ∃ A', HasBlock m r s T.placed A' (y₀ - s) ∧ IsLow ρ true (T.lam (A', y₀ - s)) ∧
      height ρ (nodeOf true (T.lam (A', y₀ - s))) + 1 = K ∧ (m : Int) ∣ A' - A ∧
      A - (m : Int) * r < A' ∧ A' < A + (m : Int) * r := by
  rcases h.below_block hB hlow hC hD with h1 | h1
  · exact h1
  · exact (hmin.not_rows_below hlb h.gen hB hlow h1).elim

/-- **No vertical edge of the largest height `K` if `K` exceeds the exterior heights by two.** In
a minimal labeled tiling of a set with a lower bound `B`, under the hypotheses of the analysis of
the largest height `K`, if every exterior horizontal edge has height less than `K - 1`, then no
vertical edge of the tiling has height `K`: otherwise the blocks below one another would descend
forever. -/
theorem IsMin.no_vertical {B : Int} (hmin : T.IsMin ρ B) (hlb : ∀ c, D c → B ≤ c.1 ∧ B ≤ c.2)
    {K : Nat} (h : MaxCtx ρ T K) (hext : ∀ x y, ExtE D x y → htE ρ T.lam x y + 1 < K)
    {x y : Int} (he : TEdgeN D T.placed x y) : htN ρ T.lam x y ≠ K := by
  intro hK
  have hg := h.gen
  obtain ⟨hm, hn, hr, hs, _, _⟩ := hg
  obtain ⟨A, y₀, hB, hlow, hC, _, _, _, _, _⟩ := h.block_of_side he hK
  have step : ∀ j : Nat, ∃ A', HasBlock m r s T.placed A' (y₀ - (j : Int) * s) ∧
      IsLow ρ true (T.lam (A', y₀ - (j : Int) * s)) ∧
      height ρ (nodeOf true (T.lam (A', y₀ - (j : Int) * s))) + 1 = K := by
    intro j
    induction j with
    | zero =>
      refine ⟨A, ?_⟩
      rw [show y₀ - ((0 : Nat) : Int) * s = y₀ by omega]
      exact ⟨hB, hlow, hC⟩
    | succ j ih =>
      obtain ⟨A', hB', hlow', hC'⟩ := ih
      have e : y₀ - ((j + 1 : Nat) : Int) * s = y₀ - (j : Int) * s - s := by
        rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]; omega
      rw [e]
      have hbot := T.block_bottom (by omega) (by omega) hB'
      obtain ⟨A'', hB'', hlow'', hC'', _⟩ := hmin.block_below hlb h hB' hlow' hC' (by
        intro x h1 h2
        apply Classical.byContradiction
        intro hn
        have hc : D (x, y₀ - (j : Int) * s) := by
          obtain ⟨k, hk, h3, h4⟩ := block_index (m := m) (r := r) (by omega) h1 h2
          exact tiling_mem T.tiling (hB' k hk) (by unfold Covers InRect; dsimp only; omega)
        have := hext x _ (Or.inl ⟨hc, hn⟩)
        unfold htE at this
        rw [hbot x h1 (by omega), nodeOf_hz] at this
        omega)
      exact ⟨A'', hB'', hlow'', hC''⟩
  -- the descent leaves the set
  obtain ⟨A', hB', _, _⟩ := step ((y₀ - B).toNat + 1)
  have hc := tiling_mem T.tiling (hB' 0 (by omega))
    (c := (A' + ((0 : Nat) : Int) * r, y₀ - (((y₀ - B).toNat + 1 : Nat) : Int) * s))
    (by unfold Covers InRect; dsimp only; omega)
  have h1 := (hlb _ hc).2
  dsimp only at h1
  have h2 : (((y₀ - B).toNat + 1 : Nat) : Int) * 2 ≤ (((y₀ - B).toNat + 1 : Nat) : Int) * s :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

/-- A bound for the heights of the edges at the cells of a list. -/
def edgeBound {m s : Nat} (ρ : Bool) (lam : Cell → FP m s) (cells : List Cell) : Nat :=
  lsum (fun c => htE ρ lam c.1 c.2 + htE ρ lam c.1 (c.2 + 1) + htN ρ lam c.1 c.2 +
    htN ρ lam (c.1 + 1) c.2) cells

theorem le_edgeBound (T : LabTiling m n r s D) (ρ : Bool) {cells : List Cell}
    (hcells : ∀ c, D c → c ∈ cells) :
    (∀ x y, TEdgeE D T.placed x y → htE ρ T.lam x y ≤ edgeBound ρ T.lam cells) ∧
    (∀ x y, TEdgeN D T.placed x y → htN ρ T.lam x y ≤ edgeBound ρ T.lam cells) := by
  refine ⟨fun x y he => ?_, fun x y he => ?_⟩
  · rcases he.1 with hc | hc
    · have := le_lsum_of_mem (fun c => htE ρ T.lam c.1 c.2 + htE ρ T.lam c.1 (c.2 + 1) +
        htN ρ T.lam c.1 c.2 + htN ρ T.lam (c.1 + 1) c.2) (hcells _ hc)
      unfold edgeBound; dsimp only at this; omega
    · have := le_lsum_of_mem (fun c => htE ρ T.lam c.1 c.2 + htE ρ T.lam c.1 (c.2 + 1) +
        htN ρ T.lam c.1 c.2 + htN ρ T.lam (c.1 + 1) c.2) (hcells _ hc)
      unfold edgeBound; dsimp only at this
      rw [show y - 1 + 1 = y by omega] at this
      omega
  · rcases he.1 with hc | hc
    · have := le_lsum_of_mem (fun c => htE ρ T.lam c.1 c.2 + htE ρ T.lam c.1 (c.2 + 1) +
        htN ρ T.lam c.1 c.2 + htN ρ T.lam (c.1 + 1) c.2) (hcells _ hc)
      unfold edgeBound; dsimp only at this; omega
    · have := le_lsum_of_mem (fun c => htE ρ T.lam c.1 c.2 + htE ρ T.lam c.1 (c.2 + 1) +
        htN ρ T.lam c.1 c.2 + htN ρ T.lam (c.1 + 1) c.2) (hcells _ hc)
      unfold edgeBound; dsimp only at this
      rw [show x - 1 + 1 = x by omega] at this
      omega

/-- **The edges of a minimal labeled tiling have height at most `M + 1`**, where `M ≥ 1` bounds
the heights of the exterior edges (for a finite set `D` with a lower bound `B` of the coordinates
of its cells). -/
theorem IsMin.height_le {B : Int} (hmin : T.IsMin ρ B) (hlb : ∀ c, D c → B ≤ c.1 ∧ B ≤ c.2)
    (hfin : ∃ cells : List Cell, ∀ c, D c → c ∈ cells) (hg : IsGenPair m n r s) {M : Nat}
    (hM : 1 ≤ M) (hME : ∀ x y, ExtE D x y → htE ρ T.lam x y ≤ M)
    (hMN : ∀ x y, ExtN D x y → htN ρ T.lam x y ≤ M) :
    (∀ x y, TEdgeE D T.placed x y → htE ρ T.lam x y ≤ M + 1) ∧
    (∀ x y, TEdgeN D T.placed x y → htN ρ T.lam x y ≤ M + 1) := by
  obtain ⟨cells, hcells⟩ := hfin
  let U : Nat → Prop := fun k => (∀ x y, TEdgeE D T.placed x y → htE ρ T.lam x y ≤ k) ∧
    (∀ x y, TEdgeN D T.placed x y → htN ρ T.lam x y ≤ k)
  obtain ⟨K, hK, hK'⟩ := exists_first (fun k => ¬ U k)
    ⟨edgeBound ρ T.lam cells, fun hn => hn (T.le_edgeBound ρ hcells)⟩
  have hU : U K := Classical.not_not.mp hK
  by_cases hle : K ≤ M + 1
  · exact ⟨fun x y he => Nat.le_trans (hU.1 x y he) hle,
      fun x y he => Nat.le_trans (hU.2 x y he) hle⟩
  · exfalso
    -- an edge of height `K`
    have hnot : ¬ U (K - 1) := hK' (K - 1) (by omega)
    have hctx : MaxCtx ρ T K :=
      ⟨hg, by omega, hU.1, hU.2, fun x y he => by have := hME x y he; omega,
        fun x y he => by have := hMN x y he; omega⟩
    by_cases hv : ∃ x y, TEdgeN D T.placed x y ∧ htN ρ T.lam x y = K
    · obtain ⟨x, y, he, hKe⟩ := hv
      exact hmin.no_vertical hlb hctx (fun x y he => by have := hME x y he; omega) he hKe
    · -- a horizontal edge of height `K`; exchange the coordinates
      have hh : ∃ x y, TEdgeE D T.placed x y ∧ htE ρ T.lam x y = K := by
        apply Classical.byContradiction
        intro hno
        apply hnot
        refine ⟨fun x y he => ?_, fun x y he => ?_⟩
        · have h1 := hU.1 x y he
          have h2 : htE ρ T.lam x y ≠ K := fun e => hno ⟨x, y, he, e⟩
          omega
        · have h1 := hU.2 x y he
          have h2 : htN ρ T.lam x y ≠ K := fun e => hv ⟨x, y, he, e⟩
          omega
      obtain ⟨x, y, he, hKe⟩ := hh
      have hD : ∀ c, trD D c ↔ D (c.2, c.1) := fun c => Iff.rfl
      have hmin' := hmin.trans hg hD
      have hctx' := hctx.trans hD
      have hlb' : ∀ c, trD D c → B ≤ c.1 ∧ B ≤ c.2 := fun c hc => by
        have := hlb _ hc; exact ⟨this.2, this.1⟩
      have he' : TEdgeN (trD D) (T.trans hD).placed y x := by
        rw [trans_placed, tEdgeN_tr hD]; exact he
      apply hmin'.no_vertical hlb' hctx' (fun a b hab => ?_) he'
      · rw [show htN (!ρ) (T.trans hD).lam y x = htE ρ T.lam x y from htN_tr ρ T.lam y x]
        exact hKe
      · rw [extE_tr hD] at hab
        have := hMN b a hab
        rw [show htE (!ρ) (T.trans hD).lam a b = htN ρ T.lam b a from htE_tr ρ T.lam a b]
        omega

end LabTiling

end Tiling.Rect2
