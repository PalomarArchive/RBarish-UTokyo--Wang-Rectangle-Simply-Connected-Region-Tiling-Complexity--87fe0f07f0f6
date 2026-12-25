module

public import Tiling.Rect2.BarSelect
import Lean.Elab.Tactic.Omega

/-!
# A bar and a second rectangle: the selected slab, cells to the east

Three exchanges of whole rectangles, as statements about tilings (`IsRectTiling`):

* `slab_from_piles_slab`: `k` piles followed by a slab become a slab followed by `k` piles
  (a sequence of `k` slides);
* `slab_from_slab_piles`: a slab followed by `k` piles become `k` piles followed by a slab;
* `slab_from_piles`: `r` piles become `m` slabs (a turn).

**The selected slab** (`SelectHyp.slab_east`): let the label of a highest boundary point
`v = (x, y)` be `w V^e`, and let the cells of `D` at `v` lie to the east of `v`. Then some
tiling of `D` has the slab at `(x, y - e)`. If the east edge at `v` lies inside a post, this
post is the first post of the slab at `(x, y - e)`; otherwise the tiling has a high pile at
`(x, y - e)`, followed by a run of `k ≥ 1` high piles. If the right side of the run has an inner
point, a slab follows the run, and `k` slides move it to `(x, y - e)`. Otherwise the run fills
rows of `D` of length `k m`, which are not short; so `k ≥ r`, and a turn of the first `r` piles
gives the slab.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

variable {m r s : Nat}

/-- The bars of `k` piles at `(a + m t, y₀)` tile the rectangle `k m × s` at `(a, y₀)`. -/
theorem piles_tiling (hm : 2 ≤ m) (k : Nat) (a y₀ : Int) :
    IsRectTiling (barSizes m r s) (InRect (k * m) s (a, y₀)) (bricksOf m 1 (k * m, s, (a, y₀))) :=
  tiling_mono_sizes (bricksOf_tiling m 1 (by omega) (by omega) (k * m, s, (a, y₀))
    (Nat.dvd_mul_left m k) (Nat.one_dvd s))
    (fun z hz => by rw [List.mem_singleton.mp hz]; exact List.mem_cons_self)

/-- The `m` slabs at `(a + r t, y₀)` tile the rectangle `m r × s` at `(a, y₀)`. -/
theorem slabs_tiling (hs : 2 ≤ s) (hr : 1 ≤ r) (a y₀ : Int) :
    IsRectTiling (barSizes m r s) (InRect (m * r) s (a, y₀)) (bricksOf r s (m * r, s, (a, y₀))) :=
  tiling_mono_sizes (bricksOf_tiling r s (by omega) (by omega) (m * r, s, (a, y₀))
    (Nat.dvd_mul_left r m) (Nat.dvd_refl s))
    (fun z hz => by rw [List.mem_singleton.mp hz]; exact List.mem_cons_of_mem _ List.mem_cons_self)

theorem mem_slabs (hs : 2 ≤ s) (hr : 1 ≤ r) (a y₀ : Int) {t : Nat} (ht : t < m) :
    (r, s, (a + (r : Int) * t, y₀)) ∈ bricksOf r s (m * r, s, (a, y₀)) := by
  refine (mem_bricksOf r s (m * r, s, (a, y₀)) _).mpr ⟨t, 0, ?_, ?_, ?_⟩
  · show t < m * r / r
    rw [Nat.mul_div_cancel _ (by omega)]
    exact ht
  · show 0 < s / s
    rw [Nat.div_self (by omega)]
    omega
  · show (r, s, (a + (r : Int) * t, y₀)) =
      (r, s, (a + (r : Int) * t, y₀ + (s : Int) * ((0 : Nat) : Int)))
    rw [show y₀ + (s : Int) * ((0 : Nat) : Int) = y₀ by omega]

variable {D : Cell → Prop} {placed : List (Nat × Nat × Cell)}

/-- **`k` slides.** Piles at `(a + m t, y₀)` for `t < k` followed by a slab at `(a + m k, y₀)`
can be exchanged for a slab at `(a, y₀)` followed by `k` piles. -/
theorem slab_from_piles_slab (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r)
    (h : IsRectTiling (barSizes m r s) D placed) {a y₀ : Int} {k : Nat}
    (hp : ∀ t : Nat, t < k → HasPile m s placed (a + (m : Int) * t) y₀)
    (hslab : (r, s, (a + (m : Int) * k, y₀)) ∈ placed) :
    ∃ placed', IsRectTiling (barSizes m r s) D placed' ∧ (r, s, (a, y₀)) ∈ placed' := by
  have hkm : ((k * m : Nat) : Int) = (m : Int) * k := by rw [cast_mul, Int.mul_comm]
  have hold : ∀ c, InRect (k * m + r) s (a, y₀) c →
      ∃ t, t ∈ placed ∧ Covers t c ∧ ∀ d, Covers t d → InRect (k * m + r) s (a, y₀) d := by
    intro c hc
    unfold InRect at hc
    dsimp only at hc
    by_cases hx : c.1 < a + (m : Int) * k
    · obtain ⟨q, hq, hqc, h1, h2, h3⟩ := piles_hold (by omega) hp (c := c) (by omega) hx
        (by omega) (by omega)
      refine ⟨_, hq, hqc, fun d hd => ?_⟩
      unfold Covers InRect at hd
      unfold InRect
      dsimp only at hd ⊢
      omega
    · refine ⟨_, hslab, ?_, fun d hd => ?_⟩
      · unfold Covers InRect; dsimp only; omega
      · unfold Covers InRect at hd; unfold InRect; dsimp only at hd ⊢; omega
  have hnew : IsRectTiling (barSizes m r s) (InRect (k * m + r) s (a, y₀))
      ((r, s, (a, y₀)) :: bricksOf m 1 (k * m, s, (a + r, y₀))) := by
    refine tiling_cons (piles_tiling hm k (a + r) y₀) (List.mem_cons_of_mem _ List.mem_cons_self)
      ?_ ?_
    · intro d h1 h2
      unfold Covers InRect at h1
      unfold InRect at h2
      dsimp only at h1 h2
      omega
    · intro d
      unfold Covers InRect
      dsimp only
      omega
  obtain ⟨placed', h1, h2⟩ := tiling_replace (tile_pos hm hs hr) h hold hnew
  exact ⟨placed', h1, h2 _ List.mem_cons_self⟩

/-- **`k` slides to the west.** A slab at `(a, y₀)` followed by piles at `(a + r + m t, y₀)`
for `t < k` can be exchanged for `k` piles followed by a slab at `(a + m k, y₀)`. -/
theorem slab_from_slab_piles (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r)
    (h : IsRectTiling (barSizes m r s) D placed) {a y₀ : Int} {k : Nat}
    (hslab : (r, s, (a, y₀)) ∈ placed)
    (hp : ∀ t : Nat, t < k → HasPile m s placed (a + r + (m : Int) * t) y₀) :
    ∃ placed', IsRectTiling (barSizes m r s) D placed' ∧
      (r, s, (a + (m : Int) * k, y₀)) ∈ placed' := by
  have hkm : ((k * m : Nat) : Int) = (m : Int) * k := by rw [cast_mul, Int.mul_comm]
  have hold : ∀ c, InRect (k * m + r) s (a, y₀) c →
      ∃ t, t ∈ placed ∧ Covers t c ∧ ∀ d, Covers t d → InRect (k * m + r) s (a, y₀) d := by
    intro c hc
    unfold InRect at hc
    dsimp only at hc
    by_cases hx : c.1 < a + r
    · refine ⟨_, hslab, ?_, fun d hd => ?_⟩
      · unfold Covers InRect; dsimp only; omega
      · unfold Covers InRect at hd; unfold InRect; dsimp only at hd ⊢; omega
    · obtain ⟨q, hq, hqc, h1, h2, h3⟩ := piles_hold (by omega) hp (c := c) (by omega) (by omega)
        (by omega) (by omega)
      refine ⟨_, hq, hqc, fun d hd => ?_⟩
      unfold Covers InRect at hd
      unfold InRect
      dsimp only at hd ⊢
      omega
  have hnew : IsRectTiling (barSizes m r s) (InRect (k * m + r) s (a, y₀))
      ((r, s, (a + (m : Int) * k, y₀)) :: bricksOf m 1 (k * m, s, (a, y₀))) := by
    refine tiling_cons (piles_tiling hm k a y₀) (List.mem_cons_of_mem _ List.mem_cons_self)
      ?_ ?_
    · intro d h1 h2
      unfold Covers InRect at h1
      unfold InRect at h2
      dsimp only at h1 h2
      omega
    · intro d
      unfold Covers InRect
      dsimp only
      omega
  obtain ⟨placed', h1, h2⟩ := tiling_replace (tile_pos hm hs hr) h hold hnew
  exact ⟨placed', h1, h2 _ List.mem_cons_self⟩

/-- **A turn.** Piles at `(a + m t, y₀)` for `t < r` can be exchanged for the slabs at
`(a + r t, y₀)`, `t < m`. -/
theorem slab_from_piles (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r)
    (h : IsRectTiling (barSizes m r s) D placed) {a y₀ : Int}
    (hp : ∀ t : Nat, t < r → HasPile m s placed (a + (m : Int) * t) y₀) :
    ∃ placed', IsRectTiling (barSizes m r s) D placed' ∧
      ∀ t : Nat, t < m → (r, s, (a + (r : Int) * t, y₀)) ∈ placed' := by
  have hmr : ((m * r : Nat) : Int) = (m : Int) * r := cast_mul m r
  have hold : ∀ c, InRect (m * r) s (a, y₀) c →
      ∃ t, t ∈ placed ∧ Covers t c ∧ ∀ d, Covers t d → InRect (m * r) s (a, y₀) d := by
    intro c hc
    unfold InRect at hc
    dsimp only at hc
    obtain ⟨q, hq, hqc, h1, h2, h3⟩ := piles_hold (by omega) hp (c := c) (by omega) (by omega)
      (by omega) (by omega)
    refine ⟨_, hq, hqc, fun d hd => ?_⟩
    unfold Covers InRect at hd
    unfold InRect
    dsimp only at hd ⊢
    omega
  obtain ⟨placed', h1, h2⟩ := tiling_replace (tile_pos hm hs hr) h hold (slabs_tiling hs hr a y₀)
  exact ⟨placed', h1, fun t ht => h2 _ (mem_slabs hs hr a y₀ ht)⟩

namespace SelectHyp

variable {T : LTiling m r s D} {β : Cell → FP m s} {pts : List Cell} {M : Nat}
  (H : SelectHyp T β pts M)
include H

/-- **The selected slab, cells to the east.** -/
theorem slab_east {x y : Int} (hv : IsBoundaryPoint D x y) (hvM : (β (x, y)).len = M) {e : Nat}
    (hlast : (β (x, y)).last = some (false, e)) (hE : D (x, y)) :
    ∃ placed', IsRectTiling (barSizes m r s) D placed' ∧ (r, s, (x, y - (e : Int))) ∈ placed' := by
  have hm := H.hm
  have hs := H.hs
  have hr := H.hr
  have hm0 : 0 < m := by omega
  have hs0 : 0 < s := by omega
  obtain ⟨c1, c2⟩ := H.cells_V hv hvM hlast
  have hSE : D (x, y - 1) := c1.mp hE
  have hW : ¬ D (x - 1, y) := fun h => hv.2 ⟨hE, h, c2.mp h, hSE⟩
  have hSW : ¬ D (x - 1, y - 1) := fun h => hW (c2.mpr h)
  have hg : T.lam (x, y) = β (x, y) := H.pref.1 x y hv
  rw [← hg] at hlast hvM
  obtain ⟨hw, he0, he1, hwe, hwl⟩ := FP.of_last_V _ hlast
  generalize (T.lam (x, y)).vz (-(e : Int)) = w at hw hwe hwl
  by_cases hh : HEdge D r s T.placed x y
  · -- the east edge at `v` is an edge of the tiling: a run of high piles
    have h1 := T.hrule x y hh
    rw [← hwe] at h1
    obtain ⟨hpile, hlab⟩ := T.pile_of_high hm hs H.hK
      (Or.inr (Or.inl (by rw [show x + 1 - 1 = x by omega]; exact hE))) (a := 1) (b := e)
      (by omega) (by omega) (by omega) (by omega) hw (by omega) h1
    rw [show x + 1 - 1 = x by omega] at hpile hlab
    generalize hy0 : y - (e : Int) = y₀ at hpile hlab ⊢
    have hp : HighPile T (M + 1) x y₀ := ⟨hpile, by rw [hlab]; exact hw, by rw [hlab]; omega⟩
    obtain ⟨k, hk1, hks, hkn⟩ := T.pile_run_east hm hs H.hpts hp
    have hlast' := hks (k - 1) (by omega)
    have ek : x + (m : Int) * ((k - 1 : Nat) : Int) + m = x + (m : Int) * k := by
      rw [show ((k - 1 : Nat) : Int) = (k : Int) - 1 by omega, Int.mul_sub, Int.mul_one]
      omega
    by_cases hin : IsInner D (x + (m : Int) * ((k - 1 : Nat) : Int) + m) (y₀ + 1)
    · rcases T.side_inner hm hs H.hK hlast' (j := 1) (by omega) (by omega) hin with h | h
      · rw [ek] at h
        exact absurd h.1 hkn
      · rw [ek] at h
        exact slab_from_piles_slab hm hs hr T.tiling (fun t ht => (hks t ht).1) h
    · have hR := (T.side_boundary hm hs hr H.hK hlast' (j := 1) (by omega) (by omega) hin).2
      rw [ek] at hR
      have hL := (T.side_boundary_left hm hs hr H.hK hp (j := e) (by omega) (by omega)
        (by rw [show y₀ + (e : Int) = y by omega]; exact hv.2)).2
      have hkm : ((k * m : Nat) : Int) = (m : Int) * k := by rw [cast_mul, Int.mul_comm]
      have hrow : IsRow D x y₀ (k * m) := by
        refine ⟨fun i hi => ?_, ?_, ?_⟩
        · obtain ⟨q, hq, hqc, _⟩ := piles_hold (by omega) (fun t ht => (hks t ht).1)
            (c := (x + i, y₀)) (by dsimp only; omega) (by dsimp only; omega)
            (by dsimp only; omega) (by dsimp only; omega)
          exact tiling_mem T.tiling hq hqc
        · have := hL 0 (Int.le_refl _) (by omega)
          rwa [show y₀ + 0 = y₀ by omega] at this
        · have := hR 0 (Int.le_refl _) (by omega)
          rwa [show y₀ + 0 = y₀ by omega, ← hkm] at this
      have hkr : r ≤ k := by
        apply Classical.byContradiction
        intro hlt
        exact H.noshort x y₀ k hk1 (by omega) hrow
      obtain ⟨placed', h1', h2'⟩ := slab_from_piles hm hs hr T.tiling (a := x) (y₀ := y₀)
        (fun t ht => (hks t (by omega)).1)
      have := h2' 0 (by omega)
      rw [show x + (r : Int) * ((0 : Nat) : Int) = x by omega] at this
      exact ⟨placed', h1', this⟩
  · -- the east edge at `v` lies inside a post: the first post of the selected slab
    obtain ⟨q, hq, hq1, hq2⟩ := T.slab_of_not_hedge hh (Or.inl hE)
    have hqy : q.2 ≤ y - 1 ∧ y < q.2 + s := by
      unfold InRect at hq1 hq2; dsimp only at hq1 hq2; omega
    have hqx : q.1 ≤ x ∧ x < q.1 + r := by unfold InRect at hq1; dsimp only at hq1; omega
    have hpost : HasPost r s T.placed x q.2 := ⟨q, hq, rfl, hqx.1, hqx.2⟩
    have hl1 := T.lam_post_left hs hpost y (by omega) (by omega)
    have hl2 : T.lam (x, q.2) = w.vz ((e : Int) - (y - q.2)) := by
      rw [FP.eq_vz_neg hl1.symm, ← hwe, FP.vz_add, ← Int.sub_eq_add_neg]
    have key : q.2 = y - e := by
      apply Classical.byContradiction
      intro hne
      have hd : ¬ (s : Int) ∣ (e : Int) - (y - q.2) :=
        not_dvd_of_abs_lt (by omega) (by omega) (by omega)
      have h3 := T.lam_post_bottom hs hpost
      rw [hl2] at h3
      obtain ⟨_, _, _, h4, _⟩ := T.bar_of_high hm hs H.hK
        (Or.inr (Or.inl (by rw [show x + 1 - 1 = x by omega]
                            exact T.post_mem hpost (Int.le_refl _) (by omega))))
        (a := 1) (by omega) (by omega) (FP.not_endsH_of_endsV (FP.endsV_vz w hw hs0 hd))
        (by rw [FP.len_vz w hw hs0 hd]; omega) h3
      exact h4 (T.vedge_west hs hq (by unfold InRect; dsimp only; omega))
    have keyx : q.1 = x := by
      apply Classical.byContradiction
      intro hne
      exact hSW (tiling_mem T.tiling hq (by unfold Covers InRect; dsimp only; omega))
    rw [show ((x, y - (e : Int)) : Cell) = q from Prod.ext keyx.symm key.symm]
    exact ⟨T.placed, T.tiling, hq⟩

end SelectHyp

end Tiling.Rect2
