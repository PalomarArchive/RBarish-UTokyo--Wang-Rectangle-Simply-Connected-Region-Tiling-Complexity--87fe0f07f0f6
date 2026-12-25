module

public import Tiling.Rect2.BarSlabE
import Lean.Elab.Tactic.Omega

/-!
# A bar and a second rectangle: the selected slab, cells to the west

**The selected slab** (`SelectHyp.slab_west`): let the label of a highest boundary point
`v = (x, y)` be `w V^e`, and let the cells of `D` at `v` lie to the west of `v`. Then some
tiling of `D` has the slab at `(x - r, y - e)`. The proof is the mirror image of the proof for
cells to the east: if the west edge at `v` lies inside a post, this post is the last post of
the slab at `(x - r, y - e)`; otherwise the tiling has a high pile at `(x - m, y - e)` and a run
of `k ≥ 1` high piles to the west of it, which ends at a slab (and `k` slides to the west move
the slab to `(x - r, y - e)`) or fills rows of length `k m` (and a turn of the last `r` piles
gives the slab).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

variable {m r s : Nat} {D : Cell → Prop}

namespace SelectHyp

variable {T : LTiling m r s D} {β : Cell → FP m s} {pts : List Cell} {M : Nat}
  (H : SelectHyp T β pts M)
include H

/-- **The selected slab, cells to the west.** -/
theorem slab_west {x y : Int} (hv : IsBoundaryPoint D x y) (hvM : (β (x, y)).len = M) {e : Nat}
    (hlast : (β (x, y)).last = some (false, e)) (hWc : D (x - 1, y)) :
    ∃ placed', IsRectTiling (barSizes m r s) D placed' ∧
      (r, s, (x - (r : Int), y - (e : Int))) ∈ placed' := by
  have hm := H.hm
  have hs := H.hs
  have hr := H.hr
  have hm0 : 0 < m := by omega
  have hs0 : 0 < s := by omega
  obtain ⟨c1, c2⟩ := H.cells_V hv hvM hlast
  have hSW : D (x - 1, y - 1) := c2.mp hWc
  have hE : ¬ D (x, y) := fun h => hv.2 ⟨h, hWc, hSW, c1.mp h⟩
  have hSE : ¬ D (x, y - 1) := fun h => hE (c1.mpr h)
  have hg : T.lam (x, y) = β (x, y) := H.pref.1 x y hv
  rw [← hg] at hlast hvM
  obtain ⟨hw, he0, he1, hwe, hwl⟩ := FP.of_last_V _ hlast
  generalize (T.lam (x, y)).vz (-(e : Int)) = w at hw hwe hwl
  by_cases hh : HEdge D r s T.placed (x - 1) y
  · -- the west edge at `v` is an edge of the tiling: a run of high piles to the west
    have h1 := T.hrule (x - 1) y hh
    rw [show x - 1 + 1 = x by omega, ← hwe] at h1
    have h2 : T.lam (x - 1, y) = (w.vz e).hz ((m : Int) - 1) := by
      rw [FP.eq_hz_neg h1.symm, LTiling.hz_neg_one]
    obtain ⟨hpile, hlab⟩ := T.pile_of_high hm hs H.hK (Or.inl hWc) (a := (m : Int) - 1)
      (b := e) (by omega) (by omega) (by omega) (by omega) hw (by omega) h2
    rw [show x - 1 - ((m : Int) - 1) = x - m by omega] at hpile hlab
    generalize hy0 : y - (e : Int) = y₀ at hpile hlab ⊢
    have hp : HighPile T (M + 1) (x - m) y₀ := ⟨hpile, by rw [hlab]; exact hw, by rw [hlab]; omega⟩
    obtain ⟨k, hk1, hks, hkn⟩ := T.pile_run_west hm hs H.hpts hp
    have hkm : ((k * m : Nat) : Int) = (m : Int) * k := by rw [cast_mul, Int.mul_comm]
    have hidx : ∀ t : Nat, t < k →
        x - m - (m : Int) * ((k - 1 - t : Nat) : Int) = x - (m : Int) * k + (m : Int) * t := by
      intro t ht
      rw [show ((k - 1 - t : Nat) : Int) = (k : Int) - 1 - t by omega, Int.mul_sub, Int.mul_sub,
        Int.mul_one]
      omega
    have hre : ∀ t : Nat, t < k → HasPile m s T.placed (x - (m : Int) * k + (m : Int) * t) y₀ := by
      intro t ht
      have := (hks (k - 1 - t) (by omega)).1
      rwa [hidx t ht] at this
    have hlast' : HighPile T (M + 1) (x - (m : Int) * k) y₀ := by
      have := hks (k - 1) (by omega)
      rwa [show x - m - (m : Int) * ((k - 1 : Nat) : Int) = x - (m : Int) * k by
        rw [show ((k - 1 : Nat) : Int) = (k : Int) - 1 by omega, Int.mul_sub, Int.mul_one]
        omega] at this
    by_cases hin : IsInner D (x - (m : Int) * k) (y₀ + 1)
    · rcases T.side_inner_left hm hs H.hK hlast' (j := 1) (by omega) (by omega) hin with h | h
      · rw [show x - (m : Int) * k - m = x - m - (m : Int) * k by omega] at h
        exact absurd h.1 hkn
      · obtain ⟨placed', h1', h2'⟩ := slab_from_slab_piles hm hs hr T.tiling h (k := k)
          (fun t ht => by
            rw [show x - (m : Int) * k - r + r + (m : Int) * t =
              x - (m : Int) * k + (m : Int) * t by omega]
            exact hre t ht)
        rw [show x - (m : Int) * k - r + (m : Int) * k = x - r by omega] at h2'
        exact ⟨placed', h1', h2'⟩
    · have hL := (T.side_boundary_left hm hs hr H.hK hlast' (j := 1) (by omega) (by omega) hin).2
      have hR := (T.side_boundary hm hs hr H.hK hp (j := e) (by omega) (by omega)
        (by rw [show x - (m : Int) + m = x by omega, show y₀ + (e : Int) = y by omega]
            exact hv.2)).2
      have hrow : IsRow D (x - (m : Int) * k) y₀ (k * m) := by
        refine ⟨fun i hi => ?_, ?_, ?_⟩
        · obtain ⟨q, hq, hqc, _⟩ := piles_hold (by omega) hre
            (c := (x - (m : Int) * k + i, y₀)) (by dsimp only; omega) (by dsimp only; omega)
            (by dsimp only; omega) (by dsimp only; omega)
          exact tiling_mem T.tiling hq hqc
        · have := hL 0 (Int.le_refl _) (by omega)
          rwa [show y₀ + 0 = y₀ by omega] at this
        · have := hR 0 (Int.le_refl _) (by omega)
          rw [show y₀ + 0 = y₀ by omega, show x - (m : Int) + m = x by omega] at this
          rwa [show x - (m : Int) * k + ((k * m : Nat) : Int) = x by omega]
      have hkr : r ≤ k := by
        apply Classical.byContradiction
        intro hlt
        exact H.noshort _ y₀ k hk1 (by omega) hrow
      have hmr : ((m * r : Nat) : Int) = (m : Int) * r := cast_mul m r
      obtain ⟨placed', h1', h2'⟩ := slab_from_piles hm hs hr T.tiling
        (a := x - (m : Int) * r) (y₀ := y₀) (fun t ht => by
          have := (hks (r - 1 - t) (by omega)).1
          rwa [show x - m - (m : Int) * ((r - 1 - t : Nat) : Int) =
              x - (m : Int) * r + (m : Int) * t
            by rw [show ((r - 1 - t : Nat) : Int) = (r : Int) - 1 - t by omega, Int.mul_sub,
                Int.mul_sub, Int.mul_one]
               omega] at this)
      have := h2' (m - 1) (by omega)
      rw [show x - (m : Int) * r + (r : Int) * ((m - 1 : Nat) : Int) = x - r by
        rw [show ((m - 1 : Nat) : Int) = (m : Int) - 1 by omega, Int.mul_sub, Int.mul_one,
          Int.mul_comm (r : Int) (m : Int)]
        omega] at this
      exact ⟨placed', h1', this⟩
  · -- the west edge at `v` lies inside a post: the last post of the selected slab
    obtain ⟨q, hq, hq1, hq2⟩ := T.slab_of_not_hedge hh (Or.inl hWc)
    have hqy : q.2 ≤ y - 1 ∧ y < q.2 + s := by
      unfold InRect at hq1 hq2; dsimp only at hq1 hq2; omega
    have hqx : q.1 ≤ x - 1 ∧ x - 1 < q.1 + r := by
      unfold InRect at hq1; dsimp only at hq1; omega
    have hpost : HasPost r s T.placed (x - 1) q.2 := ⟨q, hq, rfl, hqx.1, hqx.2⟩
    have hl1 := T.lam_post_right hs hpost y (by omega) (by omega)
    rw [show x - 1 + 1 = x by omega] at hl1
    have hl2 : T.lam (x, q.2) = w.vz ((e : Int) - (y - q.2)) := by
      rw [FP.eq_vz_neg hl1.symm, ← hwe, FP.vz_add, ← Int.sub_eq_add_neg]
    have key : q.2 = y - e := by
      apply Classical.byContradiction
      intro hne
      have hd : ¬ (s : Int) ∣ (e : Int) - (y - q.2) :=
        not_dvd_of_abs_lt (by omega) (by omega) (by omega)
      have h3 := T.lam_post_bottom hs hpost
      rw [show x - 1 + 1 = x by omega, hl2] at h3
      have h4 : T.lam (x - 1, q.2) = (w.vz ((e : Int) - (y - q.2))).hz ((m : Int) - 1) := by
        rw [FP.eq_hz_neg h3.symm, LTiling.hz_neg_one]
      obtain ⟨_, _, _, h5, _⟩ := T.bar_of_high hm hs H.hK
        (Or.inl (T.post_mem hpost (Int.le_refl _) (by omega)))
        (a := (m : Int) - 1) (by omega) (by omega) (FP.not_endsH_of_endsV (FP.endsV_vz w hw hs0 hd))
        (by rw [FP.len_vz w hw hs0 hd]; omega) h4
      exact h5 (T.vedge_east hs hq (by unfold InRect; dsimp only; omega))
    have keyx : q.1 = x - r := by
      apply Classical.byContradiction
      intro hne
      exact hSE (tiling_mem T.tiling hq (by unfold Covers InRect; dsimp only; omega))
    rw [show ((x - (r : Int), y - (e : Int)) : Cell) = q from Prod.ext keyx.symm key.symm]
    exact ⟨T.placed, T.tiling, hq⟩

end SelectHyp

end Tiling.Rect2
