module

public import Tiling.Rect2.BarHigh
import Lean.Elab.Tactic.Omega

/-!
# A bar and a second rectangle: the right side of a high pile

Let a labeled tiling have heights bounded by `K`, and by `M < K` on the boundary. A pile at
`(x₀, y₀)` is *high* if the label `c` of its lower left corner does not end with `V` and has
`K - 2` syllables (`HighPile`). The points `(x₀ + m, y₀ + j)` with `0 < j < s` on the right side
of its box have the labels `c V^j`.

* `side_inner`: if one of these points is an inner point, the tiling has a high pile or a slab
  at `(x₀ + m, y₀)`.
* `side_boundary`: if one of these points is a boundary point, then `K = M + 1` and none of the
  cells `(x₀ + m, y₀ + t)` with `0 ≤ t < s` belongs to the set.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-- A high pile: a pile whose corner label does not end with `V` and has `K - 2` syllables. -/
def HighPile {m r s : Nat} {D : Cell → Prop} (T : LTiling m r s D) (K : Nat) (x₀ y₀ : Int) :
    Prop :=
  HasPile m s T.placed x₀ y₀ ∧ ¬ (T.lam (x₀, y₀)).endsV ∧ (T.lam (x₀, y₀)).len + 2 = K

namespace LTiling

variable {m r s : Nat} {D : Cell → Prop} (T : LTiling m r s D)

/-- The labels on the right side of the box of a pile. -/
theorem lam_pile_right (hm : 2 ≤ m) (hs : 2 ≤ s) {x₀ y₀ : Int} (hp : HasPile m s T.placed x₀ y₀)
    (j : Int) (hj : 0 ≤ j) (hj' : j ≤ s) :
    T.lam (x₀ + m, y₀ + j) = (T.lam (x₀, y₀)).vz j := by
  rw [T.lam_pile hm hs hp (x₀ + m) (y₀ + j) (by omega) (by omega) (by omega) (by omega),
    show x₀ + (m : Int) - x₀ = m by omega, FP.hz_self, show y₀ + j - y₀ = j by omega]

/-- **The right side of a high pile, at an inner point.** If a point `(x₀ + m, y₀ + j)` with
`0 < j < s` on the right side of the box of a high pile at `(x₀, y₀)` is an inner point, the
tiling has a high pile at `(x₀ + m, y₀)` or a slab at `(x₀ + m, y₀)`. -/
theorem side_inner (hm : 2 ≤ m) (hs : 2 ≤ s) {M K : Nat} (hH : Heights T M K) {x₀ y₀ : Int}
    (hp : HighPile T K x₀ y₀) {j : Int} (hj : 0 < j) (hj' : j < s)
    (hin : IsInner D (x₀ + m) (y₀ + j)) :
    HighPile T K (x₀ + m) y₀ ∨ (r, s, (x₀ + m, y₀)) ∈ T.placed := by
  have hm0 : 0 < m := by omega
  have hs0 : 0 < s := by omega
  obtain ⟨hpile, hc, hlen⟩ := hp
  have hcv : ∀ t : Int, 0 < t → t < s →
      ¬ ((T.lam (x₀, y₀)).vz t).endsH ∧ ((T.lam (x₀, y₀)).vz t).len + 1 = K := by
    intro t h1 h2
    have hd : ¬ (s : Int) ∣ t := not_dvd_of_abs_lt (by omega) (by omega) h2
    exact ⟨FP.not_endsH_of_endsV (FP.endsV_vz _ hc hs0 hd), by rw [FP.len_vz _ hc hs0 hd]; omega⟩
  obtain ⟨c1, c2, c3, c4⟩ := hin
  by_cases hh : HEdge D r s T.placed (x₀ + m) (y₀ + j)
  · -- the east edge is an edge of the tiling: a pile
    left
    have h1 := T.hrule _ _ hh
    rw [T.lam_pile_right hm hs hpile j (by omega) (by omega)] at h1
    have hpt : IsPoint D (x₀ + m + 1) (y₀ + j) := Or.inr (Or.inl (by
      rw [show x₀ + (m : Int) + 1 - 1 = x₀ + m by omega]; exact c1))
    obtain ⟨h2, h3⟩ := T.pile_of_high hm hs hH hpt (a := 1) (b := j) (by omega) (by omega) hj hj'
      hc hlen h1
    rw [show x₀ + (m : Int) + 1 - 1 = x₀ + m by omega, show y₀ + j - j = y₀ by omega] at h2 h3
    exact ⟨h2, by rw [h3]; exact hc, by rw [h3]; exact hlen⟩
  · -- the east edge lies inside a post
    right
    obtain ⟨q, hq, hq1, hq2⟩ := T.slab_of_not_hedge hh (Or.inl c1)
    have hqy : q.2 ≤ y₀ + j - 1 ∧ y₀ + j < q.2 + s := by
      unfold InRect at hq1 hq2; dsimp only at hq1 hq2; omega
    have hqx : q.1 ≤ x₀ + m ∧ x₀ + m < q.1 + r := by
      unfold InRect at hq1; dsimp only at hq1; omega
    have hpost : HasPost r s T.placed (x₀ + m) q.2 := ⟨q, hq, rfl, hqx.1, hqx.2⟩
    have key : q.2 = y₀ := by
      apply Classical.byContradiction
      intro hne
      by_cases hgt : y₀ < q.2
      · -- the lower right corner of the post
        have h1 := T.lam_post_bottom hs hpost
        have h2 := T.lam_pile_right hm hs hpile (q.2 - y₀) (by omega) (by omega)
        rw [show y₀ + (q.2 - y₀) = q.2 by omega] at h2
        rw [h2] at h1
        have hpt : IsPoint D (x₀ + m + 1) q.2 := Or.inr (Or.inl (by
          rw [show x₀ + (m : Int) + 1 - 1 = x₀ + m by omega]
          exact T.post_mem hpost (Int.le_refl _) (by omega)))
        obtain ⟨_, _, _, h3, _⟩ := T.bar_of_high hm hs hH hpt (a := 1) (by omega) (by omega)
          (hcv (q.2 - y₀) (by omega) (by omega)).1 (hcv (q.2 - y₀) (by omega) (by omega)).2 h1
        exact h3 (T.vedge_west hs hq (by unfold InRect; dsimp only; omega))
      · -- the upper right corner of the post
        have h1 := T.lam_post_top hs hpost
        have h2 := T.lam_pile_right hm hs hpile (q.2 + s - y₀) (by omega) (by omega)
        rw [show y₀ + (q.2 + s - y₀) = q.2 + s by omega] at h2
        rw [h2] at h1
        have hpt : IsPoint D (x₀ + m + 1) (q.2 + s) := Or.inr (Or.inr (Or.inl (by
          rw [show x₀ + (m : Int) + 1 - 1 = x₀ + m by omega]
          exact T.post_mem hpost (by omega) (by omega))))
        obtain ⟨_, _, _, _, h4⟩ := T.bar_of_high hm hs hH hpt (a := 1) (by omega) (by omega)
          (hcv (q.2 + s - y₀) (by omega) (by omega)).1
          (hcv (q.2 + s - y₀) (by omega) (by omega)).2 h1
        exact h4 (T.vedge_west hs hq (by unfold InRect; dsimp only; omega))
    have keyx : q.1 = x₀ + m := by
      apply Classical.byContradiction
      intro hne
      have hb := hpile 0 (Int.le_refl _) (by omega)
      exact T.bar_ne_slab hs hb hq (c := (x₀ + m - 1, y₀))
        (by unfold InRect; dsimp only; omega) (by unfold InRect; dsimp only; omega)
    have : q = (x₀ + m, y₀) := Prod.ext keyx key
    rw [← this]
    exact hq

/-- **The right side of a high pile, at a boundary point.** If a point `(x₀ + m, y₀ + j)` with
`0 < j < s` on the right side of the box of a high pile at `(x₀, y₀)` is not an inner point,
then `K = M + 1`, and none of the cells `(x₀ + m, y₀ + t)` with `0 ≤ t < s` belongs to the
set. -/
theorem side_boundary (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r) {M K : Nat} (hH : Heights T M K)
    {x₀ y₀ : Int} (hp : HighPile T K x₀ y₀) {j : Int} (hj : 0 < j) (hj' : j < s)
    (hbd : ¬ IsInner D (x₀ + m) (y₀ + j)) :
    K = M + 1 ∧ ∀ t : Int, 0 ≤ t → t < s → ¬ D (x₀ + m, y₀ + t) := by
  have hm0 : 0 < m := by omega
  have hs0 : 0 < s := by omega
  have hpile := hp.1
  have hc := hp.2.1
  have hlen := hp.2.2
  have hm1 : ¬ (m : Int) ∣ 1 := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
  -- the cells of the pile to the west of the side
  have hW : ∀ t : Int, 0 ≤ t → t < s → D (x₀ + m - 1, y₀ + t) := fun t h1 h2 =>
    T.bar_mem (hpile t h1 h2) (by omega) (by omega)
  -- a point of the side that is not an inner point
  have step1 : ∀ j' : Int, 0 < j' → j' < s → ¬ IsInner D (x₀ + m) (y₀ + j') →
      K = M + 1 ∧ ¬ D (x₀ + m, y₀ + j') ∧ ¬ D (x₀ + m, y₀ + j' - 1) := by
    intro j' h1 h2 hni
    have hd : ¬ (s : Int) ∣ j' := not_dvd_of_abs_lt (by omega) (by omega) h2
    have hl := T.lam_pile_right hm hs hpile j' (by omega) (by omega)
    have hlen' : (T.lam (x₀ + m, y₀ + j')).len + 1 = K := by
      rw [hl, FP.len_vz _ hc hs0 hd]; omega
    have hNW : D (x₀ + m - 1, y₀ + j') := hW j' (by omega) h2
    have hSW : D (x₀ + m - 1, y₀ + j' - 1) := by
      have := hW (j' - 1) (by omega) (by omega)
      rw [show y₀ + (j' - 1) = y₀ + j' - 1 by omega] at this
      exact this
    have hK : K = M + 1 := by
      have := hH.bdry (x₀ + m) (y₀ + j') ⟨Or.inr (Or.inl hNW), hni⟩
      have := hH.lt
      omega
    -- the east edge at the point is not a boundary edge
    have hboth : ∀ (A B : Prop), (A = D (x₀ + m, y₀ + j')) → (B = D (x₀ + m, y₀ + j' - 1)) →
        (A ∨ B) → (¬ A ∨ ¬ B) → False := by
      intro A B eA eB hor hnot
      subst eA eB
      have hh : HEdge D r s T.placed (x₀ + m) (y₀ + j') := by
        refine ⟨hor, fun ⟨q, hq, h1', h2'⟩ => ?_⟩
        rcases hnot with hn | hn
        · exact hn (tiling_mem T.tiling hq h1')
        · exact hn (tiling_mem T.tiling hq h2')
      have h3 := T.hrule _ _ hh
      have hbp : IsBoundaryPoint D (x₀ + m + 1) (y₀ + j') := by
        constructor
        · rcases hor with h | h
          · exact Or.inr (Or.inl (by rw [show x₀ + (m : Int) + 1 - 1 = x₀ + m by omega]; exact h))
          · exact Or.inr (Or.inr (Or.inl (by
              rw [show x₀ + (m : Int) + 1 - 1 = x₀ + m by omega]; exact h)))
        · rintro ⟨_, i2, i3, _⟩
          rw [show x₀ + (m : Int) + 1 - 1 = x₀ + m by omega] at i2 i3
          rcases hnot with hn | hn
          · exact hn i2
          · exact hn i3
      have h4 := hH.bdry _ _ hbp
      rw [h3, hl, FP.len_hz _ (FP.not_endsH_of_endsV (FP.endsV_vz _ hc hs0 hd)) hm0 hm1,
        FP.len_vz _ hc hs0 hd] at h4
      omega
    have hA : ¬ D (x₀ + m, y₀ + j') := by
      intro hA
      by_cases hB : D (x₀ + m, y₀ + j' - 1)
      · exact hni ⟨hA, hNW, hSW, hB⟩
      · exact hboth _ _ rfl rfl (Or.inl hA) (Or.inr hB)
    have hB : ¬ D (x₀ + m, y₀ + j' - 1) := by
      intro hB
      exact hboth _ _ rfl rfl (Or.inr hB) (Or.inl hA)
    exact ⟨hK, hA, hB⟩
  obtain ⟨hK, hA, _⟩ := step1 j hj hj' hbd
  -- no point of the side is an inner point
  have step2 : ∀ j' : Int, 0 < j' → j' < s → ¬ IsInner D (x₀ + m) (y₀ + j') := by
    intro j' h1 h2 hin
    rcases T.side_inner hm hs hH hp h1 h2 hin with h | h
    · exact hA (T.bar_mem (x := x₀ + m) (h.1 j (by omega) hj') (Int.le_refl _) (by omega))
    · exact hA (tiling_mem T.tiling h (by unfold Covers InRect; dsimp only; omega))
  refine ⟨hK, fun t ht0 ht1 => ?_⟩
  by_cases ht : t = 0
  · have := (step1 1 (by omega) (by omega) (step2 1 (by omega) (by omega))).2.2
    rw [show y₀ + 1 - 1 = y₀ + t by omega] at this
    exact this
  · exact (step1 t (by omega) ht1 (step2 t (by omega) ht1)).2.1

end LTiling

end Tiling.Rect2
