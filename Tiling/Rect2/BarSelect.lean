module

public import Tiling.Rect2.BarRows
import Lean.Elab.Tactic.Omega

/-!
# A bar and a second rectangle: the cells at a highest boundary point, and the selected bar

`SelectHyp T β pts M` collects the hypotheses under which a boundary point `v` of the greatest
height `M` selects a tile: `T` is a preferred labeled tiling of `D` for the boundary labels
`β`, whose heights are at most `M`, `gcd(m, r) = 1`, and `D` has no short row.

* `cells_H`, `cells_V`: if the label of `v` ends with `H`, the two boundary edges at `v` are
  horizontal: the cells at `v` that belong to `D` lie both to the north or both to the south of
  `v`. If it ends with `V`, they lie both to the east or both to the west. A vertical boundary
  edge at `v` (a horizontal one, respectively) would lead to a boundary point of height `M + 1`.
* `bar_north`, `bar_south`: if the label of `v = (x, y)` is `w H^e`, every preferred tiling has
  the bar at `(x - e, y)` if the cells lie to the north, and the bar at `(x - e, y - 1)` if they
  lie to the south. An edge of the tiling from `v` to the north (to the south) would lead to a
  point of height `M + 1` whose label ends with `V`, and so would the left side of a bar that
  contains the north (south) edge at `v` and is not aligned as claimed.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-- The hypotheses under which a highest boundary point selects a tile. -/
structure SelectHyp {m r s : Nat} {D : Cell → Prop} (T : LTiling m r s D) (β : Cell → FP m s)
    (pts : List Cell) (M : Nat) : Prop where
  /-- The bar is `m × 1` with `m ≥ 2`. -/
  hm : 2 ≤ m
  /-- The slab has height `s ≥ 2`. -/
  hs : 2 ≤ s
  /-- The slab has width `r ≥ 1`. -/
  hr : 1 ≤ r
  /-- The widths are coprime. -/
  hmr : Nat.Coprime m r
  /-- `pts` lists the points of `D`. -/
  hpts : PointList D pts
  /-- `M ≥ 1`. -/
  hM1 : 1 ≤ M
  /-- The boundary labels have height at most `M`. -/
  hM : ∀ x y, IsBoundaryPoint D x y → (β (x, y)).len ≤ M
  /-- The labeled tiling is preferred. -/
  pref : T.Preferred β pts
  /-- `D` has no short row. -/
  noshort : ∀ x y w, 1 ≤ w → w < r → ¬ IsRow D x y (w * m)

/-- `g H^a V^b` with nontrivial syllables, where `g` does not end with `H`. -/
theorem len_hz_vz {m s : Nat} {g : FP m s} (hg : ¬ g.endsH) (hm0 : 0 < m) (hs0 : 0 < s)
    {a b : Int} (ha : ¬ (m : Int) ∣ a) (hb : ¬ (s : Int) ∣ b) :
    ((g.hz a).vz b).len = g.len + 2 ∧ ((g.hz a).vz b).endsV := by
  have h1 := FP.endsH_hz g hg hm0 ha
  refine ⟨?_, FP.endsV_vz _ (FP.not_endsV_of_endsH h1) hs0 hb⟩
  rw [FP.len_vz _ (FP.not_endsV_of_endsH h1) hs0 hb, FP.len_hz g hg hm0 ha]

/-- `g V^b H^a` with nontrivial syllables, where `g` does not end with `V`. -/
theorem len_vz_hz {m s : Nat} {g : FP m s} (hg : ¬ g.endsV) (hm0 : 0 < m) (hs0 : 0 < s)
    {a b : Int} (ha : ¬ (m : Int) ∣ a) (hb : ¬ (s : Int) ∣ b) :
    ((g.vz b).hz a).len = g.len + 2 ∧ ((g.vz b).hz a).endsH := by
  have h1 := FP.endsV_vz g hg hs0 hb
  refine ⟨?_, FP.endsH_hz _ (FP.not_endsH_of_endsV h1) hm0 ha⟩
  rw [FP.len_hz _ (FP.not_endsH_of_endsV h1) hm0 ha, FP.len_vz g hg hs0 hb]

namespace SelectHyp

variable {m r s : Nat} {D : Cell → Prop} {T : LTiling m r s D} {β : Cell → FP m s}
  {pts : List Cell} {M : Nat} (H : SelectHyp T β pts M)
include H

/-- The heights in the preferred tiling. -/
theorem heights : ∀ x y, IsPoint D x y →
    (T.lam (x, y)).len ≤ M + 1 ∧ ((T.lam (x, y)).len = M + 1 → (T.lam (x, y)).endsH) :=
  T.preferred_heights H.hm H.hs H.hr H.hmr H.hpts H.hM1 H.hM H.pref

theorem bdry {x y : Int} (h : IsBoundaryPoint D x y) : (T.lam (x, y)).len ≤ M := by
  rw [H.pref.1 x y h]; exact H.hM x y h

theorem hK : Heights T M (M + 1) :=
  ⟨fun _ _ h => H.bdry h, fun x y h => (H.heights x y h).1, by omega⟩

/-- A point of height `M + 1` has a label that does not end with `V`. -/
theorem not_V {x y : Int} (hp : IsPoint D x y) (hl : (T.lam (x, y)).len = M + 1) :
    ¬ (T.lam (x, y)).endsV :=
  FP.not_endsV_of_endsH ((H.heights x y hp).2 hl)

/-- **The cells at a highest boundary point whose label ends with `H`.** -/
theorem cells_H {x y : Int} (hv : IsBoundaryPoint D x y) (hvM : (β (x, y)).len = M) {e : Nat}
    (hlast : (β (x, y)).last = some (true, e)) :
    (D (x, y) ↔ D (x - 1, y)) ∧ (D (x, y - 1) ↔ D (x - 1, y - 1)) := by
  have hm := H.hm
  have hs := H.hs
  have hm0 : 0 < m := by omega
  have hs0 : 0 < s := by omega
  have hg : T.lam (x, y) = β (x, y) := H.pref.1 x y hv
  rw [← hg] at hlast hvM
  obtain ⟨hw, he0, he1, hwe, hwl⟩ := FP.of_last_H _ hlast
  generalize (T.lam (x, y)).hz (-(e : Int)) = w at hw hwe hwl
  have hde : ¬ (m : Int) ∣ (e : Int) := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
  have north : ∀ A B : Prop, A = D (x, y) → B = D (x - 1, y) → (A ∨ B) → (¬ A ∨ ¬ B) → False := by
    intro A B eA eB hor hnot
    subst eA eB
    have hve : VEdge D m T.placed x y := by
      refine ⟨hor, fun ⟨q, hq, h1, h2⟩ => ?_⟩
      rcases hnot with hn | hn
      · exact hn (tiling_mem T.tiling hq h1)
      · exact hn (tiling_mem T.tiling hq h2)
    have h1 := T.vrule x y hve
    rw [← hwe] at h1
    have hbp : IsBoundaryPoint D x (y + 1) := by
      refine ⟨?_, fun ⟨_, _, i3, i4⟩ => ?_⟩
      · rcases hor with h | h
        · exact Or.inr (Or.inr (Or.inr (by rw [show y + 1 - 1 = y by omega]; exact h)))
        · exact Or.inr (Or.inr (Or.inl (by rw [show y + 1 - 1 = y by omega]; exact h)))
      · rw [show y + 1 - 1 = y by omega] at i3 i4
        rcases hnot with hn | hn
        · exact hn i4
        · exact hn i3
    have h2 := H.bdry hbp
    rw [h1, (len_hz_vz hw hm0 hs0 hde (not_dvd_of_abs_lt (by omega) (by omega) (by omega))).1]
      at h2
    omega
  have south : ∀ A B : Prop, A = D (x, y - 1) → B = D (x - 1, y - 1) → (A ∨ B) → (¬ A ∨ ¬ B) →
      False := by
    intro A B eA eB hor hnot
    subst eA eB
    have hve : VEdge D m T.placed x (y - 1) := by
      refine ⟨hor, fun ⟨q, hq, h1, h2⟩ => ?_⟩
      rcases hnot with hn | hn
      · exact hn (tiling_mem T.tiling hq h1)
      · exact hn (tiling_mem T.tiling hq h2)
    have h1 := T.vrule x (y - 1) hve
    rw [show y - 1 + 1 = y by omega, ← hwe] at h1
    have h3 : T.lam (x, y - 1) = (w.hz e).vz (-1) := FP.eq_vz_neg h1.symm
    have hbp : IsBoundaryPoint D x (y - 1) := by
      refine ⟨?_, fun ⟨i1, i2, _, _⟩ => ?_⟩
      · rcases hor with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases hnot with hn | hn
        · exact hn i1
        · exact hn i2
    have h2 := H.bdry hbp
    rw [h3, (len_hz_vz hw hm0 hs0 hde (not_dvd_of_abs_lt (by omega) (by omega) (by omega))).1]
      at h2
    omega
  refine ⟨⟨fun hA => ?_, fun hB => ?_⟩, ⟨fun hA => ?_, fun hB => ?_⟩⟩
  · exact Classical.byContradiction fun hB => north _ _ rfl rfl (Or.inl hA) (Or.inr hB)
  · exact Classical.byContradiction fun hA => north _ _ rfl rfl (Or.inr hB) (Or.inl hA)
  · exact Classical.byContradiction fun hB => south _ _ rfl rfl (Or.inl hA) (Or.inr hB)
  · exact Classical.byContradiction fun hA => south _ _ rfl rfl (Or.inr hB) (Or.inl hA)

/-- **The cells at a highest boundary point whose label ends with `V`.** -/
theorem cells_V {x y : Int} (hv : IsBoundaryPoint D x y) (hvM : (β (x, y)).len = M) {e : Nat}
    (hlast : (β (x, y)).last = some (false, e)) :
    (D (x, y) ↔ D (x, y - 1)) ∧ (D (x - 1, y) ↔ D (x - 1, y - 1)) := by
  have hm := H.hm
  have hs := H.hs
  have hm0 : 0 < m := by omega
  have hs0 : 0 < s := by omega
  have hg : T.lam (x, y) = β (x, y) := H.pref.1 x y hv
  rw [← hg] at hlast hvM
  obtain ⟨hw, he0, he1, hwe, hwl⟩ := FP.of_last_V _ hlast
  generalize (T.lam (x, y)).vz (-(e : Int)) = w at hw hwe hwl
  have hde : ¬ (s : Int) ∣ (e : Int) := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
  have east : ∀ A B : Prop, A = D (x, y) → B = D (x, y - 1) → (A ∨ B) → (¬ A ∨ ¬ B) → False := by
    intro A B eA eB hor hnot
    subst eA eB
    have hh : HEdge D r s T.placed x y := by
      refine ⟨hor, fun ⟨q, hq, h1, h2⟩ => ?_⟩
      rcases hnot with hn | hn
      · exact hn (tiling_mem T.tiling hq h1)
      · exact hn (tiling_mem T.tiling hq h2)
    have h1 := T.hrule x y hh
    rw [← hwe] at h1
    have hbp : IsBoundaryPoint D (x + 1) y := by
      refine ⟨?_, fun ⟨_, i2, i3, _⟩ => ?_⟩
      · rcases hor with h | h
        · exact Or.inr (Or.inl (by rw [show x + 1 - 1 = x by omega]; exact h))
        · exact Or.inr (Or.inr (Or.inl (by rw [show x + 1 - 1 = x by omega]; exact h)))
      · rw [show x + 1 - 1 = x by omega] at i2 i3
        rcases hnot with hn | hn
        · exact hn i2
        · exact hn i3
    have h2 := H.bdry hbp
    rw [h1, (len_vz_hz hw hm0 hs0 (not_dvd_of_abs_lt (by omega) (by omega) (by omega)) hde).1]
      at h2
    omega
  have west : ∀ A B : Prop, A = D (x - 1, y) → B = D (x - 1, y - 1) → (A ∨ B) → (¬ A ∨ ¬ B) →
      False := by
    intro A B eA eB hor hnot
    subst eA eB
    have hh : HEdge D r s T.placed (x - 1) y := by
      refine ⟨hor, fun ⟨q, hq, h1, h2⟩ => ?_⟩
      rcases hnot with hn | hn
      · exact hn (tiling_mem T.tiling hq h1)
      · exact hn (tiling_mem T.tiling hq h2)
    have h1 := T.hrule (x - 1) y hh
    rw [show x - 1 + 1 = x by omega, ← hwe] at h1
    have h3 : T.lam (x - 1, y) = (w.vz e).hz (-1) := FP.eq_hz_neg h1.symm
    have hbp : IsBoundaryPoint D (x - 1) y := by
      refine ⟨?_, fun ⟨i1, _, _, i4⟩ => ?_⟩
      · rcases hor with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
      · rcases hnot with hn | hn
        · exact hn i1
        · exact hn i4
    have h2 := H.bdry hbp
    rw [h3, (len_vz_hz hw hm0 hs0 (not_dvd_of_abs_lt (by omega) (by omega) (by omega)) hde).1]
      at h2
    omega
  refine ⟨⟨fun hA => ?_, fun hB => ?_⟩, ⟨fun hA => ?_, fun hB => ?_⟩⟩
  · exact Classical.byContradiction fun hB => east _ _ rfl rfl (Or.inl hA) (Or.inr hB)
  · exact Classical.byContradiction fun hA => east _ _ rfl rfl (Or.inr hB) (Or.inl hA)
  · exact Classical.byContradiction fun hB => west _ _ rfl rfl (Or.inl hA) (Or.inr hB)
  · exact Classical.byContradiction fun hA => west _ _ rfl rfl (Or.inr hB) (Or.inl hA)

/-- **The selected bar, cells to the north.** -/
theorem bar_north {x y : Int} (hv : IsBoundaryPoint D x y) (hvM : (β (x, y)).len = M) {e : Nat}
    (hlast : (β (x, y)).last = some (true, e)) (hN : D (x, y)) :
    (m, 1, (x - (e : Int), y)) ∈ T.placed := by
  have hm := H.hm
  have hs := H.hs
  have hm0 : 0 < m := by omega
  have hs0 : 0 < s := by omega
  have hg : T.lam (x, y) = β (x, y) := H.pref.1 x y hv
  rw [← hg] at hlast hvM
  obtain ⟨hw, he0, he1, hwe, hwl⟩ := FP.of_last_H _ hlast
  generalize (T.lam (x, y)).hz (-(e : Int)) = w at hw hwe hwl
  have hs1 : ¬ (s : Int) ∣ 1 := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
  have hv1 : ¬ VEdge D m T.placed x y := by
    intro hve
    have h1 := T.vrule x y hve
    rw [← hwe] at h1
    have hpt : IsPoint D x (y + 1) :=
      Or.inr (Or.inr (Or.inr (by rw [show y + 1 - 1 = y by omega]; exact hN)))
    obtain ⟨hl, hV⟩ := len_hz_vz hw hm0 hs0 (a := e) (b := 1)
      (not_dvd_of_abs_lt (by omega) (by omega) (by omega)) hs1
    rw [← h1] at hl hV
    exact H.not_V hpt (by omega) hV
  obtain ⟨q, hq, hq1, hq2⟩ := T.bar_of_not_vedge hv1 (Or.inl hN)
  have hqy : q.2 = y := by unfold InRect at hq1; dsimp only at hq1; omega
  have hqx : q.1 ≤ x - 1 ∧ x < q.1 + m := by
    unfold InRect at hq1 hq2; dsimp only at hq1 hq2; omega
  have hq' : (m, 1, (q.1, y)) ∈ T.placed := by rw [← hqy]; exact hq
  have hl1 := T.lam_bar_bottom hs hq' x (by omega) (by omega)
  have hl2 : T.lam (q.1, y) = w.hz ((e : Int) - (x - q.1)) := by
    rw [FP.eq_hz_neg hl1.symm, ← hwe, FP.hz_add, ← Int.sub_eq_add_neg]
  have key : q.1 = x - e := by
    apply Classical.byContradiction
    intro hne
    have hd : ¬ (m : Int) ∣ (e : Int) - (x - q.1) :=
      not_dvd_of_abs_lt (by omega) (by omega) (by omega)
    have h3 := T.lam_bar_left hm0 hq'
    rw [hl2] at h3
    obtain ⟨hl, hV⟩ := len_hz_vz hw hm0 hs0 hd hs1
    rw [← h3] at hl hV
    have hpt : IsPoint D q.1 (y + 1) := Or.inr (Or.inr (Or.inr (by
      rw [show y + 1 - 1 = y by omega]; exact T.bar_mem hq' (Int.le_refl _) (by omega))))
    exact H.not_V hpt (by omega) hV
  rw [← key]
  exact hq'

/-- **The selected bar, cells to the south.** -/
theorem bar_south {x y : Int} (hv : IsBoundaryPoint D x y) (hvM : (β (x, y)).len = M) {e : Nat}
    (hlast : (β (x, y)).last = some (true, e)) (hS : D (x, y - 1)) :
    (m, 1, (x - (e : Int), y - 1)) ∈ T.placed := by
  have hm := H.hm
  have hs := H.hs
  have hm0 : 0 < m := by omega
  have hs0 : 0 < s := by omega
  have hg : T.lam (x, y) = β (x, y) := H.pref.1 x y hv
  rw [← hg] at hlast hvM
  obtain ⟨hw, he0, he1, hwe, hwl⟩ := FP.of_last_H _ hlast
  generalize (T.lam (x, y)).hz (-(e : Int)) = w at hw hwe hwl
  have hs1 : ¬ (s : Int) ∣ -1 := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
  have hv1 : ¬ VEdge D m T.placed x (y - 1) := by
    intro hve
    have h1 := T.vrule x (y - 1) hve
    rw [show y - 1 + 1 = y by omega, ← hwe] at h1
    have h2 : T.lam (x, y - 1) = (w.hz e).vz (-1) := FP.eq_vz_neg h1.symm
    obtain ⟨hl, hV⟩ := len_hz_vz hw hm0 hs0 (a := e) (b := -1)
      (not_dvd_of_abs_lt (by omega) (by omega) (by omega)) hs1
    rw [← h2] at hl hV
    exact H.not_V (Or.inl hS) (by omega) hV
  obtain ⟨q, hq, hq1, hq2⟩ := T.bar_of_not_vedge hv1 (Or.inl hS)
  have hqy : q.2 = y - 1 := by unfold InRect at hq1; dsimp only at hq1; omega
  have hqx : q.1 ≤ x - 1 ∧ x < q.1 + m := by
    unfold InRect at hq1 hq2; dsimp only at hq1 hq2; omega
  have hq' : (m, 1, (q.1, y - 1)) ∈ T.placed := by rw [← hqy]; exact hq
  have hl1 := T.lam_bar_top hs hq' x (by omega) (by omega)
  rw [show y - 1 + 1 = y by omega] at hl1
  have hl2 : T.lam (q.1, y) = w.hz ((e : Int) - (x - q.1)) := by
    rw [FP.eq_hz_neg hl1.symm, ← hwe, FP.hz_add, ← Int.sub_eq_add_neg]
  have key : q.1 = x - e := by
    apply Classical.byContradiction
    intro hne
    have hd : ¬ (m : Int) ∣ (e : Int) - (x - q.1) :=
      not_dvd_of_abs_lt (by omega) (by omega) (by omega)
    have h3 := T.lam_bar_left hm0 hq'
    rw [show y - 1 + 1 = y by omega, hl2] at h3
    have h4 : T.lam (q.1, y - 1) = (w.hz ((e : Int) - (x - q.1))).vz (-1) := FP.eq_vz_neg h3.symm
    obtain ⟨hl, hV⟩ := len_hz_vz hw hm0 hs0 hd hs1
    rw [← h4] at hl hV
    exact H.not_V (Or.inl (T.bar_mem hq' (Int.le_refl _) (by omega))) (by omega) hV
  rw [← key]
  exact hq'

end SelectHyp

end Tiling.Rect2
