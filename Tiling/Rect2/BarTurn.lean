module

public import Tiling.Rect2.BarExchange
import Lean.Elab.Tactic.Omega

/-!
# A bar and a second rectangle: the turn

A *turn* replaces the `m` slabs at `(x₀ + r k, y₀)`, `0 ≤ k < m`, by the `r` piles at
`(x₀ + m k, y₀)`, `0 ≤ k < r`; both fill the rectangle of width `m r` and height `s` at
`(x₀, y₀)`. If `c` is the label of the lower left corner, the labels of the points
`(x₀ + i, y₀ + j)` of the rectangle are `c H^i V^j` for the slabs and `c V^j H^i` for the
piles; they agree on the perimeter.

`LTiling.turn`: if `c` does not end with `H`, the turn from slabs to piles does not increase
the weight, it decreases the number of slabs, and it changes no label of a point that is not an
inner point.

The file also contains the tiles of a pile as a list (`pileTiles`) and a division lemma
(`exists_div`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-- Division with remainder for a nonnegative integer below `a n`. -/
theorem exists_div (a : Nat) (ha : 0 < a) (n : Nat) (i : Int) (h0 : 0 ≤ i)
    (h1 : i < (a : Int) * n) : ∃ k : Nat, k < n ∧ (a : Int) * k ≤ i ∧ i < (a : Int) * k + a := by
  obtain ⟨e, u, v⟩ := div_mod_pos a ha i
  have hk0 : 0 ≤ i / (a : Int) := Int.ediv_nonneg h0 (by omega)
  have hk : (((i / (a : Int)).toNat : Nat) : Int) = i / (a : Int) := Int.toNat_of_nonneg hk0
  refine ⟨(i / (a : Int)).toNat, ?_, ?_, ?_⟩
  · apply Classical.byContradiction
    intro hge
    have : (a : Int) * (n : Int) ≤ a * (i / (a : Int)) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · rw [hk]; omega
  · rw [hk]; omega

/-- `g H^a = g H^b` if `m` divides `a - b`. -/
theorem FP.hz_congr {m s : Nat} (g : FP m s) {a b : Int} (h : (m : Int) ∣ a - b) :
    g.hz a = g.hz b := by
  have := FP.hz_of_dvd (g.hz b) h
  rw [FP.hz_add, show b + (a - b) = a by omega] at this
  exact this

/-- `g V^a = g V^b` if `s` divides `a - b`. -/
theorem FP.vz_congr {m s : Nat} (g : FP m s) {a b : Int} (h : (s : Int) ∣ a - b) :
    g.vz a = g.vz b := by
  have := FP.vz_of_dvd (g.vz b) h
  rw [FP.vz_add, show b + (a - b) = a by omega] at this
  exact this

/-! ### The tiles of a pile -/

/-- The bars of the pile at `(x, y)`. -/
def pileTiles (m s : Nat) (x y : Int) : List (Nat × Nat × Cell) :=
  (List.range s).map (fun (l : Nat) => (m, 1, (x, y + (l : Int))))

theorem mem_pileTiles (m s : Nat) (x y : Int) (j : Int) (h0 : 0 ≤ j) (h1 : j < s) :
    (m, 1, (x, y + j)) ∈ pileTiles m s x y := by
  unfold pileTiles
  refine List.mem_map.mpr ⟨j.toNat, List.mem_range.mpr (by omega), ?_⟩
  rw [Int.toNat_of_nonneg h0]

theorem pileTiles_height {m s : Nat} {x y : Int} {t : Nat × Nat × Cell}
    (ht : t ∈ pileTiles m s x y) : t.2.1 = 1 := by
  unfold pileTiles at ht
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp ht
  rfl

/-- The bars of a pile tile its box. -/
theorem pileTiles_tiling {sizes : List (Nat × Nat)} (m s : Nat) (hm : (m, 1) ∈ sizes)
    (x y : Int) : IsRectTiling sizes (InRect m s (x, y)) (pileTiles m s x y) := by
  unfold pileTiles
  refine ⟨fun t ht => ?_, ?_, fun c => ⟨fun hc => ?_, ?_⟩⟩
  · obtain ⟨l, _, rfl⟩ := List.mem_map.mp ht
    exact hm
  · refine List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun {l l'} hlt c hc => ?_))
    obtain ⟨⟨_, _, h3, h4⟩, ⟨_, _, h3', h4'⟩⟩ := hc
    dsimp only at h3 h4 h3' h4'
    omega
  · unfold InRect at hc
    dsimp only at hc
    refine ⟨(m, 1, (x, y + ((c.2 - y).toNat : Int))),
      List.mem_map.mpr ⟨(c.2 - y).toNat, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
    unfold InRect
    dsimp only
    omega
  · rintro ⟨t, ht, hct⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
    have := List.mem_range.mp hl
    unfold InRect at hct ⊢
    dsimp only at hct ⊢
    omega

/-- A list of tiles of height different from `s` contains no slab. -/
theorem nslabs_eq_zero {s : Nat} {l : List (Nat × Nat × Cell)} (h : ∀ t, t ∈ l → t.2.1 ≠ s) :
    nslabs s l = 0 := by
  unfold nslabs
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [lsum_cons, ite_eq_right (h a List.mem_cons_self),
      ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

/-- A strict inequality between sums over a range. -/
theorem rsum_lt {n : Nat} {g g' : Nat → Nat} (h : ∀ i, i < n → g i ≤ g' i) {i₀ : Nat}
    (hi₀ : i₀ < n) (hlt : g i₀ < g' i₀) : rsum n g < rsum n g' :=
  lsum_lt _ (fun i hi => h i (List.mem_range.mp hi)) i₀ (List.mem_range.mpr hi₀) hlt

/-- A point strictly inside a rectangle that lies in `D` is an inner point of `D`. -/
theorem inner_of_inside {D : Cell → Prop} {x₀ y₀ : Int} {w h : Nat}
    (hQ : ∀ c, InRect w h (x₀, y₀) c → D c) {x y : Int}
    (hin : x₀ < x ∧ x < x₀ + w ∧ y₀ < y ∧ y < y₀ + h) : IsInner D x y :=
  ⟨hQ _ (by unfold InRect; dsimp only; omega), hQ _ (by unfold InRect; dsimp only; omega),
    hQ _ (by unfold InRect; dsimp only; omega), hQ _ (by unfold InRect; dsimp only; omega)⟩

/-! ### The turn -/

/-- **The turn from slabs to piles.** Let a labeled tiling have the slabs at `(x₀ + r k, y₀)`
for `0 ≤ k < m`, and let the label of `(x₀, y₀)` not end with `H`. Then there is a labeled
tiling of the same set with at most the same weight and fewer slabs whose labels agree with the
given ones at all points that are not inner points. -/
theorem LTiling.turn {m r s : Nat} {D : Cell → Prop} (T : LTiling m r s D) (hm : 2 ≤ m)
    (hs : 2 ≤ s) (hr : 1 ≤ r) {pts : List Cell} (hpts : pts.Nodup)
    (hall : ∀ x y, IsPoint D x y → (x, y) ∈ pts) {x₀ y₀ : Int}
    (hsl : ∀ k : Int, 0 ≤ k → k < m → (r, s, (x₀ + (r : Int) * k, y₀)) ∈ T.placed)
    (hc : ¬ (T.lam (x₀, y₀)).endsH) :
    ∃ T' : LTiling m r s D, weight T'.lam pts ≤ weight T.lam pts ∧
      nslabs s T'.placed < nslabs s T.placed ∧
      ∀ x y, ¬ IsInner D x y → T'.lam (x, y) = T.lam (x, y) := by
  have hm0 : 0 < m := by omega
  have hs0 : 0 < s := by omega
  have hw : ((m * r : Nat) : Int) = (r : Int) * (m : Int) := by
    rw [Int.natCast_mul, Int.mul_comm]
  have hw' : ((m * r : Nat) : Int) = (m : Int) * (r : Int) := Int.natCast_mul m r
  have hwpos : 0 < m * r := Nat.mul_pos hm0 (by omega)
  -- the slab of a column
  have hcol : ∀ x, x₀ ≤ x → x < x₀ + ((m * r : Nat) : Int) →
      ∃ k : Nat, k < m ∧ x₀ + (r : Int) * k ≤ x ∧ x < x₀ + (r : Int) * k + r ∧
        (r, s, (x₀ + (r : Int) * k, y₀)) ∈ T.placed := by
    intro x h1 h2
    obtain ⟨k, hk, hk1, hk2⟩ := exists_div r (by omega) m (x - x₀) (by omega) (by omega)
    exact ⟨k, hk, by omega, by omega, hsl k (by omega) (by omega)⟩
  have hposts : ∀ x, x₀ ≤ x → x < x₀ + ((m * r : Nat) : Int) → HasPost r s T.placed x y₀ := by
    intro x h1 h2
    obtain ⟨k, _, hk1, hk2, hk3⟩ := hcol x h1 h2
    exact ⟨_, hk3, rfl, hk1, hk2⟩
  -- the rectangle is a union of tiles
  have hold : ∀ c, InRect (m * r) s (x₀, y₀) c →
      ∃ t, t ∈ T.placed ∧ Covers t c ∧ ∀ d, Covers t d → InRect (m * r) s (x₀, y₀) d := by
    intro c hc'
    unfold InRect at hc'
    dsimp only at hc'
    obtain ⟨k, hk, hk1, hk2, hk3⟩ := hcol c.1 hc'.1 hc'.2.1
    refine ⟨_, hk3, by unfold Covers InRect; dsimp only; omega, fun d hd => ?_⟩
    have : (r : Int) * ((k : Int) + 1) ≤ (r : Int) * (m : Int) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_add, Int.mul_one] at this
    have hk0 : (0 : Int) ≤ (r : Int) * (k : Int) := Int.mul_nonneg (by omega) (by omega)
    unfold Covers InRect at hd
    unfold InRect
    dsimp only at hd ⊢
    omega
  have hQD : ∀ c, InRect (m * r) s (x₀, y₀) c → D c := by
    intro c hc'
    obtain ⟨t, ht, hct, _⟩ := hold c hc'
    exact tiling_mem T.tiling ht hct
  -- the new tiles
  have hnew : IsRectTiling (barSizes m r s) (InRect (m * r) s (x₀, y₀))
      (bricksOf m 1 (m * r, s, (x₀, y₀))) :=
    tiling_mono_sizes (bricksOf_tiling m 1 hm0 (by omega) (m * r, s, (x₀, y₀))
      (Nat.dvd_mul_right m r) (Nat.one_dvd s))
      (fun z hz => by rw [List.mem_singleton.mp hz]; exact List.mem_cons_self)
  -- the old labels
  have hlam : ∀ i j : Int, 0 ≤ i → i ≤ ((m * r : Nat) : Int) → 0 ≤ j → j ≤ s →
      T.lam (x₀ + i, y₀ + j) = ((T.lam (x₀, y₀)).hz i).vz j := by
    intro i j h1 h2 h3 h4
    have := T.lam_posts hs (x₀ := x₀) (x₁ := x₀ + ((m * r : Nat) : Int)) (y₀ := y₀) (by omega)
      hposts (x₀ + i) (y₀ + j) (by omega) (by omega) (by omega) (by omega)
    rw [show x₀ + i - x₀ = i by omega, show y₀ + j - y₀ = j by omega] at this
    exact this
  have hdw : (m : Int) ∣ ((m * r : Nat) : Int) := by rw [hw']; exact Int.dvd_mul_right _ _
  obtain ⟨T', hT'1, hT'2⟩ := T.exchange hm hs hr hold hnew
    (fun i j => ((T.lam (x₀, y₀)).vz j).hz i)
    (by
      intro i j h1 h2 h3 h4 hper
      rw [hlam i j h1 h2 h3 h4]
      rcases hper with e | e | e | e
      · rw [e, FP.hz_zero, FP.hz_zero]
      · rw [e, FP.hz_of_dvd _ hdw, FP.hz_of_dvd _ hdw]
      · rw [e, FP.vz_zero, FP.vz_zero]
      · rw [e, FP.vz_self, FP.vz_self])
    (by
      intro i j _ _ _ _ _
      show ((T.lam (x₀, y₀)).vz j).hz (i + 1) = (((T.lam (x₀, y₀)).vz j).hz i).hz 1
      rw [FP.hz_add])
    (by
      intro i j h1 h2 h3 h4 hno
      have hd : (m : Int) ∣ i := by
        apply Classical.byContradiction
        intro hnd
        have hi0 : i ≠ 0 := fun e => hnd (by rw [e]; exact Int.dvd_zero _)
        have hiw : i ≠ ((m * r : Nat) : Int) := fun e => hnd (by rw [e]; exact hdw)
        obtain ⟨k, hk, hk1, hk2⟩ := exists_div m hm0 r i h1 (by omega)
        have hk3 : (m : Int) * k ≠ i := fun e => hnd (by rw [← e]; exact Int.dvd_mul_right _ _)
        apply hno
        refine ⟨(x₀ + (m : Int) * (k : Int), y₀ + ((1 : Nat) : Int) * ((j.toNat : Nat) : Int)),
          (mem_bricksOf m 1 (m * r, s, (x₀, y₀)) _).mpr ⟨k, j.toNat, ?_, ?_, rfl⟩, ?_, ?_⟩
        · show k < m * r / m
          rw [Nat.mul_div_cancel_left r hm0]
          exact hk
        · show j.toNat < s / 1
          rw [Nat.div_one]
          omega
        · unfold InRect; dsimp only; omega
        · unfold InRect; dsimp only; omega
      show ((T.lam (x₀, y₀)).vz (j + 1)).hz i = (((T.lam (x₀, y₀)).vz j).hz i).vz 1
      rw [FP.hz_of_dvd _ hd, FP.hz_of_dvd _ hd, FP.vz_add])
  refine ⟨T', ?_, ?_, ?_⟩
  · -- the weight
    have key := weight_exchange T.lam T'.lam hpts hall hQD
      (fun i j => ((T.lam (x₀, y₀)).hz i).vz j) (fun i j => ((T.lam (x₀, y₀)).vz j).hz i)
      (fun x y h1 h2 h3 h4 => by
        refine ⟨?_, ?_⟩
        · have := hlam (x - x₀) (y - y₀) (by omega) (by omega) (by omega) (by omega)
          rw [show x₀ + (x - x₀) = x by omega, show y₀ + (y - y₀) = y by omega] at this
          exact this
        · rw [hT'2 x y, ite_eq_left ⟨h1, h2, h3, h4⟩])
      (fun x y hn => by rw [hT'2 x y, ite_eq_right hn])
    have hle : rsum (s - 1) (fun j => rsum (m * r - 1)
          (fun i => (((T.lam (x₀, y₀)).vz (1 + (j : Int))).hz (1 + (i : Int))).len)) ≤
        rsum (s - 1) (fun j => rsum (m * r - 1)
          (fun i => (((T.lam (x₀, y₀)).hz (1 + (i : Int))).vz (1 + (j : Int))).len)) := by
      apply rsum_le
      intro j hj
      apply rsum_le
      intro i hi
      have hdj : ¬ (s : Int) ∣ 1 + (j : Int) := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
      by_cases hd : (m : Int) ∣ 1 + (i : Int)
      · rw [FP.hz_of_dvd _ hd, FP.hz_of_dvd _ hd]
        exact Nat.le_refl _
      · rw [FP.len_vz _ (FP.not_endsV_of_endsH (FP.endsH_hz _ hc hm0 hd)) hs0 hdj,
          FP.len_hz _ hc hm0 hd]
        have h1 := FP.len_hz_le ((T.lam (x₀, y₀)).vz (1 + (j : Int))) (1 + (i : Int))
        have h2 := FP.len_vz_le (T.lam (x₀, y₀)) (1 + (j : Int))
        omega
    omega
  · -- the number of slabs
    have key := nslabs_exchange s T.placed (bricksOf m 1 (m * r, s, (x₀, y₀)))
      (fun t => decide (InRect (m * r) s (x₀, y₀) t.2.2))
    rw [← hT'1] at key
    have h0 : nslabs s (bricksOf m 1 (m * r, s, (x₀, y₀))) = 0 := by
      apply nslabs_eq_zero
      intro t ht
      obtain ⟨k, l, _, _, rfl⟩ := (mem_bricksOf m 1 (m * r, s, (x₀, y₀)) t).mp ht
      dsimp only
      omega
    have h1 : 1 ≤ nslabs s (T.placed.filter
        (fun t => decide (InRect (m * r) s (x₀, y₀) t.2.2))) := by
      have hsl0 := hsl 0 (Int.le_refl _) (by omega)
      rw [Int.mul_zero, Int.add_zero] at hsl0
      refine nslabs_pos (t := (r, s, (x₀, y₀))) (List.mem_filter.mpr ⟨hsl0, ?_⟩) rfl
      apply decide_eq_true
      unfold InRect
      dsimp only
      omega
    omega
  · -- the labels of the points that are not inner points
    intro x y hni
    rw [hT'2 x y, ite_eq_right (fun hin => hni (inner_of_inside hQD hin))]

end Tiling.Rect2
