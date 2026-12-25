module

public import Tiling.Rect2.BarSlide
public import Tiling.Rect2.BrickRegions
import Lean.Elab.Tactic.Omega

/-!
# A bar and a second rectangle: preferred tilings

Fix labels `β` for the boundary points of a set `D` and a list `pts` of the points of `D`. A
labeled tiling *fits* `β` if it has the labels `β` at the boundary points. It is *preferred* if
it fits `β`, has the least weight among the labeled tilings that fit `β`, and among those of
least weight the least number of slabs (`LTiling.Preferred`).

**Preferred tilings** (`LTiling.preferred_heights`): let `gcd(m, r) = 1` and let `M ≥ 1` bound
the heights of the labels `β`. In a preferred tiling every point has height at most `M + 1`,
and the label of every point of height `M + 1` ends with `H`.

* `LTiling.no_high_V`: in a preferred tiling, no point of the greatest height `K > M` has a
  label that ends with `V`. Otherwise the tiling has `m` consecutive posts below this point;
  the longest run of posts that contains them starts and ends at abscissas that are congruent
  modulo `m`, and it consists of whole slabs, so its length is a multiple of `m r`. A turn of
  the first `m` slabs of the run into piles decreases the weight, or keeps the weight and
  decreases the number of slabs.
* The rest of the proof takes, among the preferred tilings whose greatest height `K*` is
  largest, a high pile with the greatest abscissa. The right side of its box consists of inner
  points, so the tiling has a high pile or a slab to the right of it; in the second case a
  slide gives a preferred tiling with a high pile further to the right.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

variable {m r s : Nat} {D : Cell → Prop}

/-- The labeled tiling has the labels `β` at the boundary points. -/
def LTiling.Fits (T : LTiling m r s D) (β : Cell → FP m s) : Prop :=
  ∀ x y, IsBoundaryPoint D x y → T.lam (x, y) = β (x, y)

/-- The list `pts` contains every point of `D` exactly once, and nothing else. -/
def PointList (D : Cell → Prop) (pts : List Cell) : Prop :=
  pts.Nodup ∧ ∀ p : Cell, p ∈ pts ↔ IsPoint D p.1 p.2

/-- A preferred labeled tiling: it fits `β`, and among the labeled tilings that fit `β` it has
the least weight and, among those, the least number of slabs. -/
def LTiling.Preferred (T : LTiling m r s D) (β : Cell → FP m s) (pts : List Cell) : Prop :=
  T.Fits β ∧ ∀ T' : LTiling m r s D, T'.Fits β →
    weight T.lam pts < weight T'.lam pts ∨
      (weight T.lam pts = weight T'.lam pts ∧ nslabs s T.placed ≤ nslabs s T'.placed)

/-- The greatest height of the points of a list. -/
def kmax {m s : Nat} (lam : Cell → FP m s) : List Cell → Nat
  | [] => 0
  | p :: l => max (lam p).len (kmax lam l)

theorem le_kmax {m s : Nat} (lam : Cell → FP m s) {pts : List Cell} {p : Cell} (h : p ∈ pts) :
    (lam p).len ≤ kmax lam pts := by
  induction pts with
  | nil => simp at h
  | cons q l ih =>
    unfold kmax
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem exists_kmax {m s : Nat} (lam : Cell → FP m s) {pts : List Cell}
    (h : 0 < kmax lam pts) : ∃ p, p ∈ pts ∧ (lam p).len = kmax lam pts := by
  induction pts with
  | nil => simp [kmax] at h
  | cons q l ih =>
    unfold kmax at h ⊢
    by_cases hq : kmax lam l ≤ (lam q).len
    · exact ⟨q, List.mem_cons_self, (Nat.max_eq_left hq).symm⟩
    · rw [Nat.max_eq_right (by omega)] at h ⊢
      obtain ⟨p, hp, e⟩ := ih h
      exact ⟨p, List.mem_cons_of_mem _ hp, e⟩

theorem kmax_le_weight {m s : Nat} (lam : Cell → FP m s) (pts : List Cell) :
    kmax lam pts ≤ weight lam pts := by
  induction pts with
  | nil => exact Nat.le_refl _
  | cons q l ih =>
    unfold kmax weight
    rw [lsum_cons]
    unfold weight at ih
    exact Nat.max_le.mpr ⟨by omega, by omega⟩

theorem PointList.mem {pts : List Cell} (h : PointList D pts) {x y : Int} (hp : IsPoint D x y) :
    (x, y) ∈ pts := (h.2 (x, y)).mpr hp

/-- The cells of `D` lie in a square determined by the list of points. -/
theorem PointList.bound {pts : List Cell} (h : PointList D pts) {c : Cell} (hc : D c) :
    InSq (absBound pts) c :=
  inSq_absBound ((h.2 c).mpr (Or.inl hc))

/-- Bounds for the heights of a labeled tiling that fits `β`. -/
theorem LTiling.heights_of_fits (T : LTiling m r s D) {β : Cell → FP m s} (hT : T.Fits β)
    {M : Nat} (hM : ∀ x y, IsBoundaryPoint D x y → (β (x, y)).len ≤ M) {pts : List Cell}
    (hpts : PointList D pts) {K : Nat} (hK : kmax T.lam pts ≤ K) (hMK : M < K) :
    Heights T M K :=
  ⟨fun x y h => by rw [hT x y h]; exact hM x y h,
    fun x y h => Nat.le_trans (le_kmax T.lam (hpts.mem h)) hK, hMK⟩

/-- A labeled tiling that agrees with a fitting one at all points that are not inner points
fits. -/
theorem LTiling.fits_of_eq {T T' : LTiling m r s D} {β : Cell → FP m s} (hT : T.Fits β)
    (h : ∀ x y, ¬ IsInner D x y → T'.lam (x, y) = T.lam (x, y)) : T'.Fits β :=
  fun x y hb => by rw [h x y hb.2]; exact hT x y hb

/-- **Consecutive posts form whole slabs.** If a row of the tiling has posts at the abscissas
`a ≤ x < b`, no post at `b`, and a slab at `(a, y₀)`, then `b - a = r k` and the tiling has
the slabs at `(a + r i, y₀)` for `i < k`. -/
theorem LTiling.posts_run (T : LTiling m r s D) (hr : 1 ≤ r) (hs : 2 ≤ s) {y₀ : Int} :
    ∀ (n : Nat) (a b : Int), (b - a).toNat ≤ n → a < b →
      (∀ x, a ≤ x → x < b → HasPost r s T.placed x y₀) → ¬ HasPost r s T.placed b y₀ →
      (r, s, (a, y₀)) ∈ T.placed →
      ∃ k : Nat, b - a = (r : Int) * k ∧
        ∀ i : Nat, i < k → (r, s, (a + (r : Int) * i, y₀)) ∈ T.placed := by
  intro n
  induction n with
  | zero => intro a b hn hab; omega
  | succ n ih =>
    intro a b hn hab hposts hb ha
    have hle : a + r ≤ b := by
      apply Classical.byContradiction
      intro hlt
      exact hb ⟨(a, y₀), ha, rfl, by dsimp only; omega, by dsimp only; omega⟩
    by_cases heq : a + r = b
    · refine ⟨1, by omega, fun i hi => ?_⟩
      have : i = 0 := by omega
      subst this
      rw [show a + (r : Int) * ((0 : Nat) : Int) = a by omega]
      exact ha
    · obtain ⟨q, hq, e, h1, h2⟩ := hposts (a + r) (by omega) (by omega)
      have hq1 : q.1 = a + r := by
        apply Classical.byContradiction
        intro hne
        have := tiling_eq_of_covers T.tiling hq ha (c := (a + r - 1, y₀))
          (by unfold Covers InRect; dsimp only; omega) (by unfold Covers InRect; dsimp only; omega)
        have := congrArg (fun t => t.2.2.1) this
        dsimp only at this
        omega
      have hq' : (r, s, (a + r, y₀)) ∈ T.placed := by
        rw [show ((a + r, y₀) : Cell) = q from Prod.ext hq1.symm e.symm]
        exact hq
      obtain ⟨k, hk, hslabs⟩ := ih (a + r) b (by omega) (by omega)
        (fun x h1 h2 => hposts x (by omega) h2) hb hq'
      refine ⟨k + 1, ?_, fun i hi => ?_⟩
      · rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, Int.mul_add, Int.mul_one]
        omega
      · cases i with
        | zero =>
          rw [show a + (r : Int) * ((0 : Nat) : Int) = a by omega]
          exact ha
        | succ i =>
          have := hslabs i (by omega)
          rw [show ((i + 1 : Nat) : Int) = (i : Int) + 1 by omega, Int.mul_add, Int.mul_one,
            show a + ((r : Int) * i + r) = a + r + (r : Int) * i by omega]
          exact this

/-- **Step one for preferred tilings.** In a preferred tiling no point of the greatest height
`K > M` has a label that ends with `V`. -/
theorem LTiling.no_high_V (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r) (hmr : Nat.Coprime m r)
    {β : Cell → FP m s} {pts : List Cell} (hpts : PointList D pts) {M K : Nat} (hM1 : 1 ≤ M)
    (T : LTiling m r s D) (hT : T.Preferred β pts) (hH : Heights T M K) {x y : Int}
    (hu : IsPoint D x y) (hK : (T.lam (x, y)).len = K) : ¬ (T.lam (x, y)).endsV := by
  intro hV
  have hm0 : 0 < m := by omega
  have hs0 : 0 < s := by omega
  have hK2 : 2 ≤ K := by have := hH.lt; omega
  obtain ⟨g, b, hg, hb0, hb1, hgb, hlen1⟩ := FP.exists_of_endsV _ hV
  have hgH : g.endsH := FP.endsH_of_not_endsV hg (by omega)
  obtain ⟨c, a, hc, ha0, ha1, hca, hlen2⟩ := FP.exists_of_endsH g hgH
  have hlam : T.lam (x, y) = (c.hz a).vz b := by rw [hca, hgb]
  have hclen : c.len + 2 = K := by omega
  obtain ⟨hposts0, hc0⟩ := T.posts_of_high hm hs hH hu (a := a) (b := b) (by omega) (by omega)
    (by omega) (by omega) hc hclen hlam
  generalize hx0 : x - (a : Int) = x₀ at hposts0 hc0
  generalize hy0 : y - (b : Int) = y₀ at hposts0 hc0
  have hrow : ∀ x', HasPost r s T.placed x' y₀ → InSq (absBound pts) (x', y₀) :=
    fun x' h => hpts.bound (T.post_mem h (Int.le_refl _) (by omega))
  -- the run of posts
  obtain ⟨kL, hkL, hkL'⟩ := exists_first (fun k : Nat => HasPost r s T.placed (x₀ - 1 - k) y₀)
    ⟨(x₀ + absBound pts).toNat, fun h => by
      have := hrow _ h; unfold InSq at this; dsimp only at this; omega⟩
  obtain ⟨kR, hkR, hkR'⟩ := exists_first (fun k : Nat => HasPost r s T.placed (x₀ + m + k) y₀)
    ⟨(absBound pts - x₀).toNat, fun h => by
      have := hrow _ h; unfold InSq at this; dsimp only at this; omega⟩
  have hall : ∀ x', x₀ - kL ≤ x' → x' < x₀ + m + kR → HasPost r s T.placed x' y₀ := by
    intro x' h1 h2
    by_cases h3 : x' < x₀
    · have := hkL' (x₀ - 1 - x').toNat (by omega)
      rw [show x₀ - 1 - (((x₀ - 1 - x').toNat : Nat) : Int) = x' by omega] at this
      exact this
    · by_cases h4 : x' < x₀ + m
      · have := hposts0 (x' - x₀) (by omega) (by omega)
        rw [show x₀ + (x' - x₀) = x' by omega] at this
        exact this
      · have := hkR' (x' - x₀ - m).toNat (by omega)
        rw [show x₀ + m + (((x' - x₀ - m).toNat : Nat) : Int) = x' by omega] at this
        exact this
  generalize hxL : x₀ - (kL : Int) = xL at hall
  generalize hxR : x₀ + (m : Int) + (kR : Int) = xR at hall
  have hkL2 : ¬ HasPost r s T.placed (xL - 1) y₀ := by
    rw [show xL - 1 = x₀ - 1 - (kL : Int) by omega]; exact hkL
  have hkR2 : ¬ HasPost r s T.placed xR y₀ := by rw [← hxR]; exact hkR
  -- the labels along the run
  have hlp := T.lam_posts hs (x₀ := xL) (x₁ := xR) (y₀ := y₀) (by omega) hall
  have hbase : T.lam (xL, y₀) = c.hz (xL - x₀) := by
    have := hlp x₀ y₀ (by omega) (by omega) (Int.le_refl _) (by omega)
    rw [hc0, show y₀ - y₀ = 0 by omega, FP.vz_zero] at this
    rw [FP.eq_hz_neg this.symm, show -(x₀ - xL) = xL - x₀ by omega]
  have hlab : ∀ x', xL ≤ x' → x' ≤ xR → T.lam (x', y₀ + 1) = (c.hz (x' - x₀)).vz 1 := by
    intro x' h1 h2
    rw [hlp x' (y₀ + 1) h1 h2 (by omega) (by omega), hbase, FP.hz_add,
      show xL - x₀ + (x' - xL) = x' - x₀ by omega, show y₀ + 1 - y₀ = 1 by omega]
  -- the ends of the run are congruent to `x₀` modulo `m`
  have hcong : ∀ x', xL ≤ x' → x' ≤ xR → ¬ (m : Int) ∣ x' - x₀ → IsPoint D x' (y₀ + 1) →
      HasPost r s T.placed (x' - 1) y₀ ∧ HasPost r s T.placed x' y₀ := by
    intro x' h1 h2 hnd hpt
    obtain ⟨e, u, v⟩ := div_mod_pos m hm0 (x' - x₀)
    have hu0 : (x' - x₀) % (m : Int) ≠ 0 := by
      intro h0
      exact hnd ⟨(x' - x₀) / (m : Int), by omega⟩
    have hl := hlab x' h1 h2
    rw [FP.hz_congr c (a := x' - x₀) (b := (x' - x₀) % (m : Int))
      ⟨(x' - x₀) / (m : Int), by omega⟩] at hl
    obtain ⟨hp, _⟩ := T.posts_of_high hm hs hH hpt (a := (x' - x₀) % (m : Int)) (b := 1)
      (by omega) (by omega) (by omega) (by omega) hc hclen hl
    have k1 := hp ((x' - x₀) % (m : Int) - 1) (by omega) (by omega)
    have k2 := hp ((x' - x₀) % (m : Int)) (by omega) (by omega)
    rw [show x' - (x' - x₀) % (m : Int) + ((x' - x₀) % (m : Int) - 1) = x' - 1 by omega,
      show y₀ + 1 - 1 = y₀ by omega] at k1
    rw [show x' - (x' - x₀) % (m : Int) + (x' - x₀) % (m : Int) = x' by omega,
      show y₀ + 1 - 1 = y₀ by omega] at k2
    exact ⟨k1, k2⟩
  have hdivL : (m : Int) ∣ xL - x₀ := by
    apply Classical.byContradiction
    intro hnd
    have hpt : IsPoint D xL (y₀ + 1) := Or.inr (Or.inr (Or.inr (by
      rw [show y₀ + 1 - 1 = y₀ by omega]
      exact T.post_mem (hall xL (Int.le_refl _) (by omega)) (Int.le_refl _) (by omega))))
    exact hkL2 (hcong xL (Int.le_refl _) (by omega) hnd hpt).1
  have hdivR : (m : Int) ∣ xR - x₀ := by
    apply Classical.byContradiction
    intro hnd
    have hpt : IsPoint D xR (y₀ + 1) := Or.inr (Or.inr (Or.inl (by
      rw [show y₀ + 1 - 1 = y₀ by omega]
      exact T.post_mem (hall (xR - 1) (by omega) (by omega)) (Int.le_refl _) (by omega))))
    exact hkR2 (hcong xR (by omega) (Int.le_refl _) hnd hpt).2
  -- the run consists of whole slabs
  have hfirst : (r, s, (xL, y₀)) ∈ T.placed := by
    obtain ⟨q, hq, e, h1, h2⟩ := hall xL (Int.le_refl _) (by omega)
    have hq1 : q.1 = xL := by
      apply Classical.byContradiction
      intro hne
      exact hkL2 ⟨q, hq, e, by omega, by omega⟩
    rw [show ((xL, y₀) : Cell) = q from Prod.ext hq1.symm e.symm]
    exact hq
  obtain ⟨k, hk, hslabs⟩ := T.posts_run hr hs (xR - xL).toNat xL xR (Nat.le_refl _) (by omega)
    hall hkR2 hfirst
  have hmk : m ∣ k := by
    have h1 : (m : Int) ∣ (r : Int) * (k : Int) := by
      rw [← hk]
      have := Int.dvd_sub hdivR hdivL
      rw [show xR - x₀ - (xL - x₀) = xR - xL by omega] at this
      exact this
    rw [← Int.natCast_mul, Int.natCast_dvd_natCast] at h1
    exact Nat.Coprime.dvd_of_dvd_mul_left hmr h1
  have hk0 : 0 < k := by
    apply Classical.byContradiction
    intro h0
    have : k = 0 := by omega
    subst this
    omega
  have hmk' : m ≤ k := Nat.le_of_dvd hk0 hmk
  -- the turn
  have hcL : T.lam (xL, y₀) = c := by rw [hbase, FP.hz_of_dvd c hdivL]
  obtain ⟨T', hw, hn, heq⟩ := T.turn hm hs hr hpts.1 (fun x y h => hpts.mem h)
    (x₀ := xL) (y₀ := y₀) (fun i h1 h2 => by
      have := hslabs i.toNat (by omega)
      rw [show ((i.toNat : Nat) : Int) = i by omega] at this
      exact this) (by rw [hcL]; exact hc)
  rcases hT.2 T' (LTiling.fits_of_eq hT.1 heq) with h | h <;> omega

/-- **Preferred tilings.** In a preferred tiling every point has height at most `M + 1`, and
the label of every point of height `M + 1` ends with `H`. -/
theorem LTiling.preferred_heights (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r)
    (hmr : Nat.Coprime m r) {β : Cell → FP m s} {pts : List Cell} (hpts : PointList D pts)
    {M : Nat} (hM1 : 1 ≤ M) (hM : ∀ x y, IsBoundaryPoint D x y → (β (x, y)).len ≤ M)
    (T : LTiling m r s D) (hT : T.Preferred β pts) :
    ∀ x y, IsPoint D x y →
      (T.lam (x, y)).len ≤ M + 1 ∧ ((T.lam (x, y)).len = M + 1 → (T.lam (x, y)).endsH) := by
  have hm0 : 0 < m := by omega
  have hs0 : 0 < s := by omega
  -- the preferred tilings have the same weight
  have hW : ∀ T' : LTiling m r s D, T'.Preferred β pts →
      weight T'.lam pts = weight T.lam pts := by
    intro T' hT'
    rcases hT.2 T' hT'.1 with h | h <;> rcases hT'.2 T hT.1 with h' | h' <;> omega
  -- the greatest height over all preferred tilings is at most `M + 1`
  have hK : ∀ T' : LTiling m r s D, T'.Preferred β pts → kmax T'.lam pts ≤ M + 1 := by
    apply Classical.byContradiction
    intro hne
    have hne' : ∃ T' : LTiling m r s D, T'.Preferred β pts ∧ M + 1 < kmax T'.lam pts :=
      Classical.byContradiction fun h => hne fun T' hT' =>
        Classical.byContradiction fun h' => h ⟨T', hT', by omega⟩
    obtain ⟨T₀, hT₀, hK₀⟩ := hne'
    -- the largest greatest height `K*` of a preferred tiling
    let W₀ := weight T.lam pts
    obtain ⟨j, hj, hj'⟩ := exists_first
      (fun j : Nat => ¬ ∃ T' : LTiling m r s D, T'.Preferred β pts ∧ kmax T'.lam pts = W₀ - j)
      ⟨W₀ - kmax T₀.lam pts, fun h => h ⟨T₀, hT₀, by
        have := kmax_le_weight T₀.lam pts
        rw [hW T₀ hT₀] at this
        omega⟩⟩
    have hj2 := Classical.not_not.mp hj
    obtain ⟨T₁, hT₁, hK₁⟩ := hj2
    generalize hKs : W₀ - j = Ks at hK₁
    have hmax : ∀ T' : LTiling m r s D, T'.Preferred β pts → kmax T'.lam pts ≤ Ks := by
      intro T' hT'
      apply Classical.byContradiction
      intro hgt
      have h1 := kmax_le_weight T'.lam pts
      rw [hW T' hT'] at h1
      exact hj' (W₀ - kmax T'.lam pts) (by omega) ⟨T', hT', by omega⟩
    have hKs2 : M + 2 ≤ Ks := by have := hmax T₀ hT₀; omega
    -- every preferred tiling of greatest height `K*` has a high pile
    have hpile : ∀ T' : LTiling m r s D, T'.Preferred β pts → kmax T'.lam pts = Ks →
        ∃ x₀ y₀, HighPile T' Ks x₀ y₀ := by
      intro T' hT' hK'
      have hH := T'.heights_of_fits hT'.1 hM hpts (Nat.le_of_eq hK') (by omega)
      obtain ⟨⟨px, py⟩, hp, hpl⟩ := exists_kmax T'.lam (pts := pts) (by omega)
      have hpt := (hpts.2 (px, py)).mp hp
      have hV := T'.no_high_V hm hs hr hmr hpts hM1 hT' hH hpt (by rw [hpl, hK'])
      have hHp : (T'.lam (px, py)).endsH := FP.endsH_of_not_endsV hV (by rw [hpl]; omega)
      obtain ⟨g, a, hg, ha0, ha1, hga, hlen1⟩ := FP.exists_of_endsH _ hHp
      have hgV : g.endsV := FP.endsV_of_not_endsH hg (by omega)
      obtain ⟨c, b, hc, hb0, hb1, hcb, hlen2⟩ := FP.exists_of_endsV g hgV
      obtain ⟨h1, h2⟩ := T'.pile_of_high hm hs hH hpt (a := a) (b := b) (by omega) (by omega)
        (by omega) (by omega) hc (by omega) (by rw [← hga, ← hcb])
      exact ⟨px - a, py - b, h1, by rw [h2]; exact hc, by rw [h2]; omega⟩
    -- a high pile can be moved to the right
    let Q : Int → Prop := fun x₀ => ∃ T' : LTiling m r s D, T'.Preferred β pts ∧
      kmax T'.lam pts = Ks ∧ ∃ y₀, HighPile T' Ks x₀ y₀
    have hQb : ∀ x₀, Q x₀ → x₀ ≤ absBound pts := by
      rintro x₀ ⟨T', _, _, y₀, hp, _, _⟩
      have := hpts.bound (T'.bar_mem (hp 0 (Int.le_refl _) (by omega)) (Int.le_refl _)
        (by omega))
      unfold InSq at this
      dsimp only at this
      omega
    have hQs : ∀ x₀, Q x₀ → ∃ d : Int, 1 ≤ d ∧ Q (x₀ + d) := by
      rintro x₀ ⟨T', hT', hK', y₀, hp⟩
      have hH := T'.heights_of_fits hT'.1 hM hpts (Nat.le_of_eq hK') (by omega)
      have hl := T'.lam_pile_right hm hs hp.1 1 (by omega) (by omega)
      have hd1 : ¬ (s : Int) ∣ 1 := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
      have hin : IsInner D (x₀ + m) (y₀ + 1) := by
        apply inner_of_gt hH.bdry (Or.inr (Or.inl (T'.bar_mem (hp.1 1 (by omega) (by omega))
          (by omega) (by omega))))
        rw [hl, FP.len_vz _ hp.2.1 hs0 hd1]
        have := hp.2.2
        omega
      rcases T'.side_inner hm hs hH hp (j := 1) (by omega) (by omega) hin with h | h
      · exact ⟨m, by omega, T', hT', hK', y₀, h⟩
      · have hcH : (T'.lam (x₀, y₀)).endsH :=
          FP.endsH_of_not_endsV hp.2.1 (by have := hp.2.2; omega)
        obtain ⟨T'', hw, hn, hpl, hlab, heq, hsame⟩ := T'.slide hm hs hr hpts.1
          (fun x y h => hpts.mem h) hp.1 h hcH
        have hfit := LTiling.fits_of_eq hT'.1 hsame
        have hw' : weight T''.lam pts = weight T'.lam pts := by
          rcases hT'.2 T'' hfit with h | h <;> omega
        obtain ⟨hlen, hdH⟩ := heq hw'
        have hpref : T''.Preferred β pts := by
          refine ⟨hfit, fun T₃ hT₃ => ?_⟩
          rcases hT'.2 T₃ hT₃ with h | h
          · exact Or.inl (by omega)
          · exact Or.inr ⟨by omega, by omega⟩
        -- a point strictly inside the box of the new pile has height `K*`
        have hlab2 := T''.lam_pile hm hs hpl (x₀ + r + 1) (y₀ + 1) (by omega) (by omega)
          (by omega) (by omega)
        rw [hlab, show x₀ + r + 1 - (x₀ + r) = 1 by omega, show y₀ + 1 - y₀ = 1 by omega] at hlab2
        have hdV : ¬ ((T'.lam (x₀, y₀)).hz r).endsV := FP.not_endsV_of_endsH hdH
        have hm1 : ¬ (m : Int) ∣ 1 := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
        have hlen3 : (T''.lam (x₀ + r + 1, y₀ + 1)).len = Ks := by
          rw [hlab2, FP.len_hz _ (FP.not_endsH_of_endsV (FP.endsV_vz _ hdV hs0 hd1)) hm0 hm1,
            FP.len_vz _ hdV hs0 hd1, hlen]
          have := hp.2.2
          omega
        have hpt : IsPoint D (x₀ + r + 1) (y₀ + 1) := Or.inl (T''.bar_mem
          (hpl 1 (by omega) (by omega)) (by omega) (by omega))
        have hK'' : kmax T''.lam pts = Ks := by
          have h1 := le_kmax T''.lam (hpts.mem hpt)
          have h2 := hmax T'' hpref
          omega
        exact ⟨r, by omega, T'', hpref, hK'', y₀, hpl, by rw [hlab]; exact hdV,
          by rw [hlab, hlen]; exact hp.2.2⟩
    -- the abscissas of high piles are bounded: a contradiction
    have hnone : ∀ n : Nat, ∀ x₀ : Int, (absBound pts - x₀).toNat ≤ n → ¬ Q x₀ := by
      intro n
      induction n with
      | zero =>
        intro x₀ hn hQ
        obtain ⟨d, hd, hQd⟩ := hQs x₀ hQ
        have := hQb _ hQd
        omega
      | succ n ih =>
        intro x₀ hn hQ
        obtain ⟨d, hd, hQd⟩ := hQs x₀ hQ
        have := hQb _ hQd
        exact ih (x₀ + d) (by omega) hQd
    obtain ⟨x₀, y₀, hp⟩ := hpile T₁ hT₁ hK₁
    exact hnone _ x₀ (Nat.le_refl _) ⟨T₁, hT₁, hK₁, y₀, hp⟩
  intro x y hpt
  have h1 := le_kmax T.lam (hpts.mem hpt)
  have h2 := hK T hT
  refine ⟨by omega, fun heq => ?_⟩
  have hH := T.heights_of_fits hT.1 hM hpts (K := M + 1) h2 (by omega)
  have hV := T.no_high_V hm hs hr hmr hpts hM1 hT hH hpt heq
  exact FP.endsH_of_not_endsV hV (by omega)

end Tiling.Rect2
