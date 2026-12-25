module

public import Tiling.Rect2.BarDefs
import Lean.Elab.Tactic.Omega

/-!
# A bar and a second rectangle: highest points

Let a labeled tiling by bars `m × 1` and slabs `r × s` be given, let `M` bound the heights (the
numbers of syllables of the labels) of the boundary points, let `K` bound the heights of all
points, and let `M < K` (`Heights`). A point `u` of height `K` is then an inner point, and the
tiling near `u` is determined by the last two syllables of its label:

* `bar_of_high`: if the label of `u = (x, y)` is `g H^a` with `0 < a < m`, where `g` has
  `K - 1` syllables and does not end with `H`, then no north or south edge at `u` is an edge of
  the tiling, the tiling has the bars at `(x - a, y)` and `(x - a, y - 1)`, and the point
  `(x - a, y)` has the label `g`.
* `pile_of_high`: if the label of `u` is `c V^b H^a` with `0 < a < m`, `0 < b < s`, where `c`
  has `K - 2` syllables, the tiling has a pile at `(x - a, y - b)` with corner label `c`.
* `post_of_high` and `posts_of_high`: the same with the two coordinates exchanged, for a label
  `c H^a V^b`: the tiling has the posts at `(x - a + i, y - b)` for `0 ≤ i < m`.

The argument: an edge of the tiling at `u` in the wrong direction would lead to a point of
height `K + 1`; so the edge lies inside a piece, and if this piece were not aligned with `u` as
claimed, the corner of the piece would again be followed by a point of height `K + 1`.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-- Bounds for the heights of a labeled tiling: `M` bounds the heights of the boundary points,
`K` bounds the heights of all points, and `M < K`. -/
structure Heights {m r s : Nat} {D : Cell → Prop} (T : LTiling m r s D) (M K : Nat) : Prop where
  /-- The boundary points have height at most `M`. -/
  bdry : ∀ x y, IsBoundaryPoint D x y → (T.lam (x, y)).len ≤ M
  /-- All points have height at most `K`. -/
  all : ∀ x y, IsPoint D x y → (T.lam (x, y)).len ≤ K
  /-- `M < K`. -/
  lt : M < K

namespace LTiling

variable {m r s : Nat} {D : Cell → Prop} (T : LTiling m r s D)

/-- **A highest point whose label ends with `H`.** If the label of `u = (x, y)` is `g H^a`
with `0 < a < m`, where `g` has `K - 1` syllables and does not end with `H`, then the north and
the south edge at `u` are not edges of the tiling, the tiling has the bars at `(x - a, y)` and
`(x - a, y - 1)`, and the point `(x - a, y)` has the label `g`. -/
theorem bar_of_high (hm : 2 ≤ m) (hs : 2 ≤ s) {M K : Nat} (hH : Heights T M K) {x y : Int}
    (hu : IsPoint D x y) {g : FP m s} {a : Int} (ha : 0 < a) (ha' : a < m) (hg : ¬ g.endsH)
    (hlen : g.len + 1 = K) (hlam : T.lam (x, y) = g.hz a) :
    (m, 1, (x - a, y)) ∈ T.placed ∧ (m, 1, (x - a, y - 1)) ∈ T.placed ∧
      T.lam (x - a, y) = g ∧ ¬ VEdge D m T.placed x y ∧ ¬ VEdge D m T.placed x (y - 1) := by
  have hm0 : 0 < m := by omega
  have hs0 : 0 < s := by omega
  have hda : ¬ (m : Int) ∣ a := not_dvd_of_abs_lt (by omega) (by omega) ha'
  have hlu : (T.lam (x, y)).len = K := by rw [hlam, FP.len_hz g hg hm0 hda]; exact hlen
  have hs1 : ¬ (s : Int) ∣ 1 := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
  have hs1' : ¬ (s : Int) ∣ -1 := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
  obtain ⟨c1, c2, c3, c4⟩ := inner_of_gt hH.bdry hu (by rw [hlu]; exact hH.lt)
  -- a label `g H^d V^e` with nontrivial syllables has `K + 1` syllables
  have hbig : ∀ d e : Int, ¬ (m : Int) ∣ d → ¬ (s : Int) ∣ e → ((g.hz d).vz e).len = K + 1 := by
    intro d e hd he
    rw [FP.len_vz _ (FP.not_endsV_of_endsH (FP.endsH_hz g hg hm0 hd)) hs0 he,
      FP.len_hz g hg hm0 hd]
    omega
  have hv1 : ¬ VEdge D m T.placed x y := by
    intro hv
    have h1 := T.vrule x y hv
    have h2 := hH.all x (y + 1) (Or.inr (Or.inr (Or.inr (by
      rw [show y + 1 - 1 = y by omega]; exact c1))))
    rw [h1, hlam, hbig a 1 hda hs1] at h2
    omega
  have hv2 : ¬ VEdge D m T.placed x (y - 1) := by
    intro hv
    have h1 := T.vrule x (y - 1) hv
    rw [show y - 1 + 1 = y by omega] at h1
    have h2 := hH.all x (y - 1) (Or.inl c4)
    rw [FP.eq_vz_neg h1.symm, hlam, hbig a (-1) hda hs1'] at h2
    omega
  -- the bar that contains the north edge at `u`
  obtain ⟨q, hq, hq1, hq2⟩ := T.bar_of_not_vedge hv1 (Or.inl c1)
  have hqy : q.2 = y := by unfold InRect at hq1; dsimp only at hq1; omega
  have hqx : q.1 ≤ x - 1 ∧ x < q.1 + m := by
    unfold InRect at hq1 hq2; dsimp only at hq1 hq2; omega
  have hq' : (m, 1, (q.1, y)) ∈ T.placed := by rw [← hqy]; exact hq
  have hl1 := T.lam_bar_bottom hs hq' x (by omega) (by omega)
  have hl2 : T.lam (q.1, y) = g.hz (a - (x - q.1)) := by
    rw [FP.eq_hz_neg hl1.symm, hlam, FP.hz_add, ← Int.sub_eq_add_neg]
  have key1 : q.1 = x - a := by
    apply Classical.byContradiction
    intro hne
    have hd : ¬ (m : Int) ∣ a - (x - q.1) := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
    have h3 := T.lam_bar_left hm0 hq'
    have h4 := hH.all q.1 (y + 1) (Or.inr (Or.inr (Or.inr (by
      rw [show y + 1 - 1 = y by omega]; exact T.bar_mem hq' (Int.le_refl _) (by omega)))))
    rw [h3, hl2, hbig _ 1 hd hs1] at h4
    omega
  have hb1 : (m, 1, (x - a, y)) ∈ T.placed := by rw [← key1]; exact hq'
  have hg1 : T.lam (x - a, y) = g := by
    rw [← key1, hl2, key1, show a - (x - (x - a)) = 0 by omega, FP.hz_zero]
  -- the bar that contains the south edge at `u`
  obtain ⟨p, hp, hp1, hp2⟩ := T.bar_of_not_vedge hv2 (Or.inl c4)
  have hpy : p.2 = y - 1 := by unfold InRect at hp1; dsimp only at hp1; omega
  have hpx : p.1 ≤ x - 1 ∧ x < p.1 + m := by
    unfold InRect at hp1 hp2; dsimp only at hp1 hp2; omega
  have hp' : (m, 1, (p.1, y - 1)) ∈ T.placed := by rw [← hpy]; exact hp
  have hk1 := T.lam_bar_top hs hp' x (by omega) (by omega)
  rw [show y - 1 + 1 = y by omega] at hk1
  have hk2 : T.lam (p.1, y) = g.hz (a - (x - p.1)) := by
    rw [FP.eq_hz_neg hk1.symm, hlam, FP.hz_add, ← Int.sub_eq_add_neg]
  have key2 : p.1 = x - a := by
    apply Classical.byContradiction
    intro hne
    have hd : ¬ (m : Int) ∣ a - (x - p.1) := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
    have h3 := T.lam_bar_left hm0 hp'
    rw [show y - 1 + 1 = y by omega] at h3
    have h4 := hH.all p.1 (y - 1) (Or.inl (T.bar_mem hp' (Int.le_refl _) (by omega)))
    rw [FP.eq_vz_neg h3.symm, hk2, hbig _ (-1) hd hs1'] at h4
    omega
  exact ⟨hb1, by rw [← key2]; exact hp', hg1, hv1, hv2⟩

/-- **A highest point whose label ends with `H`: the pile.** If the label of `u = (x, y)` is
`c V^b H^a` with `0 < a < m` and `0 < b < s`, where `c` has `K - 2` syllables and does not end
with `V`, the tiling has a pile at `(x - a, y - b)`, and its lower left corner has the label
`c`. -/
theorem pile_of_high (hm : 2 ≤ m) (hs : 2 ≤ s) {M K : Nat} (hH : Heights T M K) {x y : Int}
    (hu : IsPoint D x y) {c : FP m s} {a b : Int} (ha : 0 < a) (ha' : a < m) (hb : 0 < b)
    (hb' : b < s) (hc : ¬ c.endsV) (hlen : c.len + 2 = K)
    (hlam : T.lam (x, y) = (c.vz b).hz a) :
    HasPile m s T.placed (x - a) (y - b) ∧ T.lam (x - a, y - b) = c := by
  have hm0 : 0 < m := by omega
  have hs0 : 0 < s := by omega
  have hcv : ∀ t : Int, 0 < t → t < s → ¬ (c.vz t).endsH ∧ (c.vz t).len + 1 = K := by
    intro t h1 h2
    have hd : ¬ (s : Int) ∣ t := not_dvd_of_abs_lt (by omega) (by omega) h2
    exact ⟨FP.not_endsH_of_endsV (FP.endsV_vz c hc hs0 hd), by rw [FP.len_vz c hc hs0 hd]; omega⟩
  obtain ⟨hu1, hu2, hu3, _, _⟩ :=
    T.bar_of_high hm hs hH hu ha ha' (hcv b hb hb').1 (hcv b hb hb').2 hlam
  -- the bars above
  have up : ∀ n : Nat, b + n < s →
      (m, 1, (x - a, y + n)) ∈ T.placed ∧ T.lam (x - a, y + n) = c.vz (b + n) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [show y + ((0 : Nat) : Int) = y by omega, show b + ((0 : Nat) : Int) = b by omega]
      exact ⟨hu1, hu3⟩
    | succ n ih =>
      intro hn
      obtain ⟨hbar, hl⟩ := ih (by omega)
      have h1 := T.lam_bar_left hm0 hbar
      rw [hl, FP.vz_add] at h1
      have h2 := T.lam_bar_top hs hbar (x - a + 1) (by omega) (by omega)
      rw [h1, show x - a + 1 - (x - a) = 1 by omega] at h2
      have hpt : IsPoint D (x - a + 1) (y + n + 1) := Or.inr (Or.inr (Or.inl (by
        rw [show x - a + 1 - 1 = x - a by omega, show y + (n : Int) + 1 - 1 = y + n by omega]
        exact T.bar_mem hbar (Int.le_refl _) (by omega))))
      obtain ⟨h3, _, h5, _, _⟩ := T.bar_of_high hm hs hH hpt (a := 1) (by omega) (by omega)
        (hcv (b + n + 1) (by omega) (by omega)).1 (hcv (b + n + 1) (by omega) (by omega)).2 h2
      rw [show x - a + 1 - 1 = x - a by omega] at h3 h5
      rw [show y + ((n + 1 : Nat) : Int) = y + n + 1 by omega,
        show b + ((n + 1 : Nat) : Int) = b + n + 1 by omega]
      exact ⟨h3, h5⟩
  -- the bars below
  have down : ∀ n : Nat, (n : Int) < b →
      (m, 1, (x - a, y - 1 - n)) ∈ T.placed ∧ T.lam (x - a, y - n) = c.vz (b - n) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [show y - 1 - ((0 : Nat) : Int) = y - 1 by omega,
        show y - ((0 : Nat) : Int) = y by omega, show b - ((0 : Nat) : Int) = b by omega]
      exact ⟨hu2, hu3⟩
    | succ n ih =>
      intro hn
      obtain ⟨hbar, hl⟩ := ih (by omega)
      have h1 := T.lam_bar_left hm0 hbar
      rw [show y - 1 - (n : Int) + 1 = y - n by omega, hl] at h1
      have h1' : T.lam (x - a, y - 1 - n) = c.vz (b - n - 1) := by
        rw [FP.eq_vz_neg h1.symm, FP.vz_add, show b - (n : Int) + -1 = b - n - 1 by omega]
      have h2 := T.lam_bar_bottom hs hbar (x - a + 1) (by omega) (by omega)
      rw [h1', show x - a + 1 - (x - a) = 1 by omega] at h2
      have hpt : IsPoint D (x - a + 1) (y - 1 - n) := Or.inr (Or.inl (by
        rw [show x - a + 1 - 1 = x - a by omega]
        exact T.bar_mem hbar (Int.le_refl _) (by omega)))
      obtain ⟨_, h4, h5, _, _⟩ := T.bar_of_high hm hs hH hpt (a := 1) (by omega) (by omega)
        (hcv (b - n - 1) (by omega) (by omega)).1 (hcv (b - n - 1) (by omega) (by omega)).2 h2
      rw [show x - a + 1 - 1 = x - a by omega] at h4 h5
      rw [show y - 1 - ((n + 1 : Nat) : Int) = y - 1 - n - 1 by omega,
        show y - ((n + 1 : Nat) : Int) = y - 1 - n by omega,
        show b - ((n + 1 : Nat) : Int) = b - n - 1 by omega]
      exact ⟨h4, h5⟩
  have hpile : HasPile m s T.placed (x - a) (y - b) := by
    intro j hj0 hj1
    by_cases hjb : b ≤ j
    · have := (up (j - b).toNat (by omega)).1
      rw [show y + (((j - b).toNat : Nat) : Int) = y - b + j by omega] at this
      exact this
    · have := (down (b - 1 - j).toNat (by omega)).1
      rw [show y - 1 - (((b - 1 - j).toNat : Nat) : Int) = y - b + j by omega] at this
      exact this
  refine ⟨hpile, ?_⟩
  have h1 := T.lam_pile hm hs hpile (x - a) y (Int.le_refl _) (by omega) (by omega) (by omega)
  rw [show x - a - (x - a) = 0 by omega, FP.hz_zero, show y - (y - b) = b by omega, hu3] at h1
  rw [FP.eq_vz_neg h1.symm, FP.vz_add, show b + -b = 0 by omega, FP.vz_zero]

/-- **A highest point whose label ends with `V`.** If the label of `u = (x, y)` is `g V^b`
with `0 < b < s`, where `g` has `K - 1` syllables and does not end with `V`, then the east and
the west edge at `u` are not edges of the tiling, the tiling has the posts at `(x, y - b)` and
`(x - 1, y - b)`, and the point `(x, y - b)` has the label `g`. -/
theorem post_of_high (hm : 2 ≤ m) (hs : 2 ≤ s) {M K : Nat} (hH : Heights T M K) {x y : Int}
    (hu : IsPoint D x y) {g : FP m s} {b : Int} (hb : 0 < b) (hb' : b < s) (hg : ¬ g.endsV)
    (hlen : g.len + 1 = K) (hlam : T.lam (x, y) = g.vz b) :
    HasPost r s T.placed x (y - b) ∧ HasPost r s T.placed (x - 1) (y - b) ∧
      T.lam (x, y - b) = g ∧ ¬ HEdge D r s T.placed x y ∧ ¬ HEdge D r s T.placed (x - 1) y := by
  have hm0 : 0 < m := by omega
  have hs0 : 0 < s := by omega
  have hdb : ¬ (s : Int) ∣ b := not_dvd_of_abs_lt (by omega) (by omega) hb'
  have hlu : (T.lam (x, y)).len = K := by rw [hlam, FP.len_vz g hg hs0 hdb]; exact hlen
  have hm1 : ¬ (m : Int) ∣ 1 := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
  have hm1' : ¬ (m : Int) ∣ -1 := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
  obtain ⟨c1, c2, c3, c4⟩ := inner_of_gt hH.bdry hu (by rw [hlu]; exact hH.lt)
  have hbig : ∀ d e : Int, ¬ (s : Int) ∣ d → ¬ (m : Int) ∣ e → ((g.vz d).hz e).len = K + 1 := by
    intro d e hd he
    rw [FP.len_hz _ (FP.not_endsH_of_endsV (FP.endsV_vz g hg hs0 hd)) hm0 he,
      FP.len_vz g hg hs0 hd]
    omega
  have hh1 : ¬ HEdge D r s T.placed x y := by
    intro hh
    have h1 := T.hrule x y hh
    have h2 := hH.all (x + 1) y (Or.inr (Or.inl (by
      rw [show x + 1 - 1 = x by omega]; exact c1)))
    rw [h1, hlam, hbig b 1 hdb hm1] at h2
    omega
  have hh2 : ¬ HEdge D r s T.placed (x - 1) y := by
    intro hh
    have h1 := T.hrule (x - 1) y hh
    rw [show x - 1 + 1 = x by omega] at h1
    have h2 := hH.all (x - 1) y (Or.inl c2)
    rw [FP.eq_hz_neg h1.symm, hlam, hbig b (-1) hdb hm1'] at h2
    omega
  -- the post that contains the east edge at `u`
  obtain ⟨q, hq, hq1, hq2⟩ := T.slab_of_not_hedge hh1 (Or.inl c1)
  have hqy : q.2 ≤ y - 1 ∧ y < q.2 + s := by
    unfold InRect at hq1 hq2; dsimp only at hq1 hq2; omega
  have hqx : q.1 ≤ x ∧ x < q.1 + r := by unfold InRect at hq1; dsimp only at hq1; omega
  have hpost : HasPost r s T.placed x q.2 := ⟨q, hq, rfl, hqx.1, hqx.2⟩
  have hl1 := T.lam_post_left hs hpost y (by omega) (by omega)
  have hl2 : T.lam (x, q.2) = g.vz (b - (y - q.2)) := by
    rw [FP.eq_vz_neg hl1.symm, hlam, FP.vz_add, ← Int.sub_eq_add_neg]
  have key1 : q.2 = y - b := by
    apply Classical.byContradiction
    intro hne
    have hd : ¬ (s : Int) ∣ b - (y - q.2) := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
    have h3 := T.lam_post_bottom hs hpost
    have h4 := hH.all (x + 1) q.2 (Or.inr (Or.inl (by
      rw [show x + 1 - 1 = x by omega]; exact T.post_mem hpost (Int.le_refl _) (by omega))))
    rw [h3, hl2, hbig _ 1 hd hm1] at h4
    omega
  rw [key1] at hpost hl2
  have hg1 : T.lam (x, y - b) = g := by
    rw [hl2, show b - (y - (y - b)) = 0 by omega, FP.vz_zero]
  -- the post that contains the west edge at `u`
  obtain ⟨p, hp, hp1, hp2⟩ := T.slab_of_not_hedge hh2 (Or.inl c2)
  have hpy : p.2 ≤ y - 1 ∧ y < p.2 + s := by
    unfold InRect at hp1 hp2; dsimp only at hp1 hp2; omega
  have hpx : p.1 ≤ x - 1 ∧ x - 1 < p.1 + r := by unfold InRect at hp1; dsimp only at hp1; omega
  have hpost' : HasPost r s T.placed (x - 1) p.2 := ⟨p, hp, rfl, hpx.1, hpx.2⟩
  have hk1 := T.lam_post_right hs hpost' y (by omega) (by omega)
  rw [show x - 1 + 1 = x by omega] at hk1
  have hk2 : T.lam (x, p.2) = g.vz (b - (y - p.2)) := by
    rw [FP.eq_vz_neg hk1.symm, hlam, FP.vz_add, ← Int.sub_eq_add_neg]
  have key2 : p.2 = y - b := by
    apply Classical.byContradiction
    intro hne
    have hd : ¬ (s : Int) ∣ b - (y - p.2) := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
    have h3 := T.lam_post_bottom hs hpost'
    rw [show x - 1 + 1 = x by omega] at h3
    have h4 := hH.all (x - 1) p.2 (Or.inl (T.post_mem hpost' (Int.le_refl _) (by omega)))
    rw [FP.eq_hz_neg h3.symm, hk2, hbig _ (-1) hd hm1'] at h4
    omega
  rw [key2] at hpost'
  exact ⟨hpost, hpost', hg1, hh1, hh2⟩

/-- **A highest point whose label ends with `V`: the posts.** If the label of `u = (x, y)` is
`c H^a V^b` with `0 < a < m` and `0 < b < s`, where `c` has `K - 2` syllables and does not end
with `H`, the tiling has the posts at `(x - a + i, y - b)` for `0 ≤ i < m`, and the point
`(x - a, y - b)` has the label `c`. -/
theorem posts_of_high (hm : 2 ≤ m) (hs : 2 ≤ s) {M K : Nat} (hH : Heights T M K) {x y : Int}
    (hu : IsPoint D x y) {c : FP m s} {a b : Int} (ha : 0 < a) (ha' : a < m) (hb : 0 < b)
    (hb' : b < s) (hc : ¬ c.endsH) (hlen : c.len + 2 = K)
    (hlam : T.lam (x, y) = (c.hz a).vz b) :
    (∀ i : Int, 0 ≤ i → i < m → HasPost r s T.placed (x - a + i) (y - b)) ∧
      T.lam (x - a, y - b) = c := by
  have hm0 : 0 < m := by omega
  have hs0 : 0 < s := by omega
  have hch : ∀ t : Int, 0 < t → t < m → ¬ (c.hz t).endsV ∧ (c.hz t).len + 1 = K := by
    intro t h1 h2
    have hd : ¬ (m : Int) ∣ t := not_dvd_of_abs_lt (by omega) (by omega) h2
    exact ⟨FP.not_endsV_of_endsH (FP.endsH_hz c hc hm0 hd), by rw [FP.len_hz c hc hm0 hd]; omega⟩
  obtain ⟨hu1, hu2, hu3, _, _⟩ :=
    T.post_of_high hm hs hH hu hb hb' (hch a ha ha').1 (hch a ha ha').2 hlam
  -- the posts to the east
  have right : ∀ n : Nat, a + n < m →
      HasPost r s T.placed (x + n) (y - b) ∧ T.lam (x + n, y - b) = c.hz (a + n) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [show x + ((0 : Nat) : Int) = x by omega, show a + ((0 : Nat) : Int) = a by omega]
      exact ⟨hu1, hu3⟩
    | succ n ih =>
      intro hn
      obtain ⟨hpost, hl⟩ := ih (by omega)
      have h1 := T.lam_post_bottom hs hpost
      rw [hl, FP.hz_add] at h1
      have h2 := T.lam_post_right hs hpost (y - b + 1) (by omega) (by omega)
      rw [h1, show y - b + 1 - (y - b) = 1 by omega] at h2
      have hpt : IsPoint D (x + n + 1) (y - b + 1) := Or.inr (Or.inr (Or.inl (by
        rw [show x + (n : Int) + 1 - 1 = x + n by omega, show y - b + 1 - 1 = y - b by omega]
        exact T.post_mem hpost (Int.le_refl _) (by omega))))
      obtain ⟨h3, _, h5, _, _⟩ := T.post_of_high hm hs hH hpt (b := 1) (by omega) (by omega)
        (hch (a + n + 1) (by omega) (by omega)).1 (hch (a + n + 1) (by omega) (by omega)).2 h2
      rw [show y - b + 1 - 1 = y - b by omega] at h3 h5
      rw [show x + ((n + 1 : Nat) : Int) = x + n + 1 by omega,
        show a + ((n + 1 : Nat) : Int) = a + n + 1 by omega]
      exact ⟨h3, h5⟩
  -- the posts to the west
  have left : ∀ n : Nat, (n : Int) < a →
      HasPost r s T.placed (x - 1 - n) (y - b) ∧ T.lam (x - n, y - b) = c.hz (a - n) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [show x - 1 - ((0 : Nat) : Int) = x - 1 by omega,
        show x - ((0 : Nat) : Int) = x by omega, show a - ((0 : Nat) : Int) = a by omega]
      exact ⟨hu2, hu3⟩
    | succ n ih =>
      intro hn
      obtain ⟨hpost, hl⟩ := ih (by omega)
      have h1 := T.lam_post_bottom hs hpost
      rw [show x - 1 - (n : Int) + 1 = x - n by omega, hl] at h1
      have h1' : T.lam (x - 1 - n, y - b) = c.hz (a - n - 1) := by
        rw [FP.eq_hz_neg h1.symm, FP.hz_add, show a - (n : Int) + -1 = a - n - 1 by omega]
      have h2 := T.lam_post_left hs hpost (y - b + 1) (by omega) (by omega)
      rw [h1', show y - b + 1 - (y - b) = 1 by omega] at h2
      have hpt : IsPoint D (x - 1 - n) (y - b + 1) := Or.inr (Or.inr (Or.inr (by
        rw [show y - b + 1 - 1 = y - b by omega]
        exact T.post_mem hpost (Int.le_refl _) (by omega))))
      obtain ⟨_, h4, h5, _, _⟩ := T.post_of_high hm hs hH hpt (b := 1) (by omega) (by omega)
        (hch (a - n - 1) (by omega) (by omega)).1 (hch (a - n - 1) (by omega) (by omega)).2 h2
      rw [show y - b + 1 - 1 = y - b by omega] at h4 h5
      rw [show x - 1 - ((n + 1 : Nat) : Int) = x - 1 - n - 1 by omega,
        show x - ((n + 1 : Nat) : Int) = x - 1 - n by omega,
        show a - ((n + 1 : Nat) : Int) = a - n - 1 by omega]
      exact ⟨h4, h5⟩
  have hposts : ∀ i : Int, 0 ≤ i → i < m → HasPost r s T.placed (x - a + i) (y - b) := by
    intro i hi0 hi1
    by_cases hia : a ≤ i
    · have := (right (i - a).toNat (by omega)).1
      rw [show x + (((i - a).toNat : Nat) : Int) = x - a + i by omega] at this
      exact this
    · have := (left (a - 1 - i).toNat (by omega)).1
      rw [show x - 1 - (((a - 1 - i).toNat : Nat) : Int) = x - a + i by omega] at this
      exact this
  refine ⟨hposts, ?_⟩
  have hp0 := hposts 0 (Int.le_refl _) (by omega)
  rw [show x - a + 0 = x - a by omega] at hp0
  have h1 := T.lam_post_bottom hs hp0
  have h2 := (left (a - 1).toNat (by omega)).2
  rw [show x - (((a - 1).toNat : Nat) : Int) = x - a + 1 by omega,
    show a - (((a - 1).toNat : Nat) : Int) = 1 by omega] at h2
  rw [h2] at h1
  rw [FP.eq_hz_neg h1.symm, FP.hz_add, show (1 : Int) + -1 = 0 by omega, FP.hz_zero]

/-- The labels on a row of consecutive posts, from the label of the lower left corner: the
point `(x, y)` has the label `c H^(x - x₀) V^(y - y₀)`. -/
theorem lam_posts (hs : 2 ≤ s) {x₀ x₁ y₀ : Int} (hx : x₀ < x₁)
    (hp : ∀ x, x₀ ≤ x → x < x₁ → HasPost r s T.placed x y₀) (x y : Int) (hx1 : x₀ ≤ x)
    (hx2 : x ≤ x₁) (hy1 : y₀ ≤ y) (hy2 : y ≤ y₀ + s) :
    T.lam (x, y) = ((T.lam (x₀, y₀)).hz (x - x₀)).vz (y - y₀) := by
  have hbot : ∀ x', x₀ ≤ x' → x' ≤ x₁ → T.lam (x', y₀) = (T.lam (x₀, y₀)).hz (x' - x₀) :=
    T.lam_hrun (x₁ := x₁) (fun x' h1 h2 => by
      obtain ⟨q, hq, e, hq1, hq2⟩ := hp x' h1 h2
      rw [← e]
      exact T.hedge_slab_bottom (by omega) hq hq1 hq2)
  by_cases hlt : x < x₁
  · rw [T.lam_post_left hs (hp x hx1 hlt) y hy1 hy2, hbot x hx1 hx2]
  · have h1 := T.lam_post_right hs (hp (x - 1) (by omega) (by omega)) y hy1 hy2
    rw [show x - 1 + 1 = x by omega] at h1
    rw [h1, hbot x hx1 hx2]

end LTiling

end Tiling.Rect2
