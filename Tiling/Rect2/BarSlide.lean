module

public import Tiling.Rect2.BarTurn
import Lean.Elab.Tactic.Omega

/-!
# A bar and a second rectangle: the slide, and the left side of a high pile

A *slide* replaces a pile at `(x₀, y₀)` and a slab at `(x₀ + m, y₀)` by a slab at `(x₀, y₀)`
and a pile at `(x₀ + r, y₀)`; both fill the rectangle of width `m + r` and height `s` at
`(x₀, y₀)`. If `c` is the label of `(x₀, y₀)`, the labels of the points `(x₀ + i, y₀ + j)` are
`c V^j H^i` for `i ≤ m` and `c H^i V^j` for `i ≥ m` before the slide (`slideOld`), and
`c H^i V^j` for `i ≤ r` and `c H^r V^j H^(i - r)` for `i ≥ r` after it (`slideNew`).

`LTiling.slide`: if `c` ends with `H`, the slide does not increase the weight or the number of
slabs; if the weight stays the same, the corner label `c H^r` of the pile in its new place ends
with `H` and has as many syllables as `c`. In a row of the rectangle the labels `c H^i V^j`
with `m < i < m + r` before and `0 < i < r` after the slide are the same elements; the other
points contribute `(m - 1)(|c| + 2) + |c| + 1` before and at most `(|d| + 1) + (m - 1)(|d| + 2)`
after the slide, where `d = c H^r` has at most as many syllables as `c`.

The file also proves the statements on the left side of a high pile that correspond to
`side_inner` and `side_boundary`: `side_inner_left` and `side_boundary_left`.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-- The labels in the rectangle of a pile at the origin followed by a slab, from the label `c`
of the lower left corner. -/
def slideOld {m s : Nat} (c : FP m s) (i j : Int) : FP m s :=
  if i ≤ m then (c.vz j).hz i else (c.hz i).vz j

/-- The labels in the rectangle of a slab at the origin followed by a pile, from the label `c`
of the lower left corner. -/
def slideNew {m s : Nat} (c : FP m s) (r : Nat) (i j : Int) : FP m s :=
  if i ≤ r then (c.hz i).vz j else ((c.hz r).vz j).hz (i - r)

theorem slideOld_le {m s : Nat} (c : FP m s) {i : Int} (h : i ≤ m) (j : Int) :
    slideOld c i j = (c.vz j).hz i := by
  unfold slideOld; rw [ite_eq_left h]

theorem slideOld_gt {m s : Nat} (c : FP m s) {i : Int} (h : ¬ i ≤ m) (j : Int) :
    slideOld c i j = (c.hz i).vz j := by
  unfold slideOld; rw [ite_eq_right h]

theorem slideNew_le {m s : Nat} (c : FP m s) (r : Nat) {i : Int} (h : i ≤ r) (j : Int) :
    slideNew c r i j = (c.hz i).vz j := by
  unfold slideNew; rw [ite_eq_left h]

theorem slideNew_gt {m s : Nat} (c : FP m s) (r : Nat) {i : Int} (h : ¬ i ≤ r) (j : Int) :
    slideNew c r i j = ((c.hz r).vz j).hz (i - r) := by
  unfold slideNew; rw [ite_eq_right h]

theorem slideOld_bottom {m s : Nat} (c : FP m s) (i : Int) : slideOld c i 0 = c.hz i := by
  unfold slideOld
  by_cases hi : i ≤ m
  · rw [ite_eq_left hi, FP.vz_zero]
  · rw [ite_eq_right hi, FP.vz_zero]

theorem slideOld_top {m s : Nat} (c : FP m s) (i : Int) : slideOld c i s = c.hz i := by
  unfold slideOld
  by_cases hi : i ≤ m
  · rw [ite_eq_left hi, FP.vz_self]
  · rw [ite_eq_right hi, FP.vz_self]

theorem slideNew_bottom {m s : Nat} (c : FP m s) (r : Nat) (i : Int) :
    slideNew c r i 0 = c.hz i := by
  unfold slideNew
  by_cases hi : i ≤ r
  · rw [ite_eq_left hi, FP.vz_zero]
  · rw [ite_eq_right hi, FP.vz_zero, FP.hz_add, show (r : Int) + (i - r) = i by omega]

theorem slideNew_top {m s : Nat} (c : FP m s) (r : Nat) (i : Int) :
    slideNew c r i s = c.hz i := by
  unfold slideNew
  by_cases hi : i ≤ r
  · rw [ite_eq_left hi, FP.vz_self]
  · rw [ite_eq_right hi, FP.vz_self, FP.hz_add, show (r : Int) + (i - r) = i by omega]

/-- A sum over a range in three parts. -/
theorem rsum_split3 (a b : Nat) (g : Nat → Nat) :
    rsum (a + 1 + b) g = rsum a g + g a + rsum b (fun i => g (a + 1 + i)) := by
  rw [rsum_add, rsum_succ]

/-- **The heights in one row of a slide.** -/
theorem slide_row {m s : Nat} (r : Nat) (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r) (c : FP m s)
    (hc : c.endsH) (J : Int) (hJ : 0 < J) (hJ' : J < s) :
    rsum (m + r - 1) (fun i => (slideNew c r (1 + (i : Int)) J).len) ≤
      rsum (m + r - 1) (fun i => (slideOld c (1 + (i : Int)) J).len) ∧
    ((c.hz r).len < c.len →
      rsum (m + r - 1) (fun i => (slideNew c r (1 + (i : Int)) J).len) <
        rsum (m + r - 1) (fun i => (slideOld c (1 + (i : Int)) J).len)) := by
  have hm0 : 0 < m := by omega
  have hs0 : 0 < s := by omega
  have hdJ : ¬ (s : Int) ∣ J := not_dvd_of_abs_lt (by omega) (by omega) hJ'
  have hcV : ¬ c.endsV := FP.not_endsV_of_endsH hc
  have hlenV : (c.vz J).len = c.len + 1 := FP.len_vz c hcV hs0 hdJ
  have hVH : ¬ (c.vz J).endsH := FP.not_endsH_of_endsV (FP.endsV_vz c hcV hs0 hdJ)
  have hd : (c.hz r).len ≤ c.len := (FP.len_hz_of_endsH c r hc).1
  -- the old row
  have o := rsum_split3 (m - 1) (r - 1) (fun i => (slideOld c (1 + (i : Int)) J).len)
  rw [show m - 1 + 1 + (r - 1) = m + r - 1 by omega] at o
  have a1 : rsum (m - 1) (fun i => (slideOld c (1 + (i : Int)) J).len) =
      rsum (m - 1) (fun _ => c.len + 2) := by
    apply rsum_congr
    intro i hi
    rw [slideOld_le c (i := 1 + (i : Int)) (by omega),
      FP.len_hz _ hVH hm0 (not_dvd_of_abs_lt (by omega) (by omega) (by omega)), hlenV]
  have a2 : (slideOld c (1 + ((m - 1 : Nat) : Int)) J).len = c.len + 1 := by
    rw [slideOld_le c (i := 1 + ((m - 1 : Nat) : Int)) (by omega),
      show 1 + ((m - 1 : Nat) : Int) = m by omega, FP.hz_self, hlenV]
  have a3 : rsum (r - 1) (fun i => (slideOld c (1 + ((m - 1 + 1 + i : Nat) : Int)) J).len) =
      rsum (r - 1) (fun i => ((c.hz (1 + (i : Int))).vz J).len) := by
    apply rsum_congr
    intro i hi
    rw [slideOld_gt c (i := 1 + ((m - 1 + 1 + i : Nat) : Int)) (by omega),
      FP.hz_congr c (a := 1 + ((m - 1 + 1 + i : Nat) : Int)) (b := 1 + (i : Int)) ⟨1, by omega⟩]
  -- the new row
  have n := rsum_split3 (r - 1) (m - 1) (fun i => (slideNew c r (1 + (i : Int)) J).len)
  rw [show r - 1 + 1 + (m - 1) = m + r - 1 by omega] at n
  have b1 : rsum (r - 1) (fun i => (slideNew c r (1 + (i : Int)) J).len) =
      rsum (r - 1) (fun i => ((c.hz (1 + (i : Int))).vz J).len) := by
    apply rsum_congr
    intro i hi
    rw [slideNew_le c r (i := 1 + (i : Int)) (by omega)]
  have b2 : (slideNew c r (1 + ((r - 1 : Nat) : Int)) J).len ≤ (c.hz r).len + 1 := by
    rw [slideNew_le c r (i := 1 + ((r - 1 : Nat) : Int)) (by omega),
      show 1 + ((r - 1 : Nat) : Int) = r by omega]
    exact FP.len_vz_le _ _
  have b3 : rsum (m - 1) (fun i => (slideNew c r (1 + ((r - 1 + 1 + i : Nat) : Int)) J).len) ≤
      rsum (m - 1) (fun _ => (c.hz r).len + 2) := by
    apply rsum_le
    intro i hi
    rw [slideNew_gt c r (i := 1 + ((r - 1 + 1 + i : Nat) : Int)) (by omega)]
    have e1 := FP.len_hz_le ((c.hz r).vz J) (1 + ((r - 1 + 1 + i : Nat) : Int) - r)
    have e2 := FP.len_vz_le (c.hz r) J
    omega
  rw [rsum_const] at a1 b3
  have hmul : (m - 1) * ((c.hz r).len + 2) ≤ (m - 1) * (c.len + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  constructor
  · omega
  · intro hlt
    omega

/-- **The slide.** Let a labeled tiling have a pile at `(x₀, y₀)` and a slab at
`(x₀ + m, y₀)`, and let the label `c` of `(x₀, y₀)` end with `H`. Exchanging them for a slab at
`(x₀, y₀)` and a pile at `(x₀ + r, y₀)` gives a labeled tiling of the same set with at most the
same weight and number of slabs and the same labels at all points that are not inner points;
the new pile has the corner label `c H^r`, and if the weight does not change, `c H^r` ends with
`H` and has as many syllables as `c`. -/
theorem LTiling.slide {m r s : Nat} {D : Cell → Prop} (T : LTiling m r s D) (hm : 2 ≤ m)
    (hs : 2 ≤ s) (hr : 1 ≤ r) {pts : List Cell} (hpts : pts.Nodup)
    (hall : ∀ x y, IsPoint D x y → (x, y) ∈ pts) {x₀ y₀ : Int}
    (hpile : HasPile m s T.placed x₀ y₀) (hslab : (r, s, (x₀ + m, y₀)) ∈ T.placed)
    (hc : (T.lam (x₀, y₀)).endsH) :
    ∃ T' : LTiling m r s D, weight T'.lam pts ≤ weight T.lam pts ∧
      nslabs s T'.placed ≤ nslabs s T.placed ∧
      HasPile m s T'.placed (x₀ + r) y₀ ∧ T'.lam (x₀ + r, y₀) = (T.lam (x₀, y₀)).hz r ∧
      (weight T'.lam pts = weight T.lam pts →
        ((T.lam (x₀, y₀)).hz r).len = (T.lam (x₀, y₀)).len ∧ ((T.lam (x₀, y₀)).hz r).endsH) ∧
      (∀ x y, ¬ IsInner D x y → T'.lam (x, y) = T.lam (x, y)) := by
  have hm0 : 0 < m := by omega
  have hs0 : 0 < s := by omega
  generalize hcdef : T.lam (x₀, y₀) = c at hc ⊢
  -- the old labels
  have hpl := T.lam_pile hm hs hpile
  rw [hcdef] at hpl
  have hposts : ∀ x, x₀ + m ≤ x → x < x₀ + m + r → HasPost r s T.placed x y₀ :=
    fun x h1 h2 => ⟨_, hslab, rfl, h1, h2⟩
  have hsl := T.lam_posts hs (x₀ := x₀ + m) (x₁ := x₀ + m + r) (y₀ := y₀) (by omega) hposts
  have hcm : T.lam (x₀ + m, y₀) = c := by
    rw [hpl (x₀ + m) y₀ (by omega) (by omega) (by omega) (by omega),
      show y₀ - y₀ = 0 by omega, FP.vz_zero, show x₀ + (m : Int) - x₀ = m by omega, FP.hz_self]
  rw [hcm] at hsl
  have hold_lab : ∀ i j : Int, 0 ≤ i → i ≤ (m : Int) + r → 0 ≤ j → j ≤ s →
      T.lam (x₀ + i, y₀ + j) = slideOld c i j := by
    intro i j h1 h2 h3 h4
    by_cases hi : i ≤ m
    · rw [slideOld_le c hi, hpl (x₀ + i) (y₀ + j) (by omega) (by omega) (by omega) (by omega),
        show x₀ + i - x₀ = i by omega, show y₀ + j - y₀ = j by omega]
    · rw [slideOld_gt c hi, hsl (x₀ + i) (y₀ + j) (by omega) (by omega) (by omega) (by omega),
        show y₀ + j - y₀ = j by omega,
        FP.hz_congr c (a := x₀ + i - (x₀ + m)) (b := i) ⟨-1, by omega⟩]
  -- the rectangle is a union of tiles
  have hold : ∀ d, InRect (m + r) s (x₀, y₀) d →
      ∃ t, t ∈ T.placed ∧ Covers t d ∧ ∀ e, Covers t e → InRect (m + r) s (x₀, y₀) e := by
    intro d hd
    unfold InRect at hd
    dsimp only at hd
    by_cases hx : d.1 < x₀ + m
    · have hb := hpile (d.2 - y₀) (by omega) (by omega)
      refine ⟨_, hb, ?_, fun e he => ?_⟩
      · unfold Covers InRect; dsimp only; omega
      · unfold Covers InRect at he; unfold InRect; dsimp only at he ⊢; omega
    · refine ⟨_, hslab, ?_, fun e he => ?_⟩
      · unfold Covers InRect; dsimp only; omega
      · unfold Covers InRect at he; unfold InRect; dsimp only at he ⊢; omega
  have hQD : ∀ d, InRect (m + r) s (x₀, y₀) d → D d := by
    intro d hd
    obtain ⟨t, ht, hdt, _⟩ := hold d hd
    exact tiling_mem T.tiling ht hdt
  -- the new tiles
  have hnew : IsRectTiling (barSizes m r s) (InRect (m + r) s (x₀, y₀))
      ((r, s, (x₀, y₀)) :: pileTiles m s (x₀ + r) y₀) := by
    refine tiling_cons (pileTiles_tiling m s List.mem_cons_self (x₀ + r) y₀)
      (List.mem_cons_of_mem _ List.mem_cons_self) ?_ ?_
    · intro d h1 h2
      unfold Covers InRect at h1
      unfold InRect at h2
      dsimp only at h1 h2
      omega
    · intro d
      unfold Covers InRect
      dsimp only
      omega
  obtain ⟨T', hT'1, hT'2⟩ := T.exchange hm hs hr hold hnew (slideNew c r)
    (by
      intro i j h1 h2 h3 h4 hper
      rw [hold_lab i j h1 (by omega) h3 h4]
      rcases hper with e | e | e | e
      · subst e
        rw [slideOld_le c (i := 0) (by omega), slideNew_le c r (i := 0) (by omega),
          FP.hz_zero, FP.hz_zero]
      · rw [slideOld_gt c (i := i) (by omega), slideNew_gt c r (i := i) (by omega),
          show i - r = m by omega, FP.hz_self,
          FP.hz_congr c (a := i) (b := r) ⟨1, by omega⟩]
      · subst e
        rw [slideOld_bottom, slideNew_bottom]
      · subst e
        rw [slideOld_top, slideNew_top])
    (by
      intro i j h1 h2 h3 h4 hno
      by_cases hir : i < r
      · rw [slideNew_le c r (i := i + 1) (by omega), slideNew_le c r (i := i) (by omega)]
        by_cases hj : 0 < j ∧ j < s
        · exact absurd ⟨(x₀, y₀), List.mem_cons_self, by unfold InRect; dsimp only; omega,
            by unfold InRect; dsimp only; omega⟩ hno
        · rcases (show j = 0 ∨ j = s by omega) with e | e
          · rw [e, FP.vz_zero, FP.vz_zero, FP.hz_add]
          · rw [e, FP.vz_self, FP.vz_self, FP.hz_add]
      · rw [slideNew_gt c r (i := i + 1) (by omega)]
        by_cases hir' : i = r
        · subst hir'
          rw [slideNew_le c r (i := (r : Int)) (Int.le_refl _),
            show (r : Int) + 1 - r = 1 by omega]
        · rw [slideNew_gt c r (i := i) (by omega), FP.hz_add,
            show i - r + 1 = i + 1 - r by omega])
    (by
      intro i j h1 h2 h3 h4 hno
      by_cases hir : i ≤ r
      · rw [slideNew_le c r hir, slideNew_le c r hir, FP.vz_add]
      · by_cases him : i < r + m
        · exfalso
          apply hno
          refine ⟨(x₀ + r, y₀ + j),
            List.mem_cons_of_mem _ (mem_pileTiles m s (x₀ + r) y₀ j h3 h4), ?_, ?_⟩
          · unfold InRect; dsimp only; omega
          · unfold InRect; dsimp only; omega
        · rw [slideNew_gt c r hir, slideNew_gt c r hir, show i - r = m by omega, FP.hz_self,
            FP.hz_self, FP.vz_add])
  -- the weight
  have key := weight_exchange T.lam T'.lam hpts hall hQD (slideOld c) (slideNew c r)
    (fun x y h1 h2 h3 h4 => by
      refine ⟨?_, ?_⟩
      · have := hold_lab (x - x₀) (y - y₀) (by omega) (by omega) (by omega) (by omega)
        rw [show x₀ + (x - x₀) = x by omega, show y₀ + (y - y₀) = y by omega] at this
        exact this
      · rw [hT'2 x y, ite_eq_left ⟨h1, h2, h3, h4⟩])
    (fun x y hn => by rw [hT'2 x y, ite_eq_right hn])
  have hrow := fun (j : Nat) (_ : j < s - 1) =>
    slide_row r hm hs hr c hc (1 + (j : Int)) (by omega) (by omega)
  have hsum : rsum (s - 1) (fun j => rsum (m + r - 1)
        (fun i => (slideNew c r (1 + (i : Int)) (1 + (j : Int))).len)) ≤
      rsum (s - 1) (fun j => rsum (m + r - 1)
        (fun i => (slideOld c (1 + (i : Int)) (1 + (j : Int))).len)) :=
    rsum_le (fun j hj => (hrow j hj).1)
  have hlab0 : T'.lam (x₀ + r, y₀) = c.hz r := by
    rw [hT'2, ite_eq_right (by omega)]
    have := hold_lab r 0 (by omega) (by omega) (Int.le_refl _) (by omega)
    rw [show y₀ + 0 = y₀ by omega] at this
    rw [this]
    by_cases hi : (r : Int) ≤ m
    · rw [slideOld_le c hi, FP.vz_zero]
    · rw [slideOld_gt c hi, FP.vz_zero]
  refine ⟨T', by omega, ?_, ?_, hlab0, ?_, ?_⟩
  · -- the number of slabs
    have hk := nslabs_exchange s T.placed ((r, s, (x₀, y₀)) :: pileTiles m s (x₀ + r) y₀)
      (fun t => decide (InRect (m + r) s (x₀, y₀) t.2.2))
    rw [← hT'1] at hk
    have h1 : nslabs s ((r, s, (x₀, y₀)) :: pileTiles m s (x₀ + r) y₀) = 1 := by
      unfold nslabs
      rw [lsum_cons, ite_eq_left rfl]
      have := nslabs_eq_zero (s := s) (l := pileTiles m s (x₀ + r) y₀)
        (fun t ht => by rw [pileTiles_height ht]; omega)
      unfold nslabs at this
      omega
    have h2 : 1 ≤ nslabs s (T.placed.filter
        (fun t => decide (InRect (m + r) s (x₀, y₀) t.2.2))) := by
      refine nslabs_pos (t := (r, s, (x₀ + m, y₀))) (List.mem_filter.mpr ⟨hslab, ?_⟩) rfl
      apply decide_eq_true
      unfold InRect
      dsimp only
      omega
    omega
  · intro j hj0 hj1
    rw [hT'1]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (mem_pileTiles m s (x₀ + r) y₀ j hj0 hj1))
  · intro hw
    have hd := (FP.len_hz_of_endsH c r hc)
    have heq : (c.hz r).len = c.len := by
      apply Classical.byContradiction
      intro hne
      have hlt := rsum_lt (n := s - 1) (fun j hj => (hrow j hj).1) (i₀ := 0) (by omega)
        ((hrow 0 (by omega)).2 (by omega))
      omega
    exact ⟨heq, hd.2 heq⟩
  · intro x y hni
    rw [hT'2 x y, ite_eq_right (fun hin => hni (inner_of_inside hQD hin))]

namespace LTiling

variable {m r s : Nat} {D : Cell → Prop} (T : LTiling m r s D)

/-- The labels on the left side of the box of a pile. -/
theorem lam_pile_left (hm : 2 ≤ m) (hs : 2 ≤ s) {x₀ y₀ : Int} (hp : HasPile m s T.placed x₀ y₀)
    (j : Int) (hj : 0 ≤ j) (hj' : j ≤ s) :
    T.lam (x₀, y₀ + j) = (T.lam (x₀, y₀)).vz j := by
  rw [T.lam_pile hm hs hp x₀ (y₀ + j) (Int.le_refl _) (by omega) (by omega) (by omega),
    show x₀ - x₀ = 0 by omega, FP.hz_zero, show y₀ + j - y₀ = j by omega]

/-- `g H^(-1) = g H^(m - 1)`. -/
theorem hz_neg_one {m s : Nat} (g : FP m s) : g.hz (-1) = g.hz ((m : Int) - 1) :=
  FP.hz_congr g ⟨-1, by omega⟩

/-- **The left side of a high pile, at an inner point.** If a point `(x₀, y₀ + j)` with
`0 < j < s` on the left side of the box of a high pile at `(x₀, y₀)` is an inner point, the
tiling has a high pile at `(x₀ - m, y₀)` or a slab at `(x₀ - r, y₀)`. -/
theorem side_inner_left (hm : 2 ≤ m) (hs : 2 ≤ s) {M K : Nat} (hH : Heights T M K)
    {x₀ y₀ : Int} (hp : HighPile T K x₀ y₀) {j : Int} (hj : 0 < j) (hj' : j < s)
    (hin : IsInner D x₀ (y₀ + j)) :
    HighPile T K (x₀ - m) y₀ ∨ (r, s, (x₀ - r, y₀)) ∈ T.placed := by
  have hm0 : 0 < m := by omega
  have hs0 : 0 < s := by omega
  obtain ⟨hpile, hc, hlen⟩ := hp
  have hcv : ∀ t : Int, 0 < t → t < s →
      ¬ ((T.lam (x₀, y₀)).vz t).endsH ∧ ((T.lam (x₀, y₀)).vz t).len + 1 = K := by
    intro t h1 h2
    have hd : ¬ (s : Int) ∣ t := not_dvd_of_abs_lt (by omega) (by omega) h2
    exact ⟨FP.not_endsH_of_endsV (FP.endsV_vz _ hc hs0 hd), by rw [FP.len_vz _ hc hs0 hd]; omega⟩
  -- the label of a point to the west of the left side
  have hwest : ∀ y, y₀ < y → y < y₀ + s → HEdge D r s T.placed (x₀ - 1) y →
      T.lam (x₀ - 1, y) = ((T.lam (x₀, y₀)).vz (y - y₀)).hz ((m : Int) - 1) := by
    intro y h1 h2 hh
    have e1 := T.hrule _ _ hh
    have e2 := T.lam_pile_left hm hs hpile (y - y₀) (by omega) (by omega)
    rw [show y₀ + (y - y₀) = y by omega] at e2
    rw [show x₀ - 1 + 1 = x₀ by omega, e2] at e1
    rw [FP.eq_hz_neg e1.symm, hz_neg_one]
  obtain ⟨c1, c2, c3, c4⟩ := hin
  by_cases hh : HEdge D r s T.placed (x₀ - 1) (y₀ + j)
  · -- the west edge is an edge of the tiling: a pile
    left
    have h2 := hwest (y₀ + j) (by omega) (by omega) hh
    rw [show y₀ + j - y₀ = j by omega] at h2
    obtain ⟨h3, h4⟩ := T.pile_of_high hm hs hH (Or.inl c2) (a := (m : Int) - 1) (b := j)
      (by omega) (by omega) hj hj' hc hlen h2
    rw [show x₀ - 1 - ((m : Int) - 1) = x₀ - m by omega, show y₀ + j - j = y₀ by omega] at h3 h4
    exact ⟨h3, by rw [h4]; exact hc, by rw [h4]; exact hlen⟩
  · -- the west edge lies inside a post
    right
    obtain ⟨q, hq, hq1, hq2⟩ := T.slab_of_not_hedge hh (Or.inl c2)
    have hqy : q.2 ≤ y₀ + j - 1 ∧ y₀ + j < q.2 + s := by
      unfold InRect at hq1 hq2; dsimp only at hq1 hq2; omega
    have hqx : q.1 ≤ x₀ - 1 ∧ x₀ - 1 < q.1 + r := by
      unfold InRect at hq1; dsimp only at hq1; omega
    have hpost : HasPost r s T.placed (x₀ - 1) q.2 := ⟨q, hq, rfl, hqx.1, hqx.2⟩
    have key : q.2 = y₀ := by
      apply Classical.byContradiction
      intro hne
      by_cases hgt : y₀ < q.2
      · -- the lower left corner of the post
        have h1 := hwest q.2 hgt (by omega) (T.hedge_slab_bottom hs0 hq (by omega) (by omega))
        obtain ⟨_, _, _, h3, _⟩ := T.bar_of_high hm hs hH (Or.inl (T.post_mem hpost
          (Int.le_refl _) (by omega))) (a := (m : Int) - 1) (by omega) (by omega)
          (hcv (q.2 - y₀) (by omega) (by omega)).1 (hcv (q.2 - y₀) (by omega) (by omega)).2 h1
        exact h3 (T.vedge_east hs hq (by unfold InRect; dsimp only; omega))
      · -- the upper left corner of the post
        have h1 := hwest (q.2 + s) (by omega) (by omega)
          (T.hedge_slab_top hs0 hq (by omega) (by omega))
        obtain ⟨_, _, _, _, h4⟩ := T.bar_of_high hm hs hH (Or.inr (Or.inr (Or.inr
          (T.post_mem hpost (by omega) (by omega))))) (a := (m : Int) - 1) (by omega) (by omega)
          (hcv (q.2 + s - y₀) (by omega) (by omega)).1
          (hcv (q.2 + s - y₀) (by omega) (by omega)).2 h1
        exact h4 (T.vedge_east hs hq (by unfold InRect; dsimp only; omega))
    have keyx : q.1 = x₀ - r := by
      apply Classical.byContradiction
      intro hne
      have hb := hpile 0 (Int.le_refl _) (by omega)
      exact T.bar_ne_slab hs hb hq (c := (x₀, y₀))
        (by unfold InRect; dsimp only; omega) (by unfold InRect; dsimp only; omega)
    have : q = (x₀ - r, y₀) := Prod.ext keyx key
    rw [← this]
    exact hq

/-- **The left side of a high pile, at a boundary point.** If a point `(x₀, y₀ + j)` with
`0 < j < s` on the left side of the box of a high pile at `(x₀, y₀)` is not an inner point,
then `K = M + 1`, and none of the cells `(x₀ - 1, y₀ + t)` with `0 ≤ t < s` belongs to the
set. -/
theorem side_boundary_left (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r) {M K : Nat}
    (hH : Heights T M K) {x₀ y₀ : Int} (hp : HighPile T K x₀ y₀) {j : Int} (hj : 0 < j)
    (hj' : j < s) (hbd : ¬ IsInner D x₀ (y₀ + j)) :
    K = M + 1 ∧ ∀ t : Int, 0 ≤ t → t < s → ¬ D (x₀ - 1, y₀ + t) := by
  have hm0 : 0 < m := by omega
  have hs0 : 0 < s := by omega
  have hpile := hp.1
  have hc := hp.2.1
  have hlen := hp.2.2
  have hm1 : ¬ (m : Int) ∣ -1 := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
  have hE : ∀ t : Int, 0 ≤ t → t < s → D (x₀, y₀ + t) := fun t h1 h2 =>
    T.bar_mem (hpile t h1 h2) (Int.le_refl _) (by omega)
  have step1 : ∀ j' : Int, 0 < j' → j' < s → ¬ IsInner D x₀ (y₀ + j') →
      K = M + 1 ∧ ¬ D (x₀ - 1, y₀ + j') ∧ ¬ D (x₀ - 1, y₀ + j' - 1) := by
    intro j' h1 h2 hni
    have hd : ¬ (s : Int) ∣ j' := not_dvd_of_abs_lt (by omega) (by omega) h2
    have hl := T.lam_pile_left hm hs hpile j' (by omega) (by omega)
    have hlen' : (T.lam (x₀, y₀ + j')).len + 1 = K := by
      rw [hl, FP.len_vz _ hc hs0 hd]; omega
    have hNE : D (x₀, y₀ + j') := hE j' (by omega) h2
    have hSE : D (x₀, y₀ + j' - 1) := by
      have := hE (j' - 1) (by omega) (by omega)
      rw [show y₀ + (j' - 1) = y₀ + j' - 1 by omega] at this
      exact this
    have hK : K = M + 1 := by
      have := hH.bdry x₀ (y₀ + j') ⟨Or.inl hNE, hni⟩
      have := hH.lt
      omega
    have hboth : ∀ (A B : Prop), (A = D (x₀ - 1, y₀ + j')) → (B = D (x₀ - 1, y₀ + j' - 1)) →
        (A ∨ B) → (¬ A ∨ ¬ B) → False := by
      intro A B eA eB hor hnot
      subst eA eB
      have hh : HEdge D r s T.placed (x₀ - 1) (y₀ + j') := by
        refine ⟨hor, fun ⟨q, hq, h1', h2'⟩ => ?_⟩
        rcases hnot with hn | hn
        · exact hn (tiling_mem T.tiling hq h1')
        · exact hn (tiling_mem T.tiling hq h2')
      have h3 := T.hrule _ _ hh
      rw [show x₀ - 1 + 1 = x₀ by omega, hl] at h3
      have h4 : T.lam (x₀ - 1, y₀ + j') = ((T.lam (x₀, y₀)).vz j').hz (-1) :=
        FP.eq_hz_neg h3.symm
      have hbp : IsBoundaryPoint D (x₀ - 1) (y₀ + j') := by
        constructor
        · rcases hor with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr h))
        · rintro ⟨i1, _, _, i4⟩
          rcases hnot with hn | hn
          · exact hn i1
          · exact hn i4
      have h5 := hH.bdry _ _ hbp
      rw [h4, FP.len_hz _ (FP.not_endsH_of_endsV (FP.endsV_vz _ hc hs0 hd)) hm0 hm1,
        FP.len_vz _ hc hs0 hd] at h5
      omega
    have hA : ¬ D (x₀ - 1, y₀ + j') := by
      intro hA
      by_cases hB : D (x₀ - 1, y₀ + j' - 1)
      · exact hni ⟨hNE, hA, hB, hSE⟩
      · exact hboth _ _ rfl rfl (Or.inl hA) (Or.inr hB)
    have hB : ¬ D (x₀ - 1, y₀ + j' - 1) := by
      intro hB
      exact hboth _ _ rfl rfl (Or.inr hB) (Or.inl hA)
    exact ⟨hK, hA, hB⟩
  obtain ⟨hK, hA, _⟩ := step1 j hj hj' hbd
  have step2 : ∀ j' : Int, 0 < j' → j' < s → ¬ IsInner D x₀ (y₀ + j') := by
    intro j' h1 h2 hin
    rcases T.side_inner_left hm hs hH hp h1 h2 hin with h | h
    · exact hA (T.bar_mem (x := x₀ - 1) (h.1 j (by omega) hj') (by omega) (by omega))
    · exact hA (tiling_mem T.tiling h (by unfold Covers InRect; dsimp only; omega))
  refine ⟨hK, fun t ht0 ht1 => ?_⟩
  by_cases ht : t = 0
  · have := (step1 1 (by omega) (by omega) (step2 1 (by omega) (by omega))).2.2
    rw [show y₀ + 1 - 1 = y₀ + t by omega] at this
    exact this
  · exact (step1 t (by omega) ht1 (step2 t (by omega) ht1)).2.1

end LTiling

end Tiling.Rect2
