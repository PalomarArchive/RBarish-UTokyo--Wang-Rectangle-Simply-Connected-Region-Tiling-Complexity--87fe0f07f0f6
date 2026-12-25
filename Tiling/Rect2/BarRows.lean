module

public import Tiling.Rect2.BarPreferred
public import Tiling.Rect2.UnitSide
import Lean.Elab.Tactic.Omega

/-!
# A bar and a second rectangle: short rows, runs of piles, and replacing tiles

A row of `D` is *short* if it has `w m` cells with `1 ≤ w < r`.

* `short_row_no_slab`: if `gcd(m, r) = 1`, no slab of a tiling meets a short row. A walk along
  the row from west to east cuts it into the bars and the parts of slabs that meet it, so
  `w m = α m + β r`, where `β` counts the slabs; then `m` divides `β`, and `β ≥ m` would give
  `β r ≥ m r > w m`.
* `tileable_short_row`: hence `D` has a tiling exactly if `D` minus the short row has one.
* `tiling_replace`: replacing the tiles inside a rectangle that is a union of tiles by another
  tiling of the rectangle gives a tiling.
* `piles_hold`, `LTiling.pile_run_east`, `LTiling.pile_run_west`: runs of consecutive high piles.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-- **Short rows.** Let `gcd(m, r) = 1`. No slab of a tiling by bars `m × 1` and slabs `r × s`
meets a row of `w m` cells with `w < r`. -/
theorem short_row_no_slab {m r s : Nat} (hm : 1 ≤ m) (hs : 2 ≤ s) (hmr : Nat.Coprime m r)
    {D : Cell → Prop} {placed : List (Nat × Nat × Cell)}
    (h : IsRectTiling (barSizes m r s) D placed) {x y : Int} {w : Nat} (hw : w < r)
    (hrow : IsRow D x y (w * m)) :
    ∀ q, (r, s, q) ∈ placed → ∀ x', x ≤ x' → x' < x + ((w * m : Nat) : Int) →
      ¬ InRect r s q (x', y) := by
  obtain ⟨hin, hl, hr'⟩ := hrow
  have walk : ∀ n : Nat, ∀ x' : Int, x ≤ x' → x' + n = x + ((w * m : Nat) : Int) →
      (∀ t, t ∈ placed → ¬ (Covers t (x' - 1, y) ∧ Covers t (x', y))) →
      ∃ α β : Nat, n = α * m + β * r ∧
        (∀ q, (r, s, q) ∈ placed → ∀ x'', x' ≤ x'' → x'' < x' + n → InRect r s q (x'', y) →
          1 ≤ β) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x' hx' hn hsep
      by_cases hn0 : n = 0
      · exact ⟨0, 0, by rw [hn0, Nat.zero_mul, Nat.zero_mul], fun q _ x'' h1 h2 _ => by omega⟩
      · have hS : D (x', y) := by
          have := hin (x' - x).toNat (by omega)
          rwa [show x + (((x' - x).toNat : Nat) : Int) = x' by omega] at this
        obtain ⟨t, ht, hct⟩ := tiling_cover h hS
        have hsz := tiling_size h ht
        have hw' : (t.1 = m ∧ t.2.1 = 1) ∨ (t.1 = r ∧ t.2.1 = s) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsz
          rcases hsz with e | e
          · exact Or.inl ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
          · exact Or.inr ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
        have hct' := hct
        unfold Covers InRect at hct'
        have hpos : 0 < t.1 := by omega
        have hstart : t.2.2.1 = x' := by
          apply Classical.byContradiction
          intro hne
          apply hsep t ht
          refine ⟨?_, hct⟩
          unfold Covers InRect
          dsimp only
          omega
        have hle : t.1 ≤ n := by
          apply Classical.byContradiction
          intro hgt
          apply hr'
          exact tiling_mem h ht (c := (x + ((w * m : Nat) : Int), y))
            (by unfold Covers InRect; dsimp only; omega)
        obtain ⟨α, β, hab, hβ⟩ := ih (n - t.1) (by omega) (x' + t.1) (by omega) (by omega) (by
          intro t' ht' ⟨h1, h2⟩
          have e := tiling_eq_of_covers h ht ht' (c := (x' + t.1 - 1, y))
            (by unfold Covers InRect; dsimp only; omega) h1
          subst e
          unfold Covers InRect at h2
          dsimp only at h2
          omega)
        rcases hw' with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · refine ⟨α + 1, β, by rw [Nat.succ_mul]; omega, fun q hq x'' h1 h2 h3 => ?_⟩
          by_cases hx'' : x'' < x' + t.1
          · exfalso
            have e := tiling_eq_of_covers h ht hq (c := (x'', y))
              (by unfold Covers InRect; dsimp only; omega) h3
            have := congrArg (fun t => t.2.1) e
            dsimp only at this
            omega
          · exact hβ q hq x'' (by omega) (by omega) h3
        · exact ⟨α, β + 1, by rw [Nat.succ_mul]; omega, fun _ _ _ _ _ _ => by omega⟩
  obtain ⟨α, β, hab, hβ⟩ := walk (w * m) x (Int.le_refl _) rfl
    (fun t ht hc => hl (tiling_mem h ht hc.1))
  intro q hq x' h1 h2 h3
  have hβ1 := hβ q hq x' h1 h2 h3
  have hdvd : m ∣ β * r := ⟨w - α, by rw [Nat.mul_comm m, Nat.sub_mul]; omega⟩
  have hmβ : m ∣ β := Nat.Coprime.dvd_of_dvd_mul_right hmr hdvd
  have hβm : m ≤ β := Nat.le_of_dvd (by omega) hmβ
  have k1 : m * r ≤ β * r := Nat.mul_le_mul_right r hβm
  have k2 : w * m < r * m := Nat.mul_lt_mul_of_pos_right hw (by omega)
  rw [Nat.mul_comm r m] at k2
  omega

/-- Every tile of a tiling by bars and slabs is a bar or a slab. -/
theorem LTiling.bar_or_slab_of {m r s : Nat} {D : Cell → Prop}
    {placed : List (Nat × Nat × Cell)} (h : IsRectTiling (barSizes m r s) D placed)
    {t : Nat × Nat × Cell} (ht : t ∈ placed) : t = (m, 1, t.2.2) ∨ t = (r, s, t.2.2) := by
  have h := tiling_size h ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨t1, t2, t3⟩ := t
  rcases h with e | e
  · exact Or.inl (by cases e; rfl)
  · exact Or.inr (by cases e; rfl)

/-- The set of the cells of a row. -/
def rowSet (x y : Int) (ℓ : Nat) (c : Cell) : Prop := c.2 = y ∧ x ≤ c.1 ∧ c.1 < x + ℓ

/-- **Removing a short row.** If `gcd(m, r) = 1`, a set `D` with a row of `w m` cells, `w < r`,
has a tiling by bars `m × 1` and slabs `r × s` exactly if `D` minus the row has one. -/
theorem tileable_short_row {m r s : Nat} (hm : 1 ≤ m) (hs : 2 ≤ s) (hmr : Nat.Coprime m r)
    {D : Cell → Prop} {x y : Int} {w : Nat} (hw : w < r) (hrow : IsRow D x y (w * m)) :
    Tileable (barSizes m r s) D ↔
      Tileable (barSizes m r s) (fun c => D c ∧ ¬ rowSet x y (w * m) c) := by
  classical
  constructor
  · rintro ⟨placed, h⟩
    have hno := short_row_no_slab hm hs hmr h hw hrow
    refine ⟨_, tiling_diff h (fun t => decide (∃ x', x ≤ x' ∧ x' < x + ((w * m : Nat) : Int) ∧
      Covers t (x', y))) (fun c => ⟨fun hc => ?_, fun ⟨t, ht, hP, hct⟩ => ?_⟩)⟩
    · obtain ⟨h1, h2, h3⟩ := hc
      have hD : D c := by
        have := hrow.1 (c.1 - x).toNat (by omega)
        rwa [show (x + (((c.1 - x).toNat : Nat) : Int), y) = c by
          ext <;> dsimp only <;> omega] at this
      obtain ⟨t, ht, hct⟩ := tiling_cover h hD
      refine ⟨t, ht, decide_eq_true ⟨c.1, h2, h3, ?_⟩, hct⟩
      rw [show ((c.1, y) : Cell) = c by ext <;> dsimp only <;> omega]
      exact hct
    · obtain ⟨x', h1, h2, h3⟩ := of_decide_eq_true hP
      rcases LTiling.bar_or_slab_of h ht with e | e
      · rw [e] at h3 hct ht
        unfold Covers InRect at h3 hct
        dsimp only at h3 hct
        refine ⟨by omega, ?_, ?_⟩
        · apply Classical.byContradiction
          intro hlt
          exact hrow.2.1 (tiling_mem h ht (by unfold Covers InRect; dsimp only; omega))
        · apply Classical.byContradiction
          intro hlt
          exact hrow.2.2 (tiling_mem h ht (by unfold Covers InRect; dsimp only; omega))
      · rw [e] at h3 ht
        exact absurd h3 (hno _ ht x' h1 h2)
  · rintro ⟨placed, h⟩
    refine ⟨rowTiles y x (List.replicate w m) ++ placed, tiling_append ?_ h
      (fun c hc hc' => hc'.2 hc) (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)⟩
    · refine tiling_congr (rowTiles_tiling _ y _ (fun w' hw' => ?_) x) (fun c => ?_)
      · rw [List.eq_of_mem_replicate hw']; exact List.mem_cons_self
      · rw [sum_replicate_nat]
        unfold rowSet
        exact Iff.rfl
    · by_cases hr : rowSet x y (w * m) c
      · exact Or.inl hr
      · exact Or.inr ⟨hc, hr⟩
    · rcases hc with hc | hc
      · obtain ⟨h1, h2, h3⟩ := hc
        have := hrow.1 (c.1 - x).toNat (by omega)
        rwa [show (x + (((c.1 - x).toNat : Nat) : Int), y) = c by
          ext <;> dsimp only <;> omega] at this
      · exact hc.1

/-- **Replacing the tiles in a rectangle.** If a rectangle is a union of tiles of a tiling of
`D` and `new` is a tiling of the rectangle, some tiling of `D` contains all tiles of `new`. -/
theorem tiling_replace {sizes : List (Nat × Nat)} (hpos : ∀ z, z ∈ sizes → 0 < z.1 ∧ 0 < z.2)
    {D : Cell → Prop} {placed : List (Nat × Nat × Cell)} (h : IsRectTiling sizes D placed)
    {w h' : Nat} {p : Cell}
    (hold : ∀ c, InRect w h' p c → ∃ t, t ∈ placed ∧ Covers t c ∧ ∀ d, Covers t d → InRect w h' p d)
    {new : List (Nat × Nat × Cell)} (hnew : IsRectTiling sizes (InRect w h' p) new) :
    ∃ placed', IsRectTiling sizes D placed' ∧ ∀ t, t ∈ new → t ∈ placed' := by
  obtain ⟨hQ, _⟩ := union_old h hpos hold
  exact ⟨_, tiling_exchange h _ hQ hnew, fun t ht => List.mem_append_right _ ht⟩

/-- The bars of the piles of a run cover the rectangle of the run. -/
theorem piles_hold {m s : Nat} (hm : 1 ≤ m) {placed : List (Nat × Nat × Cell)} {a y₀ : Int}
    {k : Nat} (hp : ∀ t : Nat, t < k → HasPile m s placed (a + (m : Int) * t) y₀) {c : Cell}
    (h1 : a ≤ c.1) (h2 : c.1 < a + (m : Int) * k) (h3 : y₀ ≤ c.2) (h4 : c.2 < y₀ + s) :
    ∃ q, (m, 1, q) ∈ placed ∧ InRect m 1 q c ∧ a ≤ q.1 ∧ q.1 + m ≤ a + (m : Int) * k ∧
      q.2 = c.2 := by
  obtain ⟨t, ht, ht1, ht2⟩ := exists_div m hm k (c.1 - a) (by omega) (by omega)
  have hb := hp t ht (c.2 - y₀) (by omega) (by omega)
  have h0 : (0 : Int) ≤ (m : Int) * (t : Int) := Int.mul_nonneg (by omega) (by omega)
  have h5 : (m : Int) * ((t : Int) + 1) ≤ (m : Int) * (k : Int) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [Int.mul_add, Int.mul_one] at h5
  refine ⟨_, hb, ?_, ?_, ?_, ?_⟩
  · unfold InRect; dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega

/-- The product of two natural numbers, cast to the integers. -/
theorem cast_mul (a b : Nat) : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := Int.natCast_mul a b

theorem le_mul_self_of_one_le {m : Nat} (hm : 1 ≤ m) (t : Nat) : (t : Int) ≤ (m : Int) * t := by
  have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ m by omega) (show (0 : Int) ≤ t by omega)
  omega

namespace LTiling

variable {m r s : Nat} {D : Cell → Prop} (T : LTiling m r s D)

/-- **A run of high piles to the east.** Starting from a high pile at `(x₀, y₀)`, the tiling has
high piles at `(x₀ + m t, y₀)` for `t < k`, for some `k ≥ 1`, and no pile at `(x₀ + m k, y₀)`. -/
theorem pile_run_east (hm : 2 ≤ m) (hs : 2 ≤ s) {pts : List Cell} (hpts : PointList D pts)
    {K : Nat} {x₀ y₀ : Int} (hp : HighPile T K x₀ y₀) :
    ∃ k : Nat, 1 ≤ k ∧ (∀ t : Nat, t < k → HighPile T K (x₀ + (m : Int) * t) y₀) ∧
      ¬ HasPile m s T.placed (x₀ + (m : Int) * k) y₀ := by
  obtain ⟨k, hk, hk'⟩ := exists_first (fun t : Nat => HasPile m s T.placed (x₀ + (m : Int) * t) y₀)
    ⟨(absBound pts - x₀ + 1).toNat, fun h => by
      have := hpts.bound (T.bar_mem (h 0 (Int.le_refl _) (by omega)) (Int.le_refl _) (by omega))
      have := le_mul_self_of_one_le (m := m) (by omega) (absBound pts - x₀ + 1).toNat
      unfold InSq at *
      dsimp only at *
      omega⟩
  have hk1 : 1 ≤ k := by
    apply Classical.byContradiction
    intro h0
    apply hk
    rw [show k = 0 by omega, show x₀ + (m : Int) * ((0 : Nat) : Int) = x₀ by omega]
    exact hp.1
  have hlab : ∀ t : Nat, t < k → T.lam (x₀ + (m : Int) * t, y₀) = T.lam (x₀, y₀) := by
    intro t
    induction t with
    | zero => intro _; rw [show x₀ + (m : Int) * ((0 : Nat) : Int) = x₀ by omega]
    | succ t ih =>
      intro ht
      have h1 := T.lam_pile hm hs (hk' t (by omega)) (x₀ + (m : Int) * t + m) y₀
        (by omega) (by omega) (by omega) (by omega)
      rw [show x₀ + (m : Int) * t + m - (x₀ + (m : Int) * t) = m by omega, FP.hz_self,
        show y₀ - y₀ = 0 by omega, FP.vz_zero, ih (by omega)] at h1
      rw [show ((t + 1 : Nat) : Int) = (t : Int) + 1 by omega, Int.mul_add, Int.mul_one,
        ← Int.add_assoc]
      exact h1
  refine ⟨k, hk1, fun t ht => ⟨hk' t ht, ?_, ?_⟩, hk⟩
  · rw [hlab t ht]; exact hp.2.1
  · rw [hlab t ht]; exact hp.2.2

/-- **A run of high piles to the west.** Starting from a high pile at `(x₀, y₀)`, the tiling has
high piles at `(x₀ - m t, y₀)` for `t < k`, for some `k ≥ 1`, and no pile at `(x₀ - m k, y₀)`. -/
theorem pile_run_west (hm : 2 ≤ m) (hs : 2 ≤ s) {pts : List Cell} (hpts : PointList D pts)
    {K : Nat} {x₀ y₀ : Int} (hp : HighPile T K x₀ y₀) :
    ∃ k : Nat, 1 ≤ k ∧ (∀ t : Nat, t < k → HighPile T K (x₀ - (m : Int) * t) y₀) ∧
      ¬ HasPile m s T.placed (x₀ - (m : Int) * k) y₀ := by
  obtain ⟨k, hk, hk'⟩ := exists_first (fun t : Nat => HasPile m s T.placed (x₀ - (m : Int) * t) y₀)
    ⟨(x₀ + absBound pts + 1).toNat, fun h => by
      have := hpts.bound (T.bar_mem (h 0 (Int.le_refl _) (by omega)) (Int.le_refl _) (by omega))
      have := le_mul_self_of_one_le (m := m) (by omega) (x₀ + absBound pts + 1).toNat
      unfold InSq at *
      dsimp only at *
      omega⟩
  have hk1 : 1 ≤ k := by
    apply Classical.byContradiction
    intro h0
    apply hk
    rw [show k = 0 by omega, show x₀ - (m : Int) * ((0 : Nat) : Int) = x₀ by omega]
    exact hp.1
  have hlab : ∀ t : Nat, t < k → T.lam (x₀ - (m : Int) * t, y₀) = T.lam (x₀, y₀) := by
    intro t
    induction t with
    | zero => intro _; rw [show x₀ - (m : Int) * ((0 : Nat) : Int) = x₀ by omega]
    | succ t ih =>
      intro ht
      have e : x₀ - (m : Int) * ((t + 1 : Nat) : Int) = x₀ - (m : Int) * t - m := by
        rw [show ((t + 1 : Nat) : Int) = (t : Int) + 1 by omega, Int.mul_add, Int.mul_one]
        omega
      have hpl := hk' (t + 1) ht
      rw [e] at hpl ⊢
      have h1 := T.lam_pile hm hs hpl (x₀ - (m : Int) * t) y₀
        (by omega) (by omega) (by omega) (by omega)
      rw [show x₀ - (m : Int) * t - (x₀ - (m : Int) * t - m) = m by omega, FP.hz_self,
        show y₀ - y₀ = 0 by omega, FP.vz_zero, ih (by omega)] at h1
      exact h1.symm
  refine ⟨k, hk1, fun t ht => ⟨hk' t ht, ?_, ?_⟩, hk⟩
  · rw [hlab t ht]; exact hp.2.1
  · rw [hlab t ht]; exact hp.2.2

end LTiling

end Tiling.Rect2
