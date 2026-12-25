module

public import Tiling.Rect2.ExtAnchor
import Lean.Elab.Tactic.Omega

/-!
# Turn words

At a turn of a stair between a run with left end `A` (the *left run*) and a run with left end
`A' = A + Δ`, `Δ = m k`, `1 ≤ k < r` (the *right run*), let `t` and `u` be the selected column
indices of the two runs and `q = A + r (t + 1) - 1`, `q' = A' + r (u + 1) - 1` the selected cell
columns. Use the row of cells on the side of the line occupied by the left run; it belongs to `D`
throughout `[A, A' + W)`, and in it the proposed columns `t + 1, …, m - 1` of the left run are
actual tiles `T`.

The *turn word* goes from `q` to `q'`: a possible partial tile `T` straddling the line at `q`, the
walls crossed by horizontal travel from `q` to `q'`, and a possible partial tile `T` straddling the
line at `q'`; every letter has a position (a wall, or the right side of the partial tile) whose
color is the color of the letter. `GTiling.turn_word` says that no letter of the color of `A`
comes before a letter of the color of `A'`.

If two such letters had positions `x₁` and `x₂` (`pair_east`, `pair_west`):

* going east, `x₁ = A + i r` with `i ≥ t + 1` and `x₂ = A' + h r` with `h ≤ u + 1`, and
  `x₂ - x₁ = m α + r β` with `α ≡ k (mod r)`; then `i ≤ h`, and `z = A + h r` and `x₂ = z + Δ`
  are walls that enclose a whole tile `T` (an actual column of the left run if `h < m`, the
  partial tile at `q'` if `h = m`); but walls at distance `m k` with `k < r` enclose no tile `T`;
* going west, `x₁ - x₂ = m α + r β` with `α ≡ -k (mod r)`, so `x₁ - x₂ ≥ W - Δ`, while
  `x₁ - x₂ ≤ q - q' < W - Δ`.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling FP

/-- Two integers with the same remainder modulo `r` at distance less than `r` are equal. -/
theorem eq_of_emod_eq {r : Nat} {x y : Int} (h : x % (r : Int) = y % r) (h1 : y ≤ x)
    (h2 : x < y + r) : x = y := by
  apply Classical.byContradiction
  intro hne
  exact not_dvd_of_abs_lt (p := r) (d := x - y) (by omega) (by omega) (by omega)
    (Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h))

/-- The left ends of consecutive runs have different colors. -/
theorem colors_ne {m r : Nat} (hcop : Nat.Coprime m r) {A A' : Int} (hmA : (m : Int) ∣ A' - A)
    (h1 : A < A') (h2 : A' < A + m * r) : A % (r : Int) ≠ A' % r := by
  intro hc
  obtain ⟨j, hj⟩ := hmA
  have hm0 : (0 : Int) < m := by
    apply Classical.byContradiction
    intro h0
    have h00 : (m : Int) = 0 := by omega
    rw [h00, Int.zero_mul] at hj
    omega
  have hj0 : 0 < j := by
    apply Classical.byContradiction
    intro h0
    have := Int.mul_le_mul_of_nonneg_left (show j ≤ 0 by omega) (show (0 : Int) ≤ m by omega)
    omega
  have hjr : j < r := by
    apply Classical.byContradiction
    intro h0
    have := Int.mul_le_mul_of_nonneg_left (show (r : Int) ≤ j by omega) (show (0 : Int) ≤ m by
      omega)
    omega
  have hd : (r : Int) ∣ (m : Int) * j := by
    rw [← hj]
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hc.symm)
  exact not_dvd_of_abs_lt (p := r) (d := j) (by omega) (by omega) hjr (dvd_of_coprime_mul hcop hd)

/-- Walls at distance `m j - r` with `j < r` are impossible: `m j - r = m α + r β` has no
solution. -/
theorem no_T_gap {m r : Nat} (hcop : Nat.Coprime m r) (hm : 0 < m) (hr : 0 < r) {j : Int}
    (hjr : j < r) {α β : Nat} (h : (m : Int) * j - r = m * α + r * β) : False := by
  have e1 : (m : Int) * (j - α) = r * (β + 1) := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_one]; omega
  have h4 := dvd_of_coprime_mul hcop ⟨(β + 1 : Int), e1⟩
  have h5 : (0 : Int) < r * (β + 1) := Int.mul_pos (by omega) (by omega)
  have h6 : 0 < j - α := by
    apply Classical.byContradiction
    intro h0
    have := Int.mul_le_mul_of_nonneg_left (show j - α ≤ 0 by omega) (show (0 : Int) ≤ m by omega)
    rw [Int.mul_zero] at this
    omega
  have := Int.le_of_dvd h6 h4
  omega

variable {m n r s : Nat} {D : Cell → Prop}

namespace GTiling

variable (T : GTiling m n r s D)

theorem nocross_left' {w h : Nat} {a b y' e : Int} (ht : (w, h, (a, b)) ∈ T.placed)
    (he : a = e) (hc : Covers (w, h, (a, b)) (e, y')) : NoCross T.placed e y' := by
  subst he; exact T.nocross_left ht hc

theorem nocross_right' {w h : Nat} {a b y' e : Int} (ht : (w, h, (a, b)) ∈ T.placed)
    (he : a + w = e) (hc : Covers (w, h, (a, b)) (e - 1, y')) : NoCross T.placed e y' := by
  subst he; exact T.nocross_right ht hc

/-- The positions of two letters of the colors of `A` and `A'`, in this order, going east. -/
theorem pair_east (hcop : Nat.Coprime m r) (hm : 0 < m) (hr : 0 < r) {A A' q q' y' : Int}
    {t u : Nat} (hAA : A < A') (hmA : (m : Int) ∣ A' - A) (hW : A' < A + m * r) (hu : u < m)
    (hq : q = A + r * (t + 1) - 1) (hq' : q' = A' + r * (u + 1) - 1)
    (hrow : ∀ x, A ≤ x → x < A' + m * r → D (x, y'))
    (hgen : ∀ i : Nat, t < i → i < m →
      ∃ b, (r, s, (A + r * i, b)) ∈ T.placed ∧ b ≤ y' ∧ y' < b + s)
    {x₁ x₂ : Int} (h12 : x₁ ≤ x₂) (hc1 : x₁ % (r : Int) = A % r) (hc2 : x₂ % (r : Int) = A' % r)
    (hx1 : q + 1 ≤ x₁) (hx2 : x₂ ≤ q' + 1) (hn1 : NoCross T.placed x₁ y')
    (hn2 : NoCross T.placed x₂ y')
    (hT2 : x₂ = q' + 1 → ∃ b, (r, s, (x₂ - r, b)) ∈ T.placed ∧ b ≤ y' ∧ y' < b + s) : False := by
  have hcA := colors_ne hcop hmA hAA hW
  obtain ⟨j, hj⟩ := hmA
  have hj0 : 0 < j := by
    apply Classical.byContradiction
    intro h0
    have := Int.mul_le_mul_of_nonneg_left (show j ≤ 0 by omega) (show (0 : Int) ≤ m by omega)
    omega
  have hjr : j < r := by
    apply Classical.byContradiction
    intro h0
    have := Int.mul_le_mul_of_nonneg_left (show (r : Int) ≤ j by omega) (show (0 : Int) ≤ m by
      omega)
    omega
  have hne : x₁ ≠ x₂ := by
    intro e
    rw [e, hc2] at hc1
    exact hcA hc1.symm
  obtain ⟨i, hi⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hc1)
  obtain ⟨h, hh⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hc2)
  rw [Int.mul_add, Int.mul_one] at hq hq'
  have hru : (r : Int) * u ≤ r * (m - 1) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hrm : (r : Int) * (m - 1) = r * m - r := by rw [Int.mul_sub, Int.mul_one]
  have hmr' : (r : Int) * m = m * r := Int.mul_comm _ _
  have hrt0 : (0 : Int) ≤ r * t := Int.mul_nonneg (by omega) (by omega)
  have hru0 : (0 : Int) ≤ r * u := Int.mul_nonneg (by omega) (by omega)
  -- `i ≥ t + 1` and `h ≤ u + 1`
  have hit : (t : Int) + 1 ≤ i := by
    apply Int.le_of_mul_le_mul_left (a := (r : Int)) _ (by omega)
    rw [Int.mul_add, Int.mul_one]; omega
  have hhu : h ≤ (u : Int) + 1 := by
    apply Int.le_of_mul_le_mul_left (a := (r : Int)) _ (by omega)
    rw [Int.mul_add, Int.mul_one]; omega
  -- the row between the two positions
  obtain ⟨α, β, hab⟩ := T.row_sum (y := y') (x₂ - x₁).toNat x₁ hn1
    (by rw [show x₁ + ((x₂ - x₁).toNat : Int) = x₂ by omega]; exact hn2)
    (fun x hx1 hx2 => hrow x (by omega) (by omega))
  have hab' : (m : Int) * α + r * β = m * j + r * (h - i) := by
    rw [Int.mul_sub]; omega
  -- `α ≥ j`
  have hαj : (j : Int) ≤ α := by
    apply Classical.byContradiction
    intro h0
    have e1 : (m : Int) * (j - α) = r * (β - (h - i)) := by
      rw [Int.mul_sub, Int.mul_sub]; omega
    have h4 := dvd_of_coprime_mul hcop ⟨_, e1⟩
    exact not_dvd_of_abs_lt (p := r) (d := j - α) (by omega) (by omega) (by omega) h4
  have hmα : (m : Int) * j ≤ m * α := Int.mul_le_mul_of_nonneg_left hαj (by omega)
  have hβ0 : (0 : Int) ≤ r * β := Int.mul_nonneg (by omega) (by omega)
  have hβ : (β : Int) ≤ h - i := by
    apply Int.le_of_mul_le_mul_left (a := (r : Int)) _ (by omega)
    rw [Int.mul_sub]; omega
  have hrih : (r : Int) * i ≤ r * h := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hrh0 : (0 : Int) ≤ r * h := Int.mul_nonneg (by omega) (by omega)
  have hzm : h ≤ (m : Int) := by omega
  by_cases hhm : h < m
  · -- the column `h` of the left run is an actual tile `T` between the two walls
    obtain ⟨b, hb, hb1, hb2⟩ := hgen h.toNat (by omega) (by omega)
    rw [Int.toNat_of_nonneg (by omega)] at hb
    have hrhm : (r : Int) * h + r ≤ r * m := by
      have := Int.mul_le_mul_of_nonneg_left (show h + 1 ≤ (m : Int) by omega)
        (show (0 : Int) ≤ r by omega)
      rw [Int.mul_add, Int.mul_one] at this
      exact this
    have hzr : A + r * h + r ≤ x₂ := by
      apply Classical.byContradiction
      intro h0
      exact hn2 ⟨_, hb, covers_mk (by omega) (by omega) hb1 hb2,
        covers_mk (by omega) (by omega) hb1 hb2⟩
    have hnz' : NoCross T.placed (A + r * h + r) y' :=
      T.nocross_right hb (covers_mk (by omega) (by omega) hb1 hb2)
    obtain ⟨α', β', hab2⟩ := T.row_sum (y := y') (x₂ - (A + r * h + r)).toNat (A + r * h + r)
      hnz' (by rw [show A + r * h + r + ((x₂ - (A + r * h + r)).toNat : Int) = x₂ by omega]
               exact hn2)
      (fun x hx1 hx2 => hrow x (by omega) (by omega))
    exact no_T_gap hcop hm hr hjr (α := α') (β := β') (by omega)
  · -- `h = m`: the partial tile at `q'` lies between the right end of the left run and `x₂`
    have hh' : h = m := by omega
    subst hh'
    have hum : (u : Int) + 1 = m := by omega
    have hx2' : x₂ = q' + 1 := by
      have e2 : (r : Int) * u + r = r * m := by
        rw [← hum, Int.mul_add, Int.mul_one]
      omega
    obtain ⟨b, hb, hb1, hb2⟩ := hT2 hx2'
    have hnz : NoCross T.placed (A + r * m) y' := by
      by_cases hx : x₁ = A + r * m
      · rw [← hx]; exact hn1
      · have hi' : i < m := by
          apply Classical.byContradiction
          intro h0
          have := Int.mul_le_mul_of_nonneg_left (show (m : Int) ≤ i by omega)
            (show (0 : Int) ≤ r by omega)
          omega
        obtain ⟨b', hb', hb1', hb2'⟩ := hgen (m - 1) (by omega) (by omega)
        have e3 : (r : Int) * ((m - 1 : Nat) : Int) = r * m - r := by
          rw [Int.natCast_sub (by omega), Int.mul_sub, Int.natCast_one, Int.mul_one]
        exact T.nocross_right' hb' (by omega) (covers_mk (by omega) (by omega) hb1' hb2')
    have hzr : A + r * m ≤ x₂ - r := by
      apply Classical.byContradiction
      intro h0
      exact hnz ⟨_, hb, covers_mk (by omega) (by omega) hb1 hb2,
        covers_mk (by omega) (by omega) hb1 hb2⟩
    have hnz' : NoCross T.placed (x₂ - r) y' :=
      T.nocross_left hb (covers_mk (Int.le_refl _) (by omega) hb1 hb2)
    obtain ⟨α', β', hab2⟩ := T.row_sum (y := y') (x₂ - r - (A + r * m)).toNat (A + r * m) hnz
      (by rw [show A + r * m + ((x₂ - r - (A + r * m)).toNat : Int) = x₂ - r by omega]
          exact hnz')
      (fun x hx1 hx2 => hrow x (by omega) (by omega))
    exact no_T_gap hcop hm hr hjr (α := α') (β := β') (by omega)

/-- The positions of two letters of the colors of `A` and `A'`, in this order, going west. -/
theorem pair_west (hcop : Nat.Coprime m r) (hm : 0 < m) (hr : 0 < r) {A A' q q' y' : Int}
    {t u : Nat} (hAA : A < A') (hmA : (m : Int) ∣ A' - A) (hW : A' < A + m * r) (ht : t < m)
    (hq : q = A + r * (t + 1) - 1) (hq' : q' = A' + r * (u + 1) - 1)
    (hrow : ∀ x, A ≤ x → x < A' + m * r → D (x, y'))
    {x₁ x₂ : Int} (h21 : x₂ ≤ x₁) (hc1 : x₁ % (r : Int) = A % r) (hc2 : x₂ % (r : Int) = A' % r)
    (hx1 : x₁ ≤ q + 1) (hx2 : q' + 1 ≤ x₂) (hn1 : NoCross T.placed x₁ y')
    (hn2 : NoCross T.placed x₂ y') : False := by
  have hcA := colors_ne hcop hmA hAA hW
  obtain ⟨j, hj⟩ := hmA
  have hj0 : 0 < j := by
    apply Classical.byContradiction
    intro h0
    have := Int.mul_le_mul_of_nonneg_left (show j ≤ 0 by omega) (show (0 : Int) ≤ m by omega)
    omega
  have hne : x₁ ≠ x₂ := by
    intro e
    rw [e, hc2] at hc1
    exact hcA hc1.symm
  obtain ⟨i, hi⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hc1)
  obtain ⟨h, hh⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hc2)
  rw [Int.mul_add, Int.mul_one] at hq hq'
  have hrt : (r : Int) * t ≤ r * (m - 1) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hrm : (r : Int) * (m - 1) = r * m - r := by rw [Int.mul_sub, Int.mul_one]
  have hmr' : (r : Int) * m = m * r := Int.mul_comm _ _
  have hru : (0 : Int) ≤ r * u := Int.mul_nonneg (by omega) (by omega)
  obtain ⟨α, β, hab⟩ := T.row_sum (y := y') (x₁ - x₂).toNat x₂ hn2
    (by rw [show x₂ + ((x₁ - x₂).toNat : Int) = x₁ by omega]; exact hn1)
    (fun x hx1 hx2 => hrow x (by omega) (by omega))
  -- `α + j ≥ r`
  have e1 : (m : Int) * (α + j) = r * (i - h - β) := by
    rw [Int.mul_add, Int.mul_sub, Int.mul_sub]; omega
  have h4 := dvd_of_coprime_mul hcop ⟨_, e1⟩
  have h5 : (r : Int) ≤ α + j := Int.le_of_dvd (by omega) h4
  have h6 : (m : Int) * r ≤ m * (α + j) := Int.mul_le_mul_of_nonneg_left h5 (by omega)
  have h7 : (0 : Int) ≤ r * β := Int.mul_nonneg (by omega) (by omega)
  rw [Int.mul_add] at h6
  omega

/-- A partial tile `T` at a column `q₁` ends at or before a partial tile at a column `q₂ ≥ q₁`. -/
theorem straddle_mono {q₁ q₂ y p₁ p₂ : Int} (h1 : StraddleT T.placed r s q₁ y p₁)
    (h2 : StraddleT T.placed r s q₂ y p₂) (hq : q₁ ≤ q₂) : p₁ ≤ p₂ := by
  obtain ⟨a₁, b₁, ht₁, c1, c2, c3, c4, rfl⟩ := h1
  obtain ⟨a₂, b₂, ht₂, d1, d2, d3, d4, rfl⟩ := h2
  apply Classical.byContradiction
  intro hne
  have := T.tile_eq ht₁ ht₂ (covers_mk (x := q₂) (y := y) (by omega) (by omega) (by omega)
    (by omega)) (covers_mk (by omega) (by omega) (by omega) (by omega))
  simp only [Prod.mk.injEq] at this
  omega

/-- The statement on turn words. -/
theorem turn_word (hcop : Nat.Coprime m r) (hm : 0 < m) (hr : 0 < r)
    {A A' q q' y y' : Int} {t u : Nat} (hy : y' = y ∨ y' = y - 1)
    (hAA : A < A') (hmA : (m : Int) ∣ A' - A) (hW : A' < A + m * r)
    (ht : t < m) (hu : u < m) (hq : q = A + r * (t + 1) - 1) (hq' : q' = A' + r * (u + 1) - 1)
    (hrow : ∀ x, A ≤ x → x < A' + m * r → D (x, y'))
    (hgen : ∀ i : Nat, t < i → i < m →
      ∃ b, (r, s, (A + r * i, b)) ∈ T.placed ∧ b ≤ y' ∧ y' < b + s)
    (P₁ H P₂ : List (Int × Int))
    (hP₁ : ∀ ℓ, ℓ ∈ P₁ → StraddleT T.placed r s q y ℓ.1) (hP₁l : P₁.length ≤ 1)
    (hP₂ : ∀ ℓ, ℓ ∈ P₂ → StraddleT T.placed r s q' y ℓ.1) (hP₂l : P₂.length ≤ 1)
    (hHc : ∀ ℓ, ℓ ∈ H → NoCross T.placed ℓ.1 y')
    (hHe : q < q' → (H.map (·.1)).Pairwise (· < ·) ∧ ∀ ℓ, ℓ ∈ H → q < ℓ.1 ∧ ℓ.1 ≤ q')
    (hHw : q' < q → (H.map (·.1)).Pairwise (· > ·) ∧ ∀ ℓ, ℓ ∈ H → q' < ℓ.1 ∧ ℓ.1 ≤ q) :
    (P₁ ++ H ++ P₂).Pairwise
      (fun ℓ ℓ' => ¬ (ℓ.1 % (r : Int) = A % r ∧ ℓ'.1 % (r : Int) = A' % r)) := by
  have hcA := colors_ne hcop hmA hAA hW
  have hq1 : (q + 1) % (r : Int) = A % r := by
    rw [hq, show A + (r : Int) * (t + 1) - 1 + 1 = A + r * (t + 1) by omega,
      Int.add_mul_emod_self_left]
  have hq1' : (q' + 1) % (r : Int) = A' % r := by
    rw [hq', show A' + (r : Int) * (u + 1) - 1 + 1 = A' + r * (u + 1) by omega,
      Int.add_mul_emod_self_left]
  have hqq : q ≠ q' := by
    intro e
    rw [e, hq1'] at hq1
    exact hcA hq1.symm
  have short : ∀ (P : List (Int × Int)) (R : Int × Int → Int × Int → Prop), P.length ≤ 1 →
      P.Pairwise R := by
    intro P R hP
    match P, hP with
    | [], _ => exact List.Pairwise.nil
    | [_], _ => exact List.pairwise_singleton _ _
  have hru : (r : Int) * u ≤ r * (m - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hrt : (r : Int) * t ≤ r * (m - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hrm : (r : Int) * (m - 1) = r * m - r := by rw [Int.mul_sub, Int.mul_one]
  have hmr' : (r : Int) * m = m * r := Int.mul_comm _ _
  rcases Int.lt_or_gt_of_ne hqq with hlt | hgt
  · -- going east
    obtain ⟨hpw, hrange⟩ := hHe hlt
    have prop : ∀ ℓ, ℓ ∈ P₁ ++ H ++ P₂ → NoCross T.placed ℓ.1 y' ∧ q + 1 ≤ ℓ.1 ∧
        (ℓ.1 % (r : Int) = A' % r → ℓ.1 ≤ q' + 1) ∧
        (ℓ.1 = q' + 1 → ∃ b, (r, s, (ℓ.1 - r, b)) ∈ T.placed ∧ b ≤ y' ∧ y' < b + s) := by
      intro ℓ hℓ
      rcases List.mem_append.mp hℓ with hℓ | hℓ
      · rcases List.mem_append.mp hℓ with hℓ | hℓ
        · obtain ⟨h1, h2, h3, h4, _⟩ := T.straddle_props hy (hP₁ ℓ hℓ)
          refine ⟨h1, by omega, fun hc => ?_, fun _ => h4⟩
          apply Classical.byContradiction
          intro h0
          rw [← hq1'] at hc
          exact h0 (Int.le_of_eq (eq_of_emod_eq hc (by omega) (by omega)))
        · obtain ⟨h1, h2⟩ := hrange ℓ hℓ
          exact ⟨hHc ℓ hℓ, by omega, fun _ => by omega, fun h => by omega⟩
      · obtain ⟨h1, h2, h3, h4, _⟩ := T.straddle_props hy (hP₂ ℓ hℓ)
        refine ⟨h1, by omega, fun hc => ?_, fun _ => h4⟩
        rw [← hq1'] at hc
        have := eq_of_emod_eq hc (by omega) (by omega)
        omega
    have mono : (P₁ ++ H ++ P₂).Pairwise (fun ℓ ℓ' => ℓ.1 ≤ ℓ'.1) := by
      rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨short P₁ _ hP₁l, (List.pairwise_map.mp hpw).imp (fun h => Int.le_of_lt h), ?_⟩,
        short P₂ _ hP₂l, ?_⟩
      · intro a ha b hb
        obtain ⟨_, _, _, _, h5⟩ := T.straddle_props hy (hP₁ a ha)
        obtain ⟨hb1, _⟩ := hrange b hb
        apply Classical.byContradiction
        intro h0
        exact h5 b.1 hb1 (by omega) (hHc b hb)
      · intro a ha b hb
        rcases List.mem_append.mp ha with ha | ha
        · exact T.straddle_mono (hP₁ a ha) (hP₂ b hb) (Int.le_of_lt hlt)
        · have := (T.straddle_props hy (hP₂ b hb)).2.1
          have := (hrange a ha).2
          omega
    apply mono.imp_of_mem
    intro a b ha hb hab hc
    obtain ⟨a1, a2, _, _⟩ := prop a ha
    obtain ⟨b1, _, b3, b4⟩ := prop b hb
    exact T.pair_east hcop hm hr hAA hmA hW hu hq hq' hrow hgen hab hc.1 hc.2 a2 (b3 hc.2) a1 b1
      b4
  · -- going west
    obtain ⟨hpw, hrange⟩ := hHw hgt
    have prop : ∀ ℓ, ℓ ∈ P₁ ++ H ++ P₂ → NoCross T.placed ℓ.1 y' ∧ q' + 1 ≤ ℓ.1 ∧
        (ℓ.1 % (r : Int) = A % r → ℓ.1 ≤ q + 1) := by
      intro ℓ hℓ
      rcases List.mem_append.mp hℓ with hℓ | hℓ
      · rcases List.mem_append.mp hℓ with hℓ | hℓ
        · obtain ⟨h1, h2, h3, h4, _⟩ := T.straddle_props hy (hP₁ ℓ hℓ)
          refine ⟨h1, by omega, fun hc => ?_⟩
          rw [← hq1] at hc
          have := eq_of_emod_eq hc (by omega) (by omega)
          omega
        · obtain ⟨h1, h2⟩ := hrange ℓ hℓ
          exact ⟨hHc ℓ hℓ, by omega, fun _ => by omega⟩
      · obtain ⟨h1, h2, h3, h4, _⟩ := T.straddle_props hy (hP₂ ℓ hℓ)
        refine ⟨h1, by omega, fun hc => ?_⟩
        apply Classical.byContradiction
        intro h0
        rw [← hq1] at hc
        exact h0 (Int.le_of_eq (eq_of_emod_eq hc (by omega) (by omega)))
    have mono : (P₁ ++ H ++ P₂).Pairwise (fun ℓ ℓ' => ℓ'.1 ≤ ℓ.1) := by
      rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨short P₁ _ hP₁l, (List.pairwise_map.mp hpw).imp (fun h => Int.le_of_lt h), ?_⟩,
        short P₂ _ hP₂l, ?_⟩
      · intro a ha b hb
        have := (T.straddle_props hy (hP₁ a ha)).2.1
        have := (hrange b hb).2
        omega
      · intro a ha b hb
        rcases List.mem_append.mp ha with ha | ha
        · exact T.straddle_mono (hP₂ b hb) (hP₁ a ha) (Int.le_of_lt hgt)
        · obtain ⟨_, _, _, _, h5⟩ := T.straddle_props hy (hP₂ b hb)
          obtain ⟨ha1, _⟩ := hrange a ha
          apply Classical.byContradiction
          intro h0
          exact h5 a.1 ha1 (by omega) (hHc a ha)
    apply mono.imp_of_mem
    intro a b ha hb hab hc
    obtain ⟨a1, _, a3⟩ := prop a ha
    obtain ⟨b1, b2, _⟩ := prop b hb
    exact T.pair_west hcop hm hr hAA hmA hW ht hq hq' hrow hab hc.1 hc.2 (a3 hc.1) b2 a1 b1

end GTiling

end Tiling.Rect2
