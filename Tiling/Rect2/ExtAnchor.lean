module

public import Tiling.Rect2.ExtVert
import Lean.Elab.Tactic.Omega

/-!
# Stairs of runs, anchors, and end words

A *stair* of `k` runs is given by the left ends `A i`, the numbers of layers `L i` and the lowest
ordinate `y₀`; with `W = m r`, the run `i` is proposed to be the grid of `m` columns of `L i`
tiles `T = r × s` in the rectangle `[A i, A i + W) × [ord i, ord (i + 1))`, where
`ord i = y₀ + s (L 0 + ⋯ + L (i - 1))` (`ord`). The prescribed normalized second values at the
interfaces are `pval i = B₀ Z_{A 0}^{L 0} ⋯ Z_{A (i-1)}^{L (i-1)}` (`pval`).

An *anchor* for a run with left end `A` at the line `y`, with value `B` (`Anchor`), is an actual
side, on the line `y`, of one tile `R` or of a complete row of `m` tiles `T`, whose left end `e`
is congruent to `A` modulo `m`, which overlaps `[A, A + W)`, whose normalized value is `B`, and
such that the row of cells on the side of these tiles is in `D` throughout `[A, A + W)`. The tiles
may lie above or below the line.

`AnchorP` collects what horizontal travel along the line uses (`Anchor.toP`), and
`GTiling.end_word` is the statement on end words: traveling along the line from the anchor to
a cell column `q` of `[A, A + W)`, every wall crossed and the right side of a tile `T` that
straddles the line at `q` have a color different from the color of `A`. Indeed, the walls after
the right end `e' = A + m k` (`1 ≤ k < r`) of the anchor are at `e' + m α + r β`, and such an
abscissa has the color of `A` only if `r` divides `k + α`, which puts it at or beyond `A + W`;
likewise to the west.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling FP

/-- The ordinate of the interface below the run `i` of a stair: `y₀ + s (L 0 + ⋯ + L (i - 1))`. -/
def ord (s : Nat) (y₀ : Int) (L : Nat → Nat) : Nat → Int
  | 0 => y₀
  | i + 1 => ord s y₀ L i + s * L i

/-- The prescribed normalized value at the interface below the run `i` of a stair:
`B₀ Z_{A 0}^{L 0} ⋯ Z_{A (i-1)}^{L (i-1)}`, where `Z_c = Q_c^s`. -/
def pval {r n : Nat} (s : Nat) (B₀ : FP r n) (A : Nat → Int) (L : Nat → Nat) : Nat → FP r n
  | 0 => B₀
  | i + 1 => (pval s B₀ A L i).qz (A i) (s * L i)

theorem ord_succ (s : Nat) (y₀ : Int) (L : Nat → Nat) (i : Nat) :
    ord s y₀ L (i + 1) = ord s y₀ L i + s * L i := rfl

theorem pval_succ {r n : Nat} (s : Nat) (B₀ : FP r n) (A : Nat → Int) (L : Nat → Nat) (i : Nat) :
    pval s B₀ A L (i + 1) = (pval s B₀ A L i).qz (A i) (s * L i) := rfl

theorem ord_shift (s : Nat) (y₀ : Int) (L : Nat → Nat) (j : Nat) :
    ∀ i, ord s (ord s y₀ L j) (fun i => L (i + j)) i = ord s y₀ L (i + j)
  | 0 => by rw [Nat.zero_add]; rfl
  | i + 1 => by
    rw [ord_succ, ord_shift s y₀ L j i, show i + 1 + j = (i + j) + 1 by omega, ord_succ]

theorem pval_shift {r n : Nat} (s : Nat) (B₀ : FP r n) (A : Nat → Int) (L : Nat → Nat)
    (j : Nat) : ∀ i, pval s (pval s B₀ A L j) (fun i => A (i + j)) (fun i => L (i + j)) i =
      pval s B₀ A L (i + j)
  | 0 => by rw [Nat.zero_add]; rfl
  | i + 1 => by
    rw [pval_succ, pval_shift s B₀ A L j i, show i + 1 + j = (i + j) + 1 by omega, pval_succ]

theorem ord_mono (s : Nat) (y₀ : Int) (L : Nat → Nat) {i j : Nat} (h : i ≤ j) :
    ord s y₀ L i ≤ ord s y₀ L j := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]; exact Int.le_refl _
  | succ j ih =>
    by_cases hij : i = j + 1
    · rw [hij]; exact Int.le_refl _
    · have := ih (by omega)
      rw [ord_succ]
      have : (0 : Int) ≤ s * L j := Int.mul_nonneg (by omega) (by omega)
      omega

/-! ### Arithmetic of colors -/

/-- A wall at `e + m α + r β`, where `e ≡ A (mod m)`, `A < e` and the wall lies before `A + m r`,
does not have the color of `A`. -/
theorem color_ne_east {m r : Nat} (hcop : Nat.Coprime m r) {A e x : Int}
    (he : (m : Int) ∣ e - A) (h1 : A < e) (hx : ∃ α β : Nat, x - e = m * α + r * β)
    (h2 : x < A + m * r) : x % (r : Int) ≠ A % r := by
  intro hc
  obtain ⟨j, hj⟩ := he
  obtain ⟨α, β, hab⟩ := hx
  have hd : (r : Int) ∣ x - A :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hc)
  have hm0 : (m : Int) ≠ 0 := fun h0 => by rw [h0, Int.zero_mul] at hj; omega
  have hj0 : 0 < j := by
    apply Classical.byContradiction
    intro hj0
    have := Int.mul_le_mul_of_nonneg_left (show j ≤ 0 by omega) (show (0 : Int) ≤ m by omega)
    rw [Int.mul_zero] at this
    omega
  have e1 : x - A = (m : Int) * (j + α) + r * β := by rw [Int.mul_add]; omega
  have h3 : (r : Int) ∣ (m : Int) * (j + α) := by
    have := Int.dvd_sub hd (Int.dvd_mul_right (r : Int) β)
    rw [show x - A - r * β = m * (j + α) by omega] at this
    exact this
  have h5 : (r : Int) ≤ j + α := Int.le_of_dvd (by omega) (dvd_of_coprime_mul hcop h3)
  have h6 : (m : Int) * r ≤ m * (j + α) := Int.mul_le_mul_of_nonneg_left h5 (by omega)
  have h7 : (0 : Int) ≤ r * β := Int.mul_nonneg (by omega) (by omega)
  omega

/-- A wall at `e - m α - r β`, where `e ≡ A (mod m)`, `e < A + m r` and the wall lies after `A`,
does not have the color of `A`. -/
theorem color_ne_west {m r : Nat} (hcop : Nat.Coprime m r) {A e x : Int}
    (he : (m : Int) ∣ e - A) (h1 : e < A + m * r) (hx : ∃ α β : Nat, e - x = m * α + r * β)
    (h2 : A < x) : x % (r : Int) ≠ A % r := by
  intro hc
  obtain ⟨j, hj⟩ := he
  obtain ⟨α, β, hab⟩ := hx
  have hd : (r : Int) ∣ x - A :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hc)
  have hm0 : (0 : Int) < m := by
    apply Classical.byContradiction
    intro h0
    have h00 : (m : Int) = 0 := by omega
    rw [h00, Int.zero_mul] at h1
    rw [h00, Int.zero_mul] at hj
    omega
  have hjr : j < r := by
    apply Classical.byContradiction
    intro hj0
    have := Int.mul_le_mul_of_nonneg_left (show (r : Int) ≤ j by omega) (show (0 : Int) ≤ m by
      omega)
    omega
  have e1 : (A + m * r) - x = (m : Int) * (r - j + α) + r * β := by
    rw [Int.mul_add, Int.mul_sub]; omega
  have h3 : (r : Int) ∣ (m : Int) * (r - j + α) := by
    have h4 : (r : Int) ∣ (A + m * r) - x := by
      have := Int.dvd_sub (Int.dvd_mul_left (m : Int) (r : Int)) hd
      rw [show (m : Int) * r - (x - A) = (A + m * r) - x by omega] at this
      exact this
    have := Int.dvd_sub h4 (Int.dvd_mul_right (r : Int) β)
    rw [show (A + m * r) - x - r * β = m * (r - j + α) by omega] at this
    exact this
  have h5 : (r : Int) ≤ r - j + α := Int.le_of_dvd (by omega) (dvd_of_coprime_mul hcop h3)
  have h6 : (m : Int) * r ≤ m * (r - j + α) := Int.mul_le_mul_of_nonneg_left h5 (by omega)
  have h7 : (0 : Int) ≤ r * β := Int.mul_nonneg (by omega) (by omega)
  omega

/-- A cell of `[e, e + m r)` lies in one of the `m` blocks of width `r`. -/
theorem exists_block {r : Nat} (hr : 0 < r) {e x : Int} {m : Nat} (h1 : e ≤ x)
    (h2 : x < e + m * r) : ∃ i : Nat, i < m ∧ e + r * i ≤ x ∧ x < e + r * i + r := by
  have h3 := Int.emod_def (x - e) r
  have h4 := Int.emod_nonneg (x - e) (show (r : Int) ≠ 0 by omega)
  have h5 := Int.emod_lt_of_pos (x - e) (show (0 : Int) < r by omega)
  have h6 : 0 ≤ (x - e) / r := Int.ediv_nonneg (by omega) (by omega)
  refine ⟨((x - e) / r).toNat, ?_, ?_, ?_⟩
  · have h7 : (r : Int) * ((x - e) / r) < r * m := by
      rw [Int.mul_comm (r : Int) (m : Int)]; omega
    have := Int.lt_of_mul_lt_mul_left h7 (by omega)
    omega
  · rw [Int.toNat_of_nonneg h6]; omega
  · rw [Int.toNat_of_nonneg h6]; omega

variable {m n r s : Nat} {D : Cell → Prop}

/-! ### Anchors -/

/-- An anchor for a run with left end `A`, at the horizontal line `y`, with the normalized value
`B`: the actual side on the line `y` of one tile `R` (`isR`) or of a complete row of `m` tiles
`T`, with left end `e ≡ A (mod m)`, overlapping `[A, A + m r)`, with normalized value `B`; the
tiles lie above the line if `up` and below it otherwise, and the row of cells on their side of
the line belongs to `D` throughout `[A, A + m r)`. -/
def Anchor (T : GTiling m n r s D) (A y : Int) (B : FP r n) : Prop :=
  ∃ (e : Int) (up isR : Bool),
    (m : Int) ∣ e - A ∧ e < A + m * r ∧ A < e + (if isR then (m : Int) else (m : Int) * r) ∧
    (isR = true → (m, n, (e, if up then y else y - n)) ∈ T.placed) ∧
    (isR = false → ∀ i : Nat, i < m → (r, s, (e + r * i, if up then y else y - s)) ∈ T.placed) ∧
    T.norm₂ e y = B ∧
    ∀ x, A ≤ x → x < A + m * r → D (x, if up then y else y - 1)

/-- The properties of an anchor that horizontal travel along its line uses: a side
`[e, e + len)` on the line `y`, whose cells on the row `y'` (`y` or `y - 1`) belong to `D`, where no
tile straddles the line, with walls at both ends and normalized value `B`, and the row `y'` in
`D` throughout `[A, A + m r)`. -/
def AnchorP (T : GTiling m n r s D) (A y : Int) (B : FP r n) : Prop :=
  ∃ (e : Int) (len : Nat) (y' : Int), (y' = y ∨ y' = y - 1) ∧ (m : Int) ∣ e - A ∧
    (m : Int) ∣ len ∧ 0 < len ∧ e < A + m * r ∧ A < e + len ∧
    (∀ x, e ≤ x → x < e + len → D (x, y') ∧ NoStraddle T.placed x y) ∧
    NoCross T.placed e y' ∧ NoCross T.placed (e + len) y' ∧ T.norm₂ e y = B ∧
    ∀ x, A ≤ x → x < A + m * r → D (x, y')

namespace GTiling

variable (T : GTiling m n r s D)

theorem nocross_left {w h : Nat} {a b y' : Int} (ht : (w, h, (a, b)) ∈ T.placed)
    (hc : Covers (w, h, (a, b)) (a, y')) : NoCross T.placed a y' := by
  rintro ⟨t', ht', c1, c2⟩
  have := T.tile_eq ht ht' hc c2
  subst this
  have := covers_d c1
  omega

theorem nocross_right {w h : Nat} {a b y' : Int} (ht : (w, h, (a, b)) ∈ T.placed)
    (hc : Covers (w, h, (a, b)) (a + w - 1, y')) : NoCross T.placed (a + w) y' := by
  rintro ⟨t', ht', c1, c2⟩
  have := T.tile_eq ht ht' hc c1
  subst this
  have := covers_d c2
  omega

theorem nostraddle_up {w h : Nat} {a b x : Int} (ht : (w, h, (a, b)) ∈ T.placed)
    (hc : Covers (w, h, (a, b)) (x, b)) : NoStraddle T.placed x b := by
  rintro ⟨t', ht', c1, c2⟩
  have := T.tile_eq ht ht' hc c2
  subst this
  have := covers_d c1
  omega

theorem nostraddle_down {w h : Nat} {a b x : Int} (ht : (w, h, (a, b)) ∈ T.placed)
    (hc : Covers (w, h, (a, b)) (x, b + h - 1)) : NoStraddle T.placed x (b + h) := by
  rintro ⟨t', ht', c1, c2⟩
  have := T.tile_eq ht ht' hc c1
  subst this
  have := covers_d c2
  omega

/-- On a side row the reading is the normalized label. -/
theorem pread_side (hmr : m ≠ r) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    {x y y' : Int} (hy : y' = y ∨ y' = y - 1) (h1 : D (x, y')) (h2 : NoStraddle T.placed x y) :
    T.pread x y = T.norm₂ x y := by
  obtain ⟨t, ht, hc⟩ := T.exists_tile h1
  obtain ⟨w, h, a, b⟩ := t
  have c := covers_d hc
  rcases hy with rfl | rfl
  · have hb : b = y' := by
      apply Classical.byContradiction
      intro hne
      exact h2 ⟨_, ht, covers_mk c.1 c.2.1 (by omega) (by omega), hc⟩
    subst hb
    rw [T.pread_above ht hc]
    exact T.tread_bottom hmr hn hs ht (x := x) c.1 (by dsimp only; omega)
  · have hb : b + h = y := by
      apply Classical.byContradiction
      intro hne
      exact h2 ⟨_, ht, hc, covers_mk c.1 c.2.1 (by omega) (by omega)⟩
    rw [T.pread_below hmr hm hn hr hs ht hc, ← hb]
    exact T.tread_top hmr hm hn hr hs ht (x := x) c.1 (by dsimp only; omega)

/-- On a side row the normalized label is constant. -/
theorem norm₂_side {e : Int} {len : Nat} {y y' : Int} (hy : y' = y ∨ y' = y - 1)
    (hside : ∀ x, e ≤ x → x < e + len → D (x, y') ∧ NoStraddle T.placed x y) :
    ∀ x, e ≤ x → x ≤ e + len → T.norm₂ x y = T.norm₂ e y := by
  intro x h1 h2
  have := T.norm₂_row (y := y) (x - e).toNat e (fun x' h3 h4 => by
    have := hside x' h3 (by omega)
    refine ⟨by rcases hy with rfl | rfl; exact Or.inl this.1; exact Or.inr this.1, ?_⟩
    rintro ⟨t, ht, c1, c2⟩
    exact this.2 ⟨t, ht, c2, c1⟩)
  rw [show e + ((x - e).toNat : Int) = x by omega] at this
  exact this

theorem anchorP_pread (hmr : m ≠ r) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    {e : Int} {len : Nat} {y y' : Int} {B : FP r n} (hy : y' = y ∨ y' = y - 1)
    (hside : ∀ x, e ≤ x → x < e + len → D (x, y') ∧ NoStraddle T.placed x y)
    (hval : T.norm₂ e y = B) : ∀ x, e ≤ x → x < e + len → T.pread x y = B := by
  intro x h1 h2
  rw [T.pread_side hmr hm hn hr hs hy (hside x h1 h2).1 (hside x h1 h2).2,
    T.norm₂_side hy hside x h1 (by omega), hval]

end GTiling

/-- Every anchor has the properties used by horizontal travel. -/
theorem Anchor.toP {T : GTiling m n r s D} (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    {A y : Int} {B : FP r n} (h : Anchor T A y B) : AnchorP T A y B := by
  obtain ⟨e, up, isR, h1, h2, h3, hR, hT, hval, hsup⟩ := h
  cases isR
  · -- a row of tiles `T`
    have hT' := hT rfl
    simp only [Bool.false_eq_true, ite_false] at h3
    have hW : (0 : Int) < m * r := Int.mul_pos (by omega) (by omega)
    have hlen : ((m * r : Nat) : Int) = (m : Int) * r := Int.natCast_mul m r
    cases up
    · simp only [Bool.false_eq_true, ite_false] at hT' hsup
      refine ⟨e, m * r, y - 1, Or.inr rfl, h1, ⟨r, hlen⟩, Nat.mul_pos hm hr, h2, by omega, ?_,
        ?_, ?_, hval, hsup⟩
      · intro x hx1 hx2
        obtain ⟨i, hi, hi1, hi2⟩ := exists_block (m := m) hr hx1 (by omega)
        have hc : Covers (r, s, (e + r * i, y - s)) (x, y - s + s - 1) :=
          covers_mk hi1 hi2 (by omega) (by omega)
        have := T.nostraddle_down (hT' i hi) hc
        rw [show y - (s : Int) + s = y by omega] at this
        exact ⟨T.mem_D (hT' i hi) (covers_mk hi1 hi2 (by omega) (by omega)), this⟩
      · have h0 := hT' 0 hm
        rw [Int.natCast_zero, Int.mul_zero, Int.add_zero] at h0
        exact T.nocross_left h0 (covers_mk (x := e) (y := y - 1) (Int.le_refl _) (by omega)
          (by omega) (by omega))
      · have h0 := hT' (m - 1) (by omega)
        have e0 : e + (r : Int) * ((m - 1 : Nat) : Int) + r = e + ((m * r : Nat) : Int) := by
          rw [hlen, Int.natCast_sub (by omega), Int.mul_sub, Int.mul_comm (r : Int) (m : Int)]
          omega
        have := T.nocross_right h0 (y' := y - 1) (covers_mk
          (x := e + (r : Int) * ((m - 1 : Nat) : Int) + r - 1) (y := y - 1) (by omega) (by omega)
          (by omega) (by omega))
        rw [e0] at this
        exact this
    · simp only [ite_true] at hT' hsup
      refine ⟨e, m * r, y, Or.inl rfl, h1, ⟨r, hlen⟩, Nat.mul_pos hm hr, h2, by omega, ?_,
        ?_, ?_, hval, hsup⟩
      · intro x hx1 hx2
        obtain ⟨i, hi, hi1, hi2⟩ := exists_block (m := m) hr hx1 (by omega)
        have hc : Covers (r, s, (e + r * i, y)) (x, y) :=
          covers_mk hi1 hi2 (Int.le_refl _) (by omega)
        exact ⟨T.mem_D (hT' i hi) hc, T.nostraddle_up (hT' i hi) hc⟩
      · have h0 := hT' 0 hm
        rw [Int.natCast_zero, Int.mul_zero, Int.add_zero] at h0
        exact T.nocross_left h0 (covers_mk (x := e) (y := y) (Int.le_refl _) (by omega)
          (Int.le_refl _) (by omega))
      · have h0 := hT' (m - 1) (by omega)
        have e0 : e + (r : Int) * ((m - 1 : Nat) : Int) + r = e + ((m * r : Nat) : Int) := by
          rw [hlen, Int.natCast_sub (by omega), Int.mul_sub, Int.mul_comm (r : Int) (m : Int)]
          omega
        have := T.nocross_right h0 (y' := y) (covers_mk
          (x := e + (r : Int) * ((m - 1 : Nat) : Int) + r - 1) (y := y) (by omega) (by omega)
          (Int.le_refl _) (by omega))
        rw [e0] at this
        exact this
  · -- one tile `R`
    have hR' := hR rfl
    simp only [ite_true] at h3
    cases up
    · simp only [Bool.false_eq_true, ite_false] at hR' hsup
      refine ⟨e, m, y - 1, Or.inr rfl, h1, Int.dvd_refl _, hm, h2, h3, ?_, ?_, ?_, hval, hsup⟩
      · intro x hx1 hx2
        have hc : Covers (m, n, (e, y - n)) (x, y - n + n - 1) :=
          covers_mk hx1 hx2 (by omega) (by omega)
        have := T.nostraddle_down hR' hc
        rw [show y - (n : Int) + n = y by omega] at this
        exact ⟨T.mem_D hR' (covers_mk hx1 hx2 (by omega) (by omega)), this⟩
      · exact T.nocross_left hR' (covers_mk (by omega) (by omega) (by omega) (by omega))
      · exact T.nocross_right hR' (covers_mk (by omega) (by omega) (by omega) (by omega))
    · simp only [ite_true] at hR' hsup
      refine ⟨e, m, y, Or.inl rfl, h1, Int.dvd_refl _, hm, h2, h3, ?_, ?_, ?_, hval, hsup⟩
      · intro x hx1 hx2
        have hc : Covers (m, n, (e, y)) (x, y) := covers_mk hx1 hx2 (Int.le_refl _) (by omega)
        exact ⟨T.mem_D hR' hc, T.nostraddle_up hR' hc⟩
      · exact T.nocross_left hR' (covers_mk (by omega) (by omega) (by omega) (by omega))
      · exact T.nocross_right hR' (covers_mk (by omega) (by omega) (by omega) (by omega))

namespace GTiling

variable (T : GTiling m n r s D)

/-- The right side of a tile `T` that straddles a line at the column `q` is a wall of the rows on
both sides of the line, at most `r` to the east of `q`. -/
theorem straddle_props {q y y' p : Int} (hy : y' = y ∨ y' = y - 1)
    (h : StraddleT T.placed r s q y p) :
    NoCross T.placed p y' ∧ q < p ∧ p ≤ q + r ∧
      (∃ b, (r, s, (p - r, b)) ∈ T.placed ∧ b ≤ y' ∧ y' < b + s) ∧
      ∀ x, q < x → x < p → ¬ NoCross T.placed x y' := by
  obtain ⟨a, b, ht, h1, h2, h3, h4, rfl⟩ := h
  have hb : b ≤ y' ∧ y' < b + s := by rcases hy with rfl | rfl <;> omega
  refine ⟨T.nocross_right ht (covers_mk (by omega) (by omega) hb.1 hb.2), by omega, by omega,
    ⟨b, by rw [show a + (r : Int) - r = a by omega]; exact ht, hb⟩, ?_⟩
  intro x hx1 hx2 hnc
  exact hnc ⟨_, ht, covers_mk (by omega) (by omega) hb.1 hb.2,
    covers_mk (by omega) (by omega) hb.1 hb.2⟩

/-- The statement on end words. -/
theorem end_word (hmr : m ≠ r) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (hcop : Nat.Coprime m r) {A y : Int} {B : FP r n} (hA : AnchorP T A y B) {q : Int}
    (hq1 : A ≤ q) (hq2 : q < A + m * r) :
    ∃ H : List (Int × Int), T.pread q y = B.qw H ∧ (∀ ℓ, ℓ ∈ H → ℓ.1 % (r : Int) ≠ A % r) ∧
      ∀ p, StraddleT T.placed r s q y p → p % (r : Int) ≠ A % r := by
  obtain ⟨e, len, y', hy, hme, hml, hlen, he1, he2, hside, hnc1, hnc2, hval, hsup⟩ := hA
  have hpr := T.anchorP_pread hmr hm hn hr hs hy hside hval
  by_cases hin : e ≤ q ∧ q < e + len
  · refine ⟨[], hpr q hin.1 hin.2, fun ℓ h => absurd h List.not_mem_nil, ?_⟩
    intro p hp
    exfalso
    obtain ⟨a, b, ht, h1, h2, h3, h4, _⟩ := hp
    exact (hside q hin.1 hin.2).2 ⟨_, ht, covers_mk h1 h2 (by omega) (by omega),
      covers_mk h1 h2 (by omega) (by omega)⟩
  by_cases heast : e + len ≤ q
  · -- travel to the east from the last column of the anchor
    have hrow : ∀ x, e + len - 1 ≤ x → x ≤ e + len - 1 + ((q - (e + len - 1)).toNat : Nat) →
        D (x, y') := by
      intro x h1 h2
      by_cases hx : x < e + len
      · exact (hside x (by omega) hx).1
      · exact hsup x (by omega) (by omega)
    obtain ⟨w, hw1, _, hw3⟩ := T.htravel hmr hm hn hr hs hy (e + len - 1) _ hrow
    rw [show e + len - 1 + ((q - (e + len - 1)).toNat : Int) = q by omega,
      hpr (e + len - 1) (by omega) (by omega)] at hw1
    have hmE : (m : Int) ∣ e + len - A := by
      rw [show e + (len : Int) - A = (e - A) + len by omega]
      exact Int.dvd_add hme hml
    refine ⟨w, hw1, ?_, ?_⟩
    · intro ℓ hℓ
      obtain ⟨h1, h2, h3⟩ := hw3 ℓ hℓ
      apply color_ne_east hcop hmE (by omega) _ (by omega)
      obtain ⟨α, β, hab⟩ := T.row_sum (y := y') (ℓ.1 - (e + len)).toNat (e + len) hnc2
        (by rw [show e + (len : Int) + ((ℓ.1 - (e + len)).toNat : Int) = ℓ.1 by omega]; exact h3)
        (fun x hx1 hx2 => hsup x (by omega) (by omega))
      exact ⟨α, β, by omega⟩
    · intro p hp
      have hsp := T.straddle_props hy hp
      obtain ⟨a, b, ht, h1, h2, h3, h4, rfl⟩ := hp
      have hb : b ≤ y' ∧ y' < b + s := by rcases hy with rfl | rfl <;> omega
      have ha : e + len ≤ a := by
        apply Classical.byContradiction
        intro hne
        exact hnc2 ⟨_, ht, covers_mk (by omega) (by omega) hb.1 hb.2,
          covers_mk (by omega) (by omega) hb.1 hb.2⟩
      have hnca : NoCross T.placed a y' := T.nocross_left ht (covers_mk (by omega) (by omega)
        hb.1 hb.2)
      obtain ⟨α, β, hab⟩ := T.row_sum (y := y') (a - (e + len)).toNat (e + len) hnc2
        (by rw [show e + (len : Int) + ((a - (e + len)).toNat : Int) = a by omega]; exact hnca)
        (fun x hx1 hx2 => hsup x (by omega) (by omega))
      have := color_ne_east hcop hmE (by omega) ⟨α, β, by omega⟩ (show a < A + m * r by omega)
      rw [Int.add_emod_right]
      exact this
  · -- travel to the west from the first column of the anchor
    have hwest : q < e := by omega
    have hrow : ∀ x, q ≤ x → x ≤ q + ((e - q).toNat : Nat) → D (x, y') := by
      intro x h1 h2
      by_cases hx : x < e
      · exact hsup x (by omega) (by omega)
      · exact (hside x (by omega) (by omega)).1
    obtain ⟨w, hw1, _, hw3⟩ := T.htravel_west hmr hm hn hr hs hy q _ hrow
    rw [show q + ((e - q).toNat : Int) = e by omega, hpr e (Int.le_refl _) (by omega)] at hw1
    refine ⟨w, hw1, ?_, ?_⟩
    · intro ℓ hℓ
      obtain ⟨h1, h2, h3⟩ := hw3 ℓ hℓ
      apply color_ne_west hcop hme he1 _ (by omega)
      obtain ⟨α, β, hab⟩ := T.row_sum (y := y') (e - ℓ.1).toNat ℓ.1 h3
        (by rw [show ℓ.1 + ((e - ℓ.1).toNat : Int) = e by omega]; exact hnc1)
        (fun x hx1 hx2 => hsup x (by omega) (by omega))
      exact ⟨α, β, by omega⟩
    · intro p hp
      have hsp := T.straddle_props hy hp
      obtain ⟨a, b, ht, h1, h2, h3, h4, rfl⟩ := hp
      have hb : b ≤ y' ∧ y' < b + s := by rcases hy with rfl | rfl <;> omega
      have ha : a + r ≤ e := by
        apply Classical.byContradiction
        intro hne
        exact hnc1 ⟨_, ht, covers_mk (by omega) (by omega) hb.1 hb.2,
          covers_mk (by omega) (by omega) hb.1 hb.2⟩
      obtain ⟨α, β, hab⟩ := T.row_sum (y := y') (e - (a + r)).toNat (a + r) hsp.1
        (by rw [show a + (r : Int) + ((e - (a + r)).toNat : Int) = e by omega]; exact hnc1)
        (fun x hx1 hx2 => hsup x (by omega) (by omega))
      exact color_ne_west hcop hme he1 ⟨α, β, by omega⟩ (by omega)

end GTiling

end Tiling.Rect2
