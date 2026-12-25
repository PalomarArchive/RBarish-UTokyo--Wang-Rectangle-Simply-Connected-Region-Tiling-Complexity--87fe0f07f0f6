module

public import Tiling.Rect2.ExtField
import Lean.Elab.Tactic.Omega

/-!
# Vertical travel up a cell column

Going up the cell column `q` from the line `Y` to the line `Y + s L` (all cells in `D`), the
reading `p_y(q)` does not change inside a tile `R` and is multiplied by `Q_c` per unit inside a
tile `T` of color `c`. Hence (`GTiling.vtravel`)

  `p_{Y + s L}(q) = p_Y(q) · (bottom partial) · Z_{a₁} ⋯ Z_{a_j} · (top partial)`,

where `a₁, …, a_j` are the left sides of the complete tiles `T` met in the column between the
two lines (`j ≤ L`), and each partial is either empty or a single letter `Q_p^e` for a tile `T`
that straddles the corresponding line at the column `q` and whose right side is at `p`
(`StraddleT`). If `j = L`, then there are no partial tiles and the complete tiles are the tiles
`T` at `(a_l, Y + s l)`.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling FP

/-- A tile `T = r × s` of `placed` straddles the horizontal line `y` at the cell column `q`, and its
right side is at the abscissa `p`. -/
def StraddleT (placed : List (Nat × Nat × Cell)) (r s : Nat) (q y p : Int) : Prop :=
  ∃ a b : Int, (r, s, (a, b)) ∈ placed ∧ a ≤ q ∧ q < a + r ∧ b < y ∧ y < b + s ∧ p = a + r

namespace GTiling

variable {m n r s : Nat} {D : Cell → Prop} (T : GTiling m n r s D)

/-- Vertical travel from a line that no tile straddles at the column `q`. -/
theorem vtravel_aux (hmr : m ≠ r) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (q Y' : Int) : ∀ (d : Nat) (z : Int), z + d = Y' → (∀ z', z ≤ z' → z' < Y' → D (q, z')) →
      NoStraddle T.placed q z →
      ∃ (W : List Int) (tp : List (Int × Int)),
        T.pread q Y' = ((T.pread q z).zw s W).qw tp ∧
        (∀ ℓ, ℓ ∈ tp → StraddleT T.placed r s q Y' ℓ.1) ∧ tp.length ≤ 1 ∧
        W.length * s ≤ d ∧
        (W.length * s = d → tp = [] ∧ ∀ l, l < W.length → ∃ a, W[l]? = some a ∧
          (r, s, (a, z + (s : Int) * l)) ∈ T.placed ∧ a ≤ q ∧ q < a + r) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro z hz hcol hns
    by_cases hd : d = 0
    · subst hd
      refine ⟨[], [], by rw [← hz, Int.natCast_zero, Int.add_zero]; rfl, fun ℓ h => absurd h
        List.not_mem_nil, Nat.zero_le _, by simp, fun _ => ⟨rfl, fun l hl => absurd hl
        (Nat.not_lt_zero _)⟩⟩
    obtain ⟨t, ht, hc⟩ := T.exists_tile (hcol z (Int.le_refl _) (by omega))
    obtain ⟨a, b, et | et⟩ := T.tile_cases ht <;> subst et
    · -- a tile `R`
      have c := covers_d hc
      have hb : b = z := by
        apply Classical.byContradiction
        intro hne
        exact hns ⟨_, ht, covers_mk c.1 c.2.1 (by omega) (by omega), hc⟩
      subst hb
      have e0 : T.pread q b = T.norm₂ a b := by rw [T.pread_above ht hc, tread_R T a b _ hmr]
      by_cases hnd : n ≤ d
      · have hns2 : NoStraddle T.placed q (b + n) := by
          rintro ⟨t', ht', c1, c2⟩
          have := T.tile_eq ht ht' (covers_mk c.1 c.2.1 (by omega) (by omega)) c1
          subst this
          have := covers_d c2
          omega
        obtain ⟨W, tp, h1, h2, h3, h4, h5⟩ := ih (d - n) (by omega) (b + n) (by omega)
          (fun z' hz1 hz2 => hcol z' (by omega) hz2) hns2
        have e1 : T.pread q (b + n) = T.norm₂ a b := by
          rw [T.pread_below hmr hm hn hr hs ht (covers_mk c.1 c.2.1 (by omega) (by omega)),
            tread_R T a b _ hmr]
        refine ⟨W, tp, by rw [h1, e1, e0], h2, h3, by omega, fun h => ?_⟩
        exfalso
        omega
      · refine ⟨[], [], ?_, fun ℓ h => absurd h List.not_mem_nil, Nat.zero_le _, by simp,
          fun h => ?_⟩
        · rw [T.pread_above ht (covers_mk c.1 c.2.1 (by omega) (by omega)), tread_R T a b _ hmr,
            ← e0]
          rfl
        · exfalso
          simp at h
          omega
    · -- a tile `T`
      have c := covers_d hc
      have hb : b = z := by
        apply Classical.byContradiction
        intro hne
        exact hns ⟨_, ht, covers_mk c.1 c.2.1 (by omega) (by omega), hc⟩
      subst hb
      have e0 : T.pread q b = T.norm₂ a b := by
        rw [T.pread_above ht hc, tread_T, Int.sub_self, qz_zero]
      by_cases hsd : s ≤ d
      · have hns2 : NoStraddle T.placed q (b + s) := by
          rintro ⟨t', ht', c1, c2⟩
          have := T.tile_eq ht ht' (covers_mk c.1 c.2.1 (by omega) (by omega)) c1
          subst this
          have := covers_d c2
          omega
        obtain ⟨W, tp, h1, h2, h3, h4, h5⟩ := ih (d - s) (by omega) (b + s) (by omega)
          (fun z' hz1 hz2 => hcol z' (by omega) hz2) hns2
        have e1 : T.pread q (b + s) = (T.pread q b).qz a s := by
          rw [T.pread_below hmr hm hn hr hs ht (covers_mk c.1 c.2.1 (by omega) (by omega)),
            tread_T, e0]
          congr 1
          omega
        refine ⟨a :: W, tp, by rw [h1, e1]; rfl, h2, h3, ?_, fun h => ?_⟩
        · rw [List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
        · rw [List.length_cons, Nat.add_mul, Nat.one_mul] at h
          obtain ⟨h6, h7⟩ := h5 (by omega)
          refine ⟨h6, fun l hl => ?_⟩
          cases l with
          | zero =>
            refine ⟨a, rfl, ?_, c.1, c.2.1⟩
            rw [Int.natCast_zero, Int.mul_zero, Int.add_zero]
            exact ht
          | succ l =>
            obtain ⟨a', h8, h9, h10, h11⟩ := h7 l (by rw [List.length_cons] at hl; omega)
            refine ⟨a', h8, ?_, h10, h11⟩
            rw [show b + (s : Int) * ((l + 1 : Nat) : Int) = b + s + s * l by
              rw [Int.natCast_add, Int.mul_add]; omega]
            exact h9
      · refine ⟨[], [(a + r, d)], ?_, ?_, by simp, by simp, fun h => ?_⟩
        · rw [T.pread_above ht (covers_mk c.1 c.2.1 (by omega) (by omega)), tread_T, ← hz,
            show b + (d : Int) - b = d by omega, ← e0]
          show _ = ((T.pread q b).zw s []).qz (a + r) d
          rw [zw_nil]
          exact qz_congr_c _ (by rw [Int.add_emod_right]) _
        · intro ℓ hℓ
          rw [List.mem_singleton] at hℓ
          rw [hℓ]
          exact ⟨a, b, ht, c.1, c.2.1, by omega, by omega, rfl⟩
        · exfalso
          simp at h
          omega

/-- Vertical travel up the cell column `q` from the line `Y` to the line `Y + s L`. -/
theorem vtravel (hmr : m ≠ r) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (q Y : Int) (L : Nat) (hL : 0 < L) (hcol : ∀ z, Y ≤ z → z < Y + s * L → D (q, z)) :
    ∃ (bp : List (Int × Int)) (W : List Int) (tp : List (Int × Int)),
      T.pread q (Y + s * L) = (((T.pread q Y).qw bp).zw s W).qw tp ∧
      (∀ ℓ, ℓ ∈ bp → StraddleT T.placed r s q Y ℓ.1) ∧ bp.length ≤ 1 ∧
      (∀ ℓ, ℓ ∈ tp → StraddleT T.placed r s q (Y + s * L) ℓ.1) ∧ tp.length ≤ 1 ∧
      W.length ≤ L ∧
      (W.length = L → bp = [] ∧ tp = [] ∧ ∀ l, l < L → ∃ a, W[l]? = some a ∧
        (r, s, (a, Y + (s : Int) * l)) ∈ T.placed ∧ a ≤ q ∧ q < a + r) := by
  have hsL : (0 : Int) < s * L := Int.mul_pos (by omega) (by omega)
  by_cases hst : NoStraddle T.placed q Y
  · obtain ⟨W, tp, h1, h2, h3, h4, h5⟩ := T.vtravel_aux hmr hm hn hr hs q (Y + s * L) (s * L) Y
      (by rw [Int.natCast_mul]) hcol hst
    refine ⟨[], W, tp, by rw [h1]; rfl, fun ℓ h => absurd h List.not_mem_nil, by simp, h2, h3,
      ?_, fun h => ?_⟩
    · rw [Nat.mul_comm] at h4
      exact Nat.le_of_mul_le_mul_left h4 hs
    · obtain ⟨h6, h7⟩ := h5 (by rw [h, Nat.mul_comm])
      exact ⟨rfl, h6, fun l hl => h7 l (by omega)⟩
  · have hst' : ∃ t, t ∈ T.placed ∧ Covers t (q, Y - 1) ∧ Covers t (q, Y) :=
      Classical.byContradiction fun h => hst h
    obtain ⟨t, ht, hc1, hc2⟩ := hst'
    obtain ⟨a, b, et | et⟩ := T.tile_cases ht <;> subst et
    · -- a tile `R` straddles the line `Y`
      have c1 := covers_d hc1
      have c2 := covers_d hc2
      have e0 : T.pread q Y = T.norm₂ a b := by rw [T.pread_above ht hc2, tread_R T a b _ hmr]
      by_cases hbig : Y + s * L ≤ b + n
      · refine ⟨[], [], [], ?_, fun ℓ h => absurd h List.not_mem_nil, by simp,
          fun ℓ h => absurd h List.not_mem_nil, by simp, Nat.zero_le _, fun h => ?_⟩
        · rw [T.pread_below hmr hm hn hr hs ht (covers_mk c1.1 c1.2.1 (by omega) (by omega)),
            tread_R T a b _ hmr, ← e0]
          rfl
        · simp at h; omega
      · have hns2 : NoStraddle T.placed q (b + n) := by
          rintro ⟨t', ht', d1, d2⟩
          have := T.tile_eq ht ht' (covers_mk c1.1 c1.2.1 (by omega) (by omega)) d1
          subst this
          have := covers_d d2
          omega
        obtain ⟨W, tp, h1, h2, h3, h4, h5⟩ := T.vtravel_aux hmr hm hn hr hs q (Y + s * L)
          (Y + s * L - (b + n)).toNat (b + n) (by omega)
          (fun z' hz1 hz2 => hcol z' (by omega) hz2) hns2
        have e1 : T.pread q (b + n) = T.norm₂ a b := by
          rw [T.pread_below hmr hm hn hr hs ht (covers_mk c1.1 c1.2.1 (by omega) (by omega)),
            tread_R T a b _ hmr]
        refine ⟨[], W, tp, by rw [h1, e1, ← e0]; rfl, fun ℓ h => absurd h List.not_mem_nil,
          by simp, h2, h3, ?_, fun h => ?_⟩
        · have : W.length * s < s * L := by omega
          rw [Nat.mul_comm] at this
          exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left this)
        · exfalso
          rw [h] at h4
          have : L * s < s * L := by omega
          rw [Nat.mul_comm] at this
          exact Nat.lt_irrefl _ this
    · -- a tile `T` straddles the line `Y`
      have c1 := covers_d hc1
      have c2 := covers_d hc2
      have e0 : T.pread q Y = (T.norm₂ a b).qz a (Y - b) := by
        rw [T.pread_above ht hc2, tread_T]
      have hns2 : NoStraddle T.placed q (b + s) := by
        rintro ⟨t', ht', d1, d2⟩
        have := T.tile_eq ht ht' (covers_mk c1.1 c1.2.1 (by omega) (by omega)) d1
        subst this
        have := covers_d d2
        omega
      have hle : b + s ≤ Y + s * L := by
        have : (s : Int) ≤ s * L := by
          have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ L by omega)
            (show (0 : Int) ≤ s by omega)
          rw [Int.mul_one] at this
          exact this
        omega
      obtain ⟨W, tp, h1, h2, h3, h4, h5⟩ := T.vtravel_aux hmr hm hn hr hs q (Y + s * L)
        (Y + s * L - (b + s)).toNat (b + s) (by omega)
        (fun z' hz1 hz2 => hcol z' (by omega) hz2) hns2
      have e1 : T.pread q (b + s) = (T.pread q Y).qz (a + r) (b + s - Y) := by
        rw [T.pread_below hmr hm hn hr hs ht (covers_mk c1.1 c1.2.1 (by omega) (by omega)),
          tread_T, e0, qz_congr_c _ (c := a + r) (c' := a) (by rw [Int.add_emod_right]), qz_add]
        congr 1
        omega
      refine ⟨[(a + r, b + s - Y)], W, tp, by rw [h1, e1]; rfl, ?_, by simp, h2, h3, ?_,
        fun h => ?_⟩
      · intro ℓ hℓ
        rw [List.mem_singleton] at hℓ
        rw [hℓ]
        exact ⟨a, b, ht, c1.1, c1.2.1, by omega, by omega, rfl⟩
      · have : W.length * s < s * L := by omega
        rw [Nat.mul_comm] at this
        exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left this)
      · exfalso
        rw [h] at h4
        have : L * s < s * L := by omega
        rw [Nat.mul_comm] at this
        exact Nat.lt_irrefl _ this

end GTiling

end Tiling.Rect2
