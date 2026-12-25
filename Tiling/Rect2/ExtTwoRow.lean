module

public import Tiling.Rect2.ExtStair
import Lean.Elab.Tactic.Omega

/-!
# The extraction lemma: the case of complete rows at every turn

Suppose that at every turn of a stair both rows of cells next to the line belong to `D`
throughout the union of the two intervals. Select in each run `j` the column `t_j` (the largest
unmatched index, or `m - 1`), with the cell column `q_j = A_j + r (t_j + 1) - 1`, and travel from
the lower anchor to `q₀`, up through each run at `q_j`, along each turn from `q_{j-1}` to `q_j`,
and finally to the upper anchor. This writes `B_k` as `B₀` times a word
`U₀ W₀ U₁ ⋯ W_{k-1} U_k` in the letters `Z_c`, where `W_j` consists of the complete tiles `T` met
in the column `q_j` (`GTiling.vtravel`), `U₀` and `U_k` contain no letter of the color of the end
run (`GTiling.end_word`), and no `U_j` contains a letter of the color of the run below the turn
before one of the color of the run above it (`GTiling.turn_step`). Since `B_k = B₀ Z_{c₀}^{L₀} ⋯`
and irreducible positive words are normal forms (`FP.zw_inj`), a good marking of the word has the
marks `c₀^{L₀} ⋯ c_{k-1}^{L_{k-1}}`, and the counting argument (`select`) gives a run `j` whose
column `q_j` consists of exactly `L_j` complete tiles `T` of the color `c_j`. These are the
proposed tiles of the column `t_j`; by the choice of `t_j`, the whole run is matched, and its
interfaces carry the prescribed values (`GTiling.two_row_case`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling FP

variable {m n r s : Nat} {D : Cell → Prop}

/-! ### Colors in `[0, r)` -/

theorem zw_mod {r n : Nat} (g : FP r n) (s : Nat) (u : List Int) :
    g.zw s (u.map (· % (r : Int))) = g.zw s u := by
  induction u generalizing g with
  | nil => rfl
  | cons c u ih =>
    rw [List.map_cons, zw_cons, zw_cons, ih, qz_congr_c g (c := c % (r : Int)) (c' := c)
      (Int.emod_emod c r)]

theorem canon_mod (hr : 0 < r) {c : Int} : 0 ≤ c % (r : Int) ∧ c % (r : Int) < r :=
  ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

theorem canon_zexp (hr : 0 < r) (n : Nat) (s' : Int) (w : List (Int × Int)) :
    Canon r (zexp r n s' w) := fun c hc => by
  obtain ⟨x, _, rfl⟩ := mem_zexp hc
  exact canon_mod hr

theorem canon_map_mod (hr : 0 < r) (u : List Int) : Canon r (u.map (· % (r : Int))) :=
  fun c hc => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
    exact canon_mod hr

theorem canon_append {u v : List Int} (hu : Canon r u) (hv : Canon r v) : Canon r (u ++ v) :=
  fun c hc => by
    rcases List.mem_append.mp hc with h | h
    · exact hu c h
    · exact hv c h

theorem canon_pw (U W : Nat → List Int) (hU : ∀ i, Canon r (U i)) (hW : ∀ i, Canon r (W i)) :
    ∀ k, Canon r (pw U W k)
  | 0 => fun _ hc => absurd hc List.not_mem_nil
  | k + 1 => canon_append (canon_append (canon_pw U W hU hW k) (hU k)) (hW k)

theorem canon_tw (hr : 0 < r) (A : Nat → Int) (L : Nat → Nat) :
    ∀ k, Canon r (tword (fun j => A j % (r : Int)) L k)
  | 0 => fun c hc => absurd hc List.not_mem_nil
  | k + 1 => canon_append (canon_tw hr A L k) (fun c hc => by
      rw [(List.mem_replicate.mp hc).2]; exact canon_mod hr)

namespace GTiling

variable (T : GTiling m n r s D)

/-- Horizontal travel between two cell columns, to the east or to the west. -/
theorem htravel_between (hmr : m ≠ r) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    {y y' : Int} (hy : y' = y ∨ y' = y - 1) (x₁ x₂ : Int)
    (hrow : ∀ x, min x₁ x₂ ≤ x → x ≤ max x₁ x₂ → D (x, y')) :
    ∃ H : List (Int × Int), T.pread x₂ y = (T.pread x₁ y).qw H ∧
      (∀ ℓ, ℓ ∈ H → NoCross T.placed ℓ.1 y') ∧
      (x₁ < x₂ → (H.map (·.1)).Pairwise (· < ·) ∧ ∀ ℓ, ℓ ∈ H → x₁ < ℓ.1 ∧ ℓ.1 ≤ x₂) ∧
      (x₂ < x₁ → (H.map (·.1)).Pairwise (· > ·) ∧ ∀ ℓ, ℓ ∈ H → x₂ < ℓ.1 ∧ ℓ.1 ≤ x₁) := by
  by_cases h : x₁ ≤ x₂
  · obtain ⟨w, hw1, hw2, hw3⟩ := T.htravel hmr hm hn hr hs hy x₁ (x₂ - x₁).toNat
      (fun x h1 h2 => hrow x (by omega) (by omega))
    rw [show x₁ + ((x₂ - x₁).toNat : Int) = x₂ by omega] at hw1
    refine ⟨w, hw1, fun ℓ hℓ => (hw3 ℓ hℓ).2.2, fun _ => ⟨hw2, fun ℓ hℓ => ?_⟩,
      fun h' => absurd h' (by omega)⟩
    have := hw3 ℓ hℓ
    exact ⟨this.1, by omega⟩
  · obtain ⟨w, hw1, hw2, hw3⟩ := T.htravel_west hmr hm hn hr hs hy x₂ (x₁ - x₂).toNat
      (fun x h1 h2 => hrow x (by omega) (by omega))
    rw [show x₂ + ((x₁ - x₂).toNat : Int) = x₁ by omega] at hw1
    refine ⟨w, hw1, fun ℓ hℓ => (hw3 ℓ hℓ).2.2, fun h' => absurd h' (by omega),
      fun _ => ⟨hw2, fun ℓ hℓ => ?_⟩⟩
    have := hw3 ℓ hℓ
    exact ⟨this.1, by omega⟩

/-- One turn of a stair: from the selected column `q₀` of the run below the line `y` (left end
`A₀`) to the selected column `q₁` of the run above it (left end `A₁`), the turn word, framed by
the partial tiles at `q₀` and `q₁`, contains no letter of the color of `A₀` before a letter of the
color of `A₁`. -/
theorem turn_step (hmr : m ≠ r) (hcop : Nat.Coprime m r) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r)
    (hs : 0 < s) {A₀ A₁ y : Int} {t₀ t₁ : Nat} (ht₀ : t₀ < m) (ht₁ : t₁ < m)
    (hmA : (m : Int) ∣ A₁ - A₀) (hne : A₁ ≠ A₀) (h1 : A₁ - A₀ < m * r) (h2 : A₀ - A₁ < m * r)
    (hrow : ∀ x, min A₀ A₁ ≤ x → x < max A₀ A₁ + m * r → D (x, y) ∧ D (x, y - 1))
    (hgen₀ : ∀ c : Nat, t₀ < c → c < m → (r, s, (A₀ + r * c, y - s)) ∈ T.placed)
    (hgen₁ : ∀ c : Nat, t₁ < c → c < m → (r, s, (A₁ + r * c, y)) ∈ T.placed)
    (P₀ P₁ : List (Int × Int))
    (hP₀ : ∀ ℓ, ℓ ∈ P₀ → StraddleT T.placed r s (A₀ + r * (t₀ + 1) - 1) y ℓ.1)
    (hP₀l : P₀.length ≤ 1)
    (hP₁ : ∀ ℓ, ℓ ∈ P₁ → StraddleT T.placed r s (A₁ + r * (t₁ + 1) - 1) y ℓ.1)
    (hP₁l : P₁.length ≤ 1) :
    ∃ H : List (Int × Int),
      T.pread (A₁ + r * (t₁ + 1) - 1) y = (T.pread (A₀ + r * (t₀ + 1) - 1) y).qw H ∧
      (P₀ ++ H ++ P₁).Pairwise
        (fun ℓ ℓ' => ¬ (ℓ.1 % (r : Int) = A₀ % r ∧ ℓ'.1 % (r : Int) = A₁ % r)) := by
  have hrt₀ : (r : Int) * (t₀ + 1) ≤ r * m :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hrt₁ : (r : Int) * (t₁ + 1) ≤ r * m :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hr0 : (r : Int) ≤ r * (t₀ + 1) := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ t₀ + 1 by omega)
      (show (0 : Int) ≤ r by omega)
    rwa [Int.mul_one] at this
  have hr1 : (r : Int) ≤ r * (t₁ + 1) := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ t₁ + 1 by omega)
      (show (0 : Int) ≤ r by omega)
    rwa [Int.mul_one] at this
  have hmr' : (r : Int) * m = m * r := Int.mul_comm _ _
  by_cases hlr : A₀ < A₁
  · -- the run below is the left run: use the row below the line
    obtain ⟨H, hH1, hH2, hH3, hH4⟩ := T.htravel_between hmr hm hn hr hs (y := y) (y' := y - 1)
      (Or.inr rfl) (A₀ + r * (t₀ + 1) - 1) (A₁ + r * (t₁ + 1) - 1)
      (fun x h3 h4 => (hrow x (by omega) (by omega)).2)
    refine ⟨H, hH1, ?_⟩
    exact T.turn_word hcop hm hr (Or.inr rfl) hlr hmA (by omega) ht₀ ht₁ rfl rfl
      (fun x h3 h4 => (hrow x (by omega) (by omega)).2)
      (fun c h3 h4 => ⟨y - s, hgen₀ c h3 h4, by omega, by omega⟩)
      P₀ H P₁ hP₀ hP₀l hP₁ hP₁l hH2 hH3 hH4
  · -- the run above is the left run: use the row above the line and reverse the word
    have hlr' : A₁ < A₀ := by omega
    obtain ⟨H, hH1, hH2, hH3, hH4⟩ := T.htravel_between hmr hm hn hr hs (y := y) (y' := y)
      (Or.inl rfl) (A₀ + r * (t₀ + 1) - 1) (A₁ + r * (t₁ + 1) - 1)
      (fun x h3 h4 => (hrow x (by omega) (by omega)).1)
    refine ⟨H, hH1, ?_⟩
    have hmA' : (m : Int) ∣ A₀ - A₁ := by
      have := Int.dvd_neg.mpr hmA
      rwa [show -(A₁ - A₀) = A₀ - A₁ by omega] at this
    have hrev := T.turn_word hcop hm hr (Or.inl rfl) hlr' hmA' (by omega) ht₁ ht₀ rfl rfl
      (fun x h3 h4 => (hrow x (by omega) (by omega)).1)
      (fun c h3 h4 => ⟨y, hgen₁ c h3 h4, Int.le_refl _, by omega⟩)
      P₁.reverse H.reverse P₀.reverse
      (fun ℓ hℓ => hP₁ ℓ (List.mem_reverse.mp hℓ)) (by rw [List.length_reverse]; exact hP₁l)
      (fun ℓ hℓ => hP₀ ℓ (List.mem_reverse.mp hℓ)) (by rw [List.length_reverse]; exact hP₀l)
      (fun ℓ hℓ => hH2 ℓ (List.mem_reverse.mp hℓ))
      (fun h => by
        obtain ⟨hp, hb⟩ := hH4 h
        refine ⟨?_, fun ℓ hℓ => hb ℓ (List.mem_reverse.mp hℓ)⟩
        rw [List.map_reverse, List.pairwise_reverse]
        exact hp)
      (fun h => by
        obtain ⟨hp, hb⟩ := hH3 h
        refine ⟨?_, fun ℓ hℓ => hb ℓ (List.mem_reverse.mp hℓ)⟩
        rw [List.map_reverse, List.pairwise_reverse]
        exact hp)
    rw [← List.reverse_append, ← List.reverse_append, List.pairwise_reverse,
      ← List.append_assoc] at hrev
    exact hrev.imp (fun h h' => h ⟨h'.2, h'.1⟩)

end GTiling

end Tiling.Rect2
