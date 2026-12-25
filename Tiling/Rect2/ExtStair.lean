module

public import Tiling.Rect2.ExtTurn
import Lean.Elab.Tactic.Omega

/-!
# Runs of a stair: matched columns, prescribed values, and anchors from actual runs

* `Matched T A L y₀ i c`: all proposed tiles of the column `c` of the run `i` occur in the tiling.
* `exists_sel`: in each run one selects the largest unmatched column index, or `m - 1` if every
  column is matched; all larger indices are matched, and if the selected column is matched, the
  whole run is.
* `pval_eq_zw`: the prescribed values are the values of the *target word*
  `tword c L i = c₀^{L₀} ⋯ c_{i-1}^{L_{i-1}}` with the colors `c_j = A j mod r`; this word is
  irreducible (`irred_tw`) when consecutive colors differ and `0 < L_j < n`.
* `norm₂_run_bottom`, `norm₂_run_top`: the normalized label is constant along the bottom and the
  top of a row of `m` actual tiles `T`.
* `anchor_of_top`, `anchor_of_bottom`: the top or the bottom of an actual run is an anchor for an
  adjacent run.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling FP

/-! ### Selection of a column -/

theorem exists_last_not (P : Nat → Prop) : ∀ M : Nat, (∃ c, c < M ∧ ¬ P c) →
    ∃ t, t < M ∧ ¬ P t ∧ ∀ c, t < c → c < M → P c := by
  intro M
  induction M with
  | zero => intro ⟨c, hc, _⟩; omega
  | succ M ih =>
    intro ⟨c, hc, hpc⟩
    by_cases hM : P M
    · obtain ⟨t, ht, hpt, hall⟩ := ih ⟨c, by
        apply Classical.byContradiction; intro h; exact hpc (by rw [show c = M by omega]; exact hM),
        hpc⟩
      refine ⟨t, by omega, hpt, fun c' h1 h2 => ?_⟩
      by_cases e : c' = M
      · rw [e]; exact hM
      · exact hall c' h1 (by omega)
    · exact ⟨M, by omega, hM, fun c' h1 h2 => absurd h2 (by omega)⟩

/-- The selected column: all larger indices satisfy `P`, and if it satisfies `P`, all do. -/
theorem exists_sel (P : Nat → Prop) {M : Nat} (hM : 0 < M) :
    ∃ t, t < M ∧ (∀ c, t < c → c < M → P c) ∧ (P t → ∀ c, c < M → P c) := by
  by_cases h : ∀ c, c < M → P c
  · exact ⟨M - 1, by omega, fun c h1 h2 => h c h2, fun _ => h⟩
  · obtain ⟨t, ht, hpt, hall⟩ := exists_last_not P M (by
      apply Classical.byContradiction
      intro h'
      apply h
      intro c hc
      apply Classical.byContradiction
      intro hpc
      exact h' ⟨c, hc, hpc⟩)
    exact ⟨t, ht, hall, fun hp => absurd hp hpt⟩

variable {m n r s : Nat} {D : Cell → Prop}

/-- The column `c` of the run `i` is matched: all its proposed tiles occur in the tiling. -/
def Matched (T : GTiling m n r s D) (A : Nat → Int) (L : Nat → Nat) (y₀ : Int) (i c : Nat) :
    Prop :=
  ∀ l, l < L i → (r, s, (A i + r * c, ord s y₀ L i + s * l)) ∈ T.placed

/-! ### The target word -/

theorem pval_eq_zw (s : Nat) (B₀ : FP r n) (A : Nat → Int) (L : Nat → Nat) :
    ∀ i, pval s B₀ A L i = B₀.zw s (tword (fun j => A j % (r : Int)) L i) := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pval_succ, ih]
    show _ = B₀.zw s (tword (fun j => A j % (r : Int)) L i ++
      List.replicate (L i) (A i % (r : Int)))
    rw [zw_append, zw_replicate]
    exact qz_congr_c _ (by rw [Int.emod_emod]) _

theorem tword_getLast (c : Nat → Int) (L : Nat → Nat) {i : Nat} (hL : 0 < L i) :
    (tword c L (i + 1)).getLast? = some (c i) :=
  getLast?_append_replicate _ hL _

theorem tword_getLast_zero (c : Nat → Int) (L : Nat → Nat) : (tword c L 0).getLast? = none := rfl

/-- Appending a block of fewer than `n` letters different from the last letter keeps a word
irreducible. -/
theorem irred_append_block {n : Nat} {u : List Int} {L : Nat} {c : Int} (hu : Irred n u)
    (hl : u.getLast? ≠ some c) (hL : 0 < L) (hLn : L < n) :
    Irred n (u ++ List.replicate L c) := by
  intro x y c' e
  have hlen := congrArg List.length e
  simp only [List.length_append, List.length_replicate] at hlen
  have hget : ∀ p, x.length ≤ p → p < x.length + n →
      (u ++ List.replicate L c)[p]? = some c' := by
    intro p h1 h2
    rw [e, List.append_assoc, List.getElem?_append_right h1,
      List.getElem?_append_left (by rw [List.length_replicate]; omega), List.getElem?_replicate,
      ite_eq_left (by omega)]
  by_cases hin : x.length + n ≤ u.length
  · apply hu x (y.take (u.length - x.length - n)) c'
    have h3 : List.take u.length (x ++ List.replicate n c' ++ y) =
        x ++ List.replicate n c' ++ y.take (u.length - x.length - n) := by
      have hl : u.length = (x ++ List.replicate n c').length + (u.length - x.length - n) := by
        simp only [List.length_append, List.length_replicate]; omega
      conv => lhs; rw [hl]
      rw [List.take_length_add_append]
    have := congrArg (List.take u.length) e
    rw [List.take_left' rfl, h3] at this
    exact this
  · have h1 := hget (u.length - 1) (by omega) (by omega)
    have h2 := hget u.length (by omega) (by omega)
    rw [List.getElem?_append_left (by omega)] at h1
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_replicate,
      ite_eq_left hL] at h2
    apply hl
    rw [List.getLast?_eq_getElem?, h1, ← Option.some.inj h2]

theorem irred_tw {n : Nat} (hn : 0 < n) (c : Nat → Int) (L : Nat → Nat) :
    ∀ k, (∀ i, i < k → 0 < L i ∧ L i < n) → (∀ i, i + 1 < k → c i ≠ c (i + 1)) →
      Irred n (tword c L k) := by
  intro k
  induction k with
  | zero =>
    intro _ _ x y c' e
    have := congrArg List.length e
    simp only [tword, List.length_nil, List.length_append, List.length_replicate] at this
    omega
  | succ k ih =>
    intro hL hc
    apply irred_append_block (ih (fun i hi => hL i (by omega)) (fun i hi => hc i (by omega)))
    · cases k with
      | zero => rw [tword_getLast_zero]; simp
      | succ k =>
        rw [tword_getLast c L (hL k (by omega)).1]
        intro h
        exact hc k (by omega) (Option.some.inj h)
    · exact (hL k (by omega)).1
    · exact (hL k (by omega)).2

namespace GTiling

variable (T : GTiling m n r s D)

/-! ### Values along an actual run -/

theorem norm₂_run_bottom (hs : 0 < s) {a b : Int}
    (hrow : ∀ c, c < m → (r, s, (a + r * c, b)) ∈ T.placed) :
    ∀ c, c ≤ m → T.norm₂ (a + r * c) b = T.norm₂ a b := by
  intro c
  induction c with
  | zero => intro _; rw [Int.natCast_zero, Int.mul_zero, Int.add_zero]
  | succ c ih =>
    intro hc
    rw [← ih (by omega), ← T.norm₂_bottom (hrow c (by omega)) hs
      (x := a + r * ((c + 1 : Nat) : Int))
      (by rw [Int.natCast_add, Int.mul_add]; omega) (by rw [Int.natCast_add, Int.mul_add]; omega)]

theorem norm₂_run_top (hs : 0 < s) {a b : Int}
    (hrow : ∀ c, c < m → (r, s, (a + r * c, b)) ∈ T.placed) :
    ∀ c, c ≤ m → T.norm₂ (a + r * c) (b + s) = T.norm₂ a (b + s) := by
  intro c
  induction c with
  | zero => intro _; rw [Int.natCast_zero, Int.mul_zero, Int.add_zero]
  | succ c ih =>
    intro hc
    rw [← ih (by omega), ← T.norm₂_top (hrow c (by omega)) hs (x := a + r * ((c + 1 : Nat) : Int))
      (by rw [Int.natCast_add, Int.mul_add]; omega) (by rw [Int.natCast_add, Int.mul_add]; omega)]

end GTiling

/-! ### Anchors from actual runs -/

/-- The top of an actual row of `m` tiles `T` below the line `y` is an anchor for a run with left
end `A'` above it. -/
theorem anchor_of_top {T : GTiling m n r s D} {A A' y : Int} {B : FP r n}
    (hrow : ∀ c, c < m → (r, s, (A + r * c, y - s)) ∈ T.placed) (hmA : (m : Int) ∣ A - A')
    (h1 : A < A' + m * r) (h2 : A' < A + m * r) (hval : T.norm₂ A y = B)
    (hsup : ∀ x, A' ≤ x → x < A' + m * r → D (x, y - 1)) : Anchor T A' y B :=
  ⟨A, false, false, hmA, h1, by simp only [Bool.false_eq_true, ite_false]; exact h2,
    fun h => absurd h (by decide), fun _ => by simpa using hrow, hval, by simpa using hsup⟩

/-- The bottom of an actual row of `m` tiles `T` above the line `y` is an anchor for a run with
left end `A'` below it. -/
theorem anchor_of_bottom {T : GTiling m n r s D} {A A' y : Int} {B : FP r n}
    (hrow : ∀ c, c < m → (r, s, (A + r * c, y)) ∈ T.placed) (hmA : (m : Int) ∣ A - A')
    (h1 : A < A' + m * r) (h2 : A' < A + m * r) (hval : T.norm₂ A y = B)
    (hsup : ∀ x, A' ≤ x → x < A' + m * r → D (x, y)) : Anchor T A' y B :=
  ⟨A, true, false, hmA, h1, by simp only [Bool.false_eq_true, ite_false]; exact h2,
    fun h => absurd h (by decide), fun _ => by simpa using hrow, hval, by simpa using hsup⟩

end Tiling.Rect2
