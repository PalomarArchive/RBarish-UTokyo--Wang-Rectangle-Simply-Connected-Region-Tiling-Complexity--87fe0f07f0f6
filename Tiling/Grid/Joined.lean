module

public import Tiling.Grid.Defs
import Lean.Elab.Tactic.Omega

/-!
# Paths of adjacent cells

Basic facts about `Joined`: it is transitive, symmetric between cells of the set, and
monotone in the set; straight walks along a row or a column; and a certificate of
connectedness by ranks: if every cell of a set other than a root has an adjacent cell of the
set with a smaller rank, the set is connected.
-/

@[expose] public section

namespace Tiling

theorem Adjacent.symm {c d : Cell} (h : Adjacent c d) : Adjacent d c := by
  unfold Adjacent at h ⊢
  omega

theorem Joined.trans {S : Cell → Prop} {a b c : Cell} (h1 : Joined S a b) (h2 : Joined S b c) :
    Joined S a c := by
  induction h2 with
  | refl => exact h1
  | step _ adj mem ih => exact .step ih adj mem

theorem Joined.mono {S S' : Cell → Prop} (hS : ∀ c, S c → S' c) {a b : Cell}
    (h : Joined S a b) : Joined S' a b := by
  induction h with
  | refl => exact .refl _
  | step _ adj mem ih => exact .step ih adj (hS _ mem)

/-- The end of a path from a cell of the set is in the set. -/
theorem Joined.mem {S : Cell → Prop} {a b : Cell} (h : Joined S a b) (ha : S a) : S b := by
  cases h with
  | refl => exact ha
  | step _ _ mem => exact mem

theorem Joined.single {S : Cell → Prop} {a b : Cell} (adj : Adjacent a b) (hb : S b) :
    Joined S a b := .step (.refl a) adj hb

theorem Joined.symm {S : Cell → Prop} {a b : Cell} (h : Joined S a b) (ha : S a) :
    Joined S b a := by
  induction h with
  | refl => exact .refl _
  | @step d e path adj mem ih =>
    exact (Joined.single adj.symm (path.mem ha)).trans ih

/-- A walk to the east along a row. -/
theorem joined_east (S : Cell → Prop) (x y : Int) (k : Nat)
    (h : ∀ i : Nat, 1 ≤ i → i ≤ k → S (x + i, y)) : Joined S (x, y) (x + k, y) := by
  induction k with
  | zero => simpa using Joined.refl (S := S) (x, y)
  | succ k ih =>
    refine .step (ih (fun i h1 h2 => h i h1 (by omega))) ?_ (h (k + 1) (by omega) (by omega))
    unfold Adjacent
    dsimp only
    omega

/-- A walk to the west along a row. -/
theorem joined_west (S : Cell → Prop) (x y : Int) (k : Nat)
    (h : ∀ i : Nat, 1 ≤ i → i ≤ k → S (x - i, y)) : Joined S (x, y) (x - k, y) := by
  induction k with
  | zero => simpa using Joined.refl (S := S) (x, y)
  | succ k ih =>
    refine .step (ih (fun i h1 h2 => h i h1 (by omega))) ?_ (h (k + 1) (by omega) (by omega))
    unfold Adjacent
    dsimp only
    omega

/-- A walk to the south along a column. -/
theorem joined_south (S : Cell → Prop) (x y : Int) (k : Nat)
    (h : ∀ i : Nat, 1 ≤ i → i ≤ k → S (x, y + i)) : Joined S (x, y) (x, y + k) := by
  induction k with
  | zero => simpa using Joined.refl (S := S) (x, y)
  | succ k ih =>
    refine .step (ih (fun i h1 h2 => h i h1 (by omega))) ?_ (h (k + 1) (by omega) (by omega))
    unfold Adjacent
    dsimp only
    omega

/-- A walk to the north along a column. -/
theorem joined_north (S : Cell → Prop) (x y : Int) (k : Nat)
    (h : ∀ i : Nat, 1 ≤ i → i ≤ k → S (x, y - i)) : Joined S (x, y) (x, y - k) := by
  induction k with
  | zero => simpa using Joined.refl (S := S) (x, y)
  | succ k ih =>
    refine .step (ih (fun i h1 h2 => h i h1 (by omega))) ?_ (h (k + 1) (by omega) (by omega))
    unfold Adjacent
    dsimp only
    omega

/-- **Connectedness from ranks.** If every cell of `S` other than the root `r` has an adjacent
cell of `S` with a smaller rank, every cell of `S` is joined to the root within `S`. -/
theorem joined_root_of_rank (S : Cell → Prop) (r : Cell) (rank : Cell → Nat)
    (h : ∀ c, S c → c ≠ r → ∃ c', S c' ∧ Adjacent c' c ∧ rank c' < rank c) :
    ∀ c, S c → Joined S r c := by
  have key : ∀ n c, rank c ≤ n → S c → Joined S r c := by
    intro n
    induction n with
    | zero =>
      intro c hn hc
      by_cases hcr : c = r
      · subst hcr; exact .refl _
      · obtain ⟨c', _, _, hlt⟩ := h c hc hcr
        omega
    | succ n ih =>
      intro c hn hc
      by_cases hcr : c = r
      · subst hcr; exact .refl _
      · obtain ⟨c', hc', adj, hlt⟩ := h c hc hcr
        exact .step (ih c' (by omega) hc') adj hc
  intro c hc
  exact key (rank c) c (Nat.le_refl _) hc

theorem connected_of_rank (S : Cell → Prop) (r : Cell) (hr : S r) (rank : Cell → Nat)
    (h : ∀ c, S c → c ≠ r → ∃ c', S c' ∧ Adjacent c' c ∧ rank c' < rank c) : Connected S := by
  intro c d hc hd
  have h1 := joined_root_of_rank S r rank h c hc
  have h2 := joined_root_of_rank S r rank h d hd
  exact (h1.symm hr).trans h2

/-- A set all of whose cells are joined to one of its cells is connected. -/
theorem connected_of_joined_root (S : Cell → Prop) (r : Cell) (hr : S r)
    (h : ∀ c, S c → Joined S r c) : Connected S := by
  intro c d hc hd
  exact ((h c hc).symm hr).trans (h d hd)

end Tiling
