module

public import Tiling.Grid.Joined
import Lean.Elab.Tactic.Omega

/-!
# Walks as lists

A walk is a list of cells in which consecutive entries are adjacent; it is closed if its first
and its last entry agree. This file provides the steps of a list, the evenness of the number of
steps of a closed list that cross between a set and its complement, the extraction of a walk
from a path `Joined S a b`, and some facts about paths: the last visit of a cell, a step across
the frontier of a set, straight walks along a row or a column, and unions of connected sets.

Points, the corners of cells, are pairs of integers as well; the lists of this file serve for
walks of points too.
-/

@[expose] public section

namespace Tiling.Topo

open Tiling

/-- A point of the grid, a corner of cells: the point `(X, Y)` is the north-west corner of the
cell `(X, Y)`, so that the cell `(x, y)` has the corners `(x, y)`, `(x + 1, y)`, `(x, y + 1)`
and `(x + 1, y + 1)`. -/
abbrev Point := Int × Int

/-- Two pairs of integers with equal coordinates are equal. -/
theorem pair_eq {a b a' b' : Int} (ha : a = a') (hb : b = b') :
    ((a, b) : Int × Int) = (a', b') := by
  subst ha; subst hb; rfl

/-! ## Steps of a list -/

/-- The steps of a list: the pairs of consecutive entries, in order. -/
def steps {α : Type} : List α → List (α × α)
  | a :: b :: l => (a, b) :: steps (b :: l)
  | _ => []

@[simp] theorem steps_nil {α : Type} : steps ([] : List α) = [] := rfl

@[simp] theorem steps_singleton {α : Type} (a : α) : steps [a] = [] := rfl

@[simp] theorem steps_cons_cons {α : Type} (a b : α) (l : List α) :
    steps (a :: b :: l) = (a, b) :: steps (b :: l) := rfl

/-- Both entries of a step are entries of the list. -/
theorem mem_of_mem_steps {α : Type} {l : List α} {s : α × α} (h : s ∈ steps l) :
    s.1 ∈ l ∧ s.2 ∈ l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    cases l with
    | nil => simp at h
    | cons b l =>
      rw [steps_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · have := ih h
        exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩

/-- The steps of two lists that are joined at a common entry `x`, the last entry of the first
list and the head of the second. -/
theorem steps_join {α : Type} {l : List α} {x : α} (hx : l.getLast? = some x) (m : List α) :
    steps (l ++ m) = steps l ++ steps (x :: m) := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    cases l with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hx
      subst hx
      cases m with
      | nil => simp
      | cons c m => simp
    | cons b l =>
      have hx' : (b :: l).getLast? = some x := by
        rw [List.getLast?_cons_cons] at hx; exact hx
      have e := ih hx'
      simp only [List.cons_append] at e ⊢
      rw [steps_cons_cons, e, steps_cons_cons, List.cons_append]

/-- The steps of a list, by positions. -/
theorem mem_steps_iff {α : Type} (l : List α) (s : α × α) :
    s ∈ steps l ↔ ∃ i, ∃ h : i + 1 < l.length, s = (l[i], l[i + 1]) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [steps_cons_cons, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨0, by simp, rfl⟩
        · exact ⟨i + 1, by simp at hi ⊢; omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        cases i with
        | zero => exact Or.inl rfl
        | succ i => exact Or.inr ⟨i, by simp at hi ⊢; omega, rfl⟩

/-- The number of steps of a list. -/
theorem length_steps {α : Type} (l : List α) : (steps l).length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [steps_cons_cons, List.length_cons, ih]
      simp

/-! ## Walks and closed lists -/

/-- A walk: consecutive entries of the list are adjacent. -/
def IsWalk (l : List (Int × Int)) : Prop := ∀ s ∈ steps l, Adjacent s.1 s.2

/-- A closed list: its first and its last entry agree (the empty list counts as closed). -/
def IsClosed {α : Type} (l : List α) : Prop := l.head? = l.getLast?

/-- Two walks that are joined at a common entry form a walk. -/
theorem IsWalk.join {l m : List (Int × Int)} {x : Int × Int} (hx : l.getLast? = some x)
    (hl : IsWalk l) (hm : IsWalk (x :: m)) : IsWalk (l ++ m) := by
  intro s hs
  rw [steps_join hx, List.mem_append] at hs
  rcases hs with hs | hs
  · exact hl s hs
  · exact hm s hs

/-- A walk extended at its start by an adjacent entry is a walk. -/
theorem IsWalk.cons {a b : Int × Int} {l : List (Int × Int)} (h : Adjacent a b)
    (hl : IsWalk (b :: l)) : IsWalk (a :: b :: l) := by
  intro s hs
  rw [steps_cons_cons, List.mem_cons] at hs
  rcases hs with rfl | hs
  · exact h
  · exact hl s hs

/-- A single entry is a walk. -/
theorem IsWalk.singleton (a : Int × Int) : IsWalk [a] := by
  intro s hs; simp at hs

/-- **Closed lists cross every set an even number of times.** Along a list, the number of steps
between a set `A` and its complement has the parity of the number of ends of the list in `A`;
for a closed list it is even. -/
theorem countP_change_add {α : Type} (A : α → Bool) (a : α) (l : List α) (b : α)
    (hb : (a :: l).getLast? = some b) :
    ((steps (a :: l)).countP (fun s => A s.1 != A s.2) + (if A a then 1 else 0) +
      (if A b then 1 else 0)) % 2 = 0 := by
  induction l generalizing a with
  | nil =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hb
    subst hb
    cases A a <;> simp
  | cons c l ih =>
    rw [List.getLast?_cons_cons] at hb
    have h := ih c hb
    rw [steps_cons_cons, List.countP_cons]
    have key : ∀ (p q r : Bool) (n : Nat),
        (n + (if q then 1 else 0) + (if r then 1 else 0)) % 2 = 0 →
        (n + (if (p != q) then 1 else 0) + (if p then 1 else 0) + (if r then 1 else 0)) % 2 =
          0 := by
      intro p q r n h; cases p <;> cases q <;> cases r <;> simp at h ⊢ <;> omega
    exact key (A a) (A c) (A b) _ h

/-- A closed list has an even number of steps between a set and its complement. -/
theorem countP_change_closed {α : Type} (A : α → Bool) {l : List α} (hl : IsClosed l) :
    (steps l).countP (fun s => A s.1 != A s.2) % 2 = 0 := by
  cases l with
  | nil => simp
  | cons a l =>
    unfold IsClosed at hl
    have hb : (a :: l).getLast? = some a := by rw [← hl]; rfl
    have := countP_change_add A a l a hb
    have key : ∀ (p : Bool) (n : Nat), (n + (if p then 1 else 0) + (if p then 1 else 0)) % 2 = 0 →
        n % 2 = 0 := by
      intro p n h; cases p <;> simp at h <;> omega
    exact key (A a) _ this

/-! ## Walks from paths -/

/-- A path `Joined S a b` gives a walk `a :: l` that ends at `b` and whose entries after the
first lie in `S`. -/
theorem Joined.exists_walk {S : Cell → Prop} {a b : Cell} (h : Joined S a b) :
    ∃ l : List Cell, (a :: l).getLast? = some b ∧ IsWalk (a :: l) ∧ ∀ c ∈ l, S c := by
  induction h with
  | refl => exact ⟨[], rfl, IsWalk.singleton _, by simp⟩
  | @step d e _ adj mem ih =>
    obtain ⟨l, hlast, hwalk, hmem⟩ := ih
    refine ⟨l ++ [e], ?_, ?_, ?_⟩
    · rw [← List.cons_append, List.getLast?_append]; simp
    · rw [← List.cons_append]
      apply IsWalk.join hlast hwalk
      exact IsWalk.cons adj (IsWalk.singleton e)
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hmem c hc
      · rw [List.mem_singleton] at hc; rw [hc]; exact mem

/-! ## Facts about paths -/

theorem Adjacent.ne {c d : Cell} (h : Adjacent c d) : c ≠ d := by
  intro e; subst e; unfold Adjacent at h; omega

/-- **The last visit of a cell.** A path from `d` to another cell `b` leaves `d` for the last
time to an adjacent cell `e`, from which it reaches `b` without returning to `d`. -/
theorem Joined.last_visit {S : Cell → Prop} {d b : Cell} (h : Joined S d b) (hb : b ≠ d) :
    ∃ e, Adjacent d e ∧ S e ∧ Joined (fun c => S c ∧ c ≠ d) e b := by
  induction h with
  | refl => exact absurd rfl hb
  | @step c b' path adj mem ih =>
    by_cases hc : c = d
    · subst hc
      exact ⟨b', adj, mem, .refl _⟩
    · obtain ⟨e, hde, he, hpath⟩ := ih hc
      exact ⟨e, hde, he, .step hpath adj ⟨mem, hb⟩⟩

/-- On a path from a cell with a property to a cell without it there is a step from a cell
with the property to a cell of the set without it. -/
theorem Joined.exists_frontier {S : Cell → Prop} (P : Cell → Prop) {a b : Cell}
    (h : Joined S a b) (ha : P a) (hb : ¬ P b) :
    ∃ d e, P d ∧ ¬ P e ∧ S e ∧ Adjacent d e := by
  induction h with
  | refl => exact absurd ha hb
  | @step d e _ adj mem ih =>
    by_cases hd : P d
    · exact ⟨d, e, hd, hb, mem, adj⟩
    · exact ih hd

/-- A path whose cells after the first have a property, starting at a cell with the property,
consists of cells with the property. -/
theorem Joined.mem_of_mem {S : Cell → Prop} {a b : Cell} (h : Joined S a b) (P : Cell → Prop)
    (hP : ∀ c, S c → P c) (ha : P a) : P b := by
  cases h with
  | refl => exact ha
  | step _ _ mem => exact hP _ mem

/-- A path stays in a set `T` if all its cells after the first that lie in `S` lie in `T`. -/
theorem Joined.restrict {S T : Cell → Prop} {a b : Cell} (h : Joined S a b)
    (hST : ∀ c, S c → T c) : Joined T a b := h.mono hST

/-- A walk along a row, in either direction. -/
theorem joined_row (S : Cell → Prop) (y x₁ x₂ : Int)
    (h : ∀ x, min x₁ x₂ ≤ x → x ≤ max x₁ x₂ → S (x, y)) : Joined S (x₁, y) (x₂, y) := by
  by_cases hle : x₁ ≤ x₂
  · have := joined_east S x₁ y (x₂ - x₁).toNat (by
      intro i h1 h2
      apply h <;> omega)
    have e : x₁ + ((x₂ - x₁).toNat : Int) = x₂ := by omega
    rw [e] at this; exact this
  · have := joined_west S x₁ y (x₁ - x₂).toNat (by
      intro i h1 h2
      apply h <;> omega)
    have e : x₁ - ((x₁ - x₂).toNat : Int) = x₂ := by omega
    rw [e] at this; exact this

/-- A walk along a column, in either direction. -/
theorem joined_col (S : Cell → Prop) (x y₁ y₂ : Int)
    (h : ∀ y, min y₁ y₂ ≤ y → y ≤ max y₁ y₂ → S (x, y)) : Joined S (x, y₁) (x, y₂) := by
  by_cases hle : y₁ ≤ y₂
  · have := joined_south S x y₁ (y₂ - y₁).toNat (by
      intro i h1 h2
      apply h <;> omega)
    have e : y₁ + ((y₂ - y₁).toNat : Int) = y₂ := by omega
    rw [e] at this; exact this
  · have := joined_north S x y₁ (y₁ - y₂).toNat (by
      intro i h1 h2
      apply h <;> omega)
    have e : y₁ - ((y₁ - y₂).toNat : Int) = y₂ := by omega
    rw [e] at this; exact this

/-- The union of two connected sets that contain adjacent cells is connected. -/
theorem connected_union {S T : Cell → Prop} (hS : Connected S) (hT : Connected T) {a b : Cell}
    (ha : S a) (hb : T b) (hab : Adjacent a b) : Connected (fun c => S c ∨ T c) := by
  have hSa : ∀ c, S c → Joined (fun c => S c ∨ T c) a c :=
    fun c hc => (hS a c ha hc).mono (fun _ h => Or.inl h)
  have hTa : ∀ c, T c → Joined (fun c => S c ∨ T c) a c :=
    fun c hc => (Joined.single hab (Or.inr hb)).trans ((hT b c hb hc).mono (fun _ h => Or.inr h))
  apply connected_of_joined_root _ a (Or.inl ha)
  intro c hc
  rcases hc with hc | hc
  · exact hSa c hc
  · exact hTa c hc

/-- Connectedness is invariant under equality of sets. -/
theorem connected_congr {S T : Cell → Prop} (h : ∀ c, S c ↔ T c) (hS : Connected S) :
    Connected T := by
  intro c d hc hd
  exact (hS c d ((h c).mpr hc) ((h d).mpr hd)).mono (fun e he => (h e).mp he)

/-- Regions are invariant under equality of sets. -/
theorem isRegion_congr {S T : Cell → Prop} (h : ∀ c, S c ↔ T c) (hS : IsRegion S) :
    IsRegion T := by
  obtain ⟨⟨c, hc⟩, ⟨cells, hcells⟩, hconn, hcompl⟩ := hS
  refine ⟨⟨c, (h c).mp hc⟩, ⟨cells, fun d hd => hcells d ((h d).mpr hd)⟩,
    connected_congr h hconn, connected_congr (fun d => not_congr (h d)) hcompl⟩

/-- The cells of a finite set are bounded. -/
theorem exists_bound (cells : List Cell) :
    ∃ M : Int, ∀ c ∈ cells, -M < c.1 ∧ c.1 < M ∧ -M < c.2 ∧ c.2 < M := by
  induction cells with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨max M (max (a.1.natAbs + 1) (a.2.natAbs + 1)), ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · omega
    · have := hM c hc
      omega

/-! ## Lists without repetition -/

/-- **Pigeonhole.** A list without repetition whose entries all occur in a second list is at
most as long as the second list. -/
theorem length_le_of_nodup {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup) (m : List α)
    (h : ∀ a ∈ l, a ∈ m) : l.length ≤ m.length := by
  induction m generalizing l with
  | nil =>
    cases l with
    | nil => exact Nat.le_refl _
    | cons a l => exact absurd (h a (List.mem_cons_self ..)) (by simp)
  | cons b m ih =>
    have h1 : (l.erase b).length ≤ m.length := by
      apply ih (hl.erase b)
      intro a ha
      rw [hl.mem_erase_iff] at ha
      rcases List.mem_cons.mp (h a ha.2) with rfl | h'
      · exact absurd rfl ha.1
      · exact h'
    rw [List.length_erase] at h1
    simp only [List.length_cons]
    split at h1 <;> omega

end Tiling.Topo
