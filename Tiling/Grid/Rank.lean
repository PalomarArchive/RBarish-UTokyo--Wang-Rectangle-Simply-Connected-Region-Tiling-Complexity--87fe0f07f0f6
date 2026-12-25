module

public import Tiling.Grid.Joined
import Lean.Elab.Tactic.Omega

/-!
# Ranks of a connected finite set

A finite set of cells all of which are joined to a root has ranks, bounded by the number of its
cells, such that every cell other than the root has an adjacent cell of smaller rank. The ranks
are the positions in an order of the cells in which every cell after the root is adjacent to
an earlier one.
-/

@[expose] public section

namespace Tiling

theorem length_filter_le_of_imp {α : Type} (l : List α) (p p' : α → Bool)
    (h : ∀ a, p' a = true → p a = true) : (l.filter p').length ≤ (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons]
    cases hp' : p' a
    · cases hp : p a
      · simpa using ih
      · simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons]; omega
    · rw [h a hp']
      simpa using ih

theorem length_filter_lt_of_imp {α : Type} (l : List α) (p p' : α → Bool)
    (h : ∀ a, p' a = true → p a = true) (e : α) (he : e ∈ l) (hp : p e = true)
    (hp' : p' e = false) : (l.filter p').length < (l.filter p).length := by
  induction l with
  | nil => simp at he
  | cons a l ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.mp he with rfl | he'
    · rw [hp, hp']
      have := length_filter_le_of_imp l p p' h
      simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons]
      omega
    · have := ih he'
      cases hp'a : p' a
      · cases hpa : p a
        · simpa using this
        · simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons]; omega
      · rw [h a hp'a]
        simpa using this

/-- On a path from a listed cell to an unlisted cell there is a step from a listed cell to an
unlisted one. -/
theorem exists_frontier {S : Cell → Prop} {r x : Cell} (ord : List Cell) (h : Joined S r x)
    (hr : r ∈ ord) (hx : x ∉ ord) : ∃ d e, d ∈ ord ∧ e ∉ ord ∧ S e ∧ Adjacent d e := by
  induction h with
  | refl => exact absurd hr hx
  | @step d e path adj mem ih =>
    by_cases hd : d ∈ ord
    · exact ⟨d, e, hd, hx, mem, adj⟩
    · exact ih hd

/-- **Ranks exist.** If the cells of `S` are exactly those of the list `cells` and all of them
are joined to the root `r` within `S`, then there are ranks, at most the length of the list,
such that every cell of `S` other than `r` has an adjacent cell of `S` with a smaller rank. -/
theorem exists_rank (cells : List Cell) (S : Cell → Prop) (hS : ∀ c, S c ↔ c ∈ cells)
    (r : Cell) (hr : S r) (hconn : ∀ c, S c → Joined S r c) :
    ∃ rank : Cell → Nat, (∀ c, rank c ≤ cells.length) ∧
      ∀ c, S c → c ≠ r → ∃ c', S c' ∧ Adjacent c' c ∧ rank c' < rank c := by
  have key : ∀ n (ord : List Cell) (rank : Cell → Nat),
      r ∈ ord → (∀ c, c ∈ ord → S c) → (∀ c, c ∈ ord → rank c < ord.length) →
      (∀ c, c ∉ ord → rank c = 0) →
      (∀ c, c ∈ ord → c ≠ r → ∃ c', c' ∈ ord ∧ Adjacent c' c ∧ rank c' < rank c) →
      ord.length + (cells.filter (fun c => decide (c ∉ ord))).length ≤ cells.length →
      (cells.filter (fun c => decide (c ∉ ord))).length ≤ n →
      ∃ rank' : Cell → Nat, (∀ c, rank' c ≤ cells.length) ∧
        ∀ c, S c → c ≠ r → ∃ c', S c' ∧ Adjacent c' c ∧ rank' c' < rank' c := by
    intro n
    induction n with
    | zero =>
      intro ord rank hrord hSord hlt hzero hadj hmeas hn
      have hall : ∀ c, S c → c ∈ ord := by
        intro c hc
        have hnil : cells.filter (fun c => decide (c ∉ ord)) = [] :=
          List.eq_nil_of_length_eq_zero (by omega)
        rw [List.filter_eq_nil_iff] at hnil
        have := hnil c ((hS c).mp hc)
        simpa using this
      refine ⟨rank, fun c => ?_, fun c hc hcr => ?_⟩
      · by_cases hc : c ∈ ord
        · have := hlt c hc; omega
        · rw [hzero c hc]; omega
      · obtain ⟨c', hc', adj, hlt'⟩ := hadj c (hall c hc) hcr
        exact ⟨c', hSord c' hc', adj, hlt'⟩
    | succ n ih =>
      intro ord rank hrord hSord hlt hzero hadj hmeas hn
      by_cases hdone : (cells.filter (fun c => decide (c ∉ ord))).length ≤ n
      · exact ih ord rank hrord hSord hlt hzero hadj hmeas hdone
      · -- some cell is missing from the list
        have hne : cells.filter (fun c => decide (c ∉ ord)) ≠ [] := by
          intro h; rw [h] at hdone; simp at hdone
        obtain ⟨c0, hc0⟩ := List.exists_mem_of_ne_nil _ hne
        rw [List.mem_filter] at hc0
        have hc0ord : c0 ∉ ord := by simpa using hc0.2
        obtain ⟨d, e, hd, he, hSe, adj⟩ :=
          exists_frontier ord (hconn c0 ((hS c0).mpr hc0.1)) hrord hc0ord
        have hed : ∀ c, c ∈ ord → c ≠ e := fun c hc h => he (h ▸ hc)
        apply ih (ord ++ [e]) (fun c => if c = e then ord.length else rank c)
        · exact List.mem_append_left _ hrord
        · intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · exact hSord c hc
          · rw [List.mem_singleton] at hc; rw [hc]; exact hSe
        · intro c hc
          rw [List.length_append, List.length_singleton]
          rcases List.mem_append.mp hc with hc | hc
          · rw [ite_eq_right (hed c hc)]
            have := hlt c hc; omega
          · rw [List.mem_singleton] at hc
            rw [ite_eq_left hc]; omega
        · intro c hc
          have h1 : c ∉ ord := fun h => hc (List.mem_append_left _ h)
          have h2 : c ≠ e := fun h => hc (List.mem_append_right _ (by simp [h]))
          rw [ite_eq_right h2]
          exact hzero c h1
        · intro c hc hcr
          rcases List.mem_append.mp hc with hc | hc
          · obtain ⟨c', hc', adj', hlt'⟩ := hadj c hc hcr
            refine ⟨c', List.mem_append_left _ hc', adj', ?_⟩
            rw [ite_eq_right (hed c' hc'), ite_eq_right (hed c hc)]
            exact hlt'
          · rw [List.mem_singleton] at hc
            subst hc
            refine ⟨d, List.mem_append_left _ hd, adj, ?_⟩
            rw [ite_eq_right (hed d hd), ite_eq_left rfl]
            exact hlt d hd
        · have hstrict := length_filter_lt_of_imp cells (fun c => decide (c ∉ ord))
            (fun c => decide (c ∉ ord ++ [e]))
            (by
              intro a ha
              simp only [decide_eq_true_eq] at ha ⊢
              exact fun h => ha (List.mem_append_left _ h))
            e ((hS e).mp hSe) (by simpa using he) (by simp)
          rw [List.length_append, List.length_singleton]
          omega
        · have hstrict := length_filter_lt_of_imp cells (fun c => decide (c ∉ ord))
            (fun c => decide (c ∉ ord ++ [e]))
            (by
              intro a ha
              simp only [decide_eq_true_eq] at ha ⊢
              exact fun h => ha (List.mem_append_left _ h))
            e ((hS e).mp hSe) (by simpa using he) (by simp)
          omega
  have hrcells : r ∈ cells := (hS r).mp hr
  apply key (cells.filter (fun c => decide (c ∉ [r]))).length [r] (fun _ => 0)
  · simp
  · intro c hc; rw [List.mem_singleton] at hc; rw [hc]; exact hr
  · intro c _; simp
  · intro c _; rfl
  · intro c hc hcr; rw [List.mem_singleton] at hc; exact absurd hc hcr
  · have := length_filter_lt_of_imp cells (fun _ => true) (fun c => decide (c ∉ [r]))
      (fun _ _ => rfl) r hrcells rfl (by simp)
    have hfull : cells.filter (fun _ => true) = cells := List.filter_eq_self.mpr (fun _ _ => rfl)
    rw [hfull] at this
    simp only [List.length_singleton]
    omega
  · exact Nat.le_refl _

end Tiling
