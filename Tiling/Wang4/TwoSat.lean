module

public import Tiling.Wang4.Instance
import Lean.Elab.Tactic.Omega

/-!
# Satisfiability of formulas in 2-CNF

A formula in 2-CNF over variables of a type `α` is a list of clauses, each of which is the
disjunction of two literals; a clause with a single literal is written with this literal
twice.

A clause `a ∨ b` is the same as the implications `¬a → b` and `¬b → a`. These implications
are the edges of a graph on the literals (`Edge`), and `Reach φ l m` says that `m` is reached
from `l` along edges.

* **The criterion** (`satisfiable_iff`). A formula in 2-CNF is satisfiable exactly if there is
  no variable `x` such that the literal `x` reaches the literal `¬x` and `¬x` reaches `x`. If a
  satisfying assignment makes a literal true, it makes every literal true that is reached from
  it (`holds_of_reach`). Conversely, the true literals are chosen variable by variable: for a
  variable without a value, take one of its two literals that does not reach its negation, and
  make all literals true that it reaches; by the symmetry of the graph under negation
  (`Reach.skew`) no contradiction arises.
* **The decision procedure** (`solvable`, `solvable_iff`). The literals reached from a literal
  are computed by adding the heads of all edges that leave the current list, as often as there
  are literals (`reachList`, `mem_reachList`); the list never has more entries than there are
  literals (`length_reachList_le`). The procedure tests the criterion for every variable of
  the formula.
-/

@[expose] public section

namespace Tiling.Wang4.TwoSat

variable {α : Type}

/-- A literal: a variable together with the value that the literal requires. -/
abbrev Lit (α : Type) := α × Bool

/-- A formula in 2-CNF: a list of clauses, each of which is the disjunction of two literals. -/
abbrev Formula (α : Type) := List (Lit α × Lit α)

/-- The negation of a literal. -/
def neg (l : Lit α) : Lit α := (l.1, !l.2)

@[simp] theorem neg_neg (l : Lit α) : neg (neg l) = l := by
  obtain ⟨x, b⟩ := l
  simp [neg]

/-- The value of a literal under an assignment. -/
def holds (v : α → Bool) (l : Lit α) : Bool := v l.1 == l.2

theorem holds_neg (v : α → Bool) (l : Lit α) : holds v (neg l) = !holds v l := by
  obtain ⟨x, b⟩ := l
  show (v x == !b) = !(v x == b)
  cases v x <;> cases b <;> rfl

/-- The assignment `v` satisfies the formula `φ`: every clause has a true literal. -/
def Sat (v : α → Bool) (φ : Formula α) : Prop :=
  ∀ cl ∈ φ, holds v cl.1 = true ∨ holds v cl.2 = true

/-- The formula has a satisfying assignment. -/
def Satisfiable (φ : Formula α) : Prop := ∃ v, Sat v φ

/-- The implication `l → m` is an edge of the graph of the formula: the formula contains the
clause `¬l ∨ m`, in one of the two orders. -/
def Edge (φ : Formula α) (l m : Lit α) : Prop := (neg l, m) ∈ φ ∨ (m, neg l) ∈ φ

/-- The literal `m` is reached from the literal `l` along edges of the graph of the formula. -/
inductive Reach (φ : Formula α) (l : Lit α) : Lit α → Prop where
  | refl : Reach φ l l
  | step {m m' : Lit α} (path : Reach φ l m) (edge : Edge φ m m') : Reach φ l m'

/-- The variables of a formula. -/
def vars (φ : Formula α) : List α := φ.flatMap fun cl => [cl.1.1, cl.2.1]

/-- The literals of a formula. -/
def lits (φ : Formula α) : List (Lit α) := φ.flatMap fun cl => [cl.1, cl.2]

/-! ## The criterion -/

theorem Reach.trans {φ : Formula α} {l m n : Lit α} (h₁ : Reach φ l m) (h₂ : Reach φ m n) :
    Reach φ l n := by
  induction h₂ with
  | refl => exact h₁
  | step _ he ih => exact Reach.step ih he

/-- The graph is symmetric under negation: with the edge `l → m` it has the edge
`¬m → ¬l`. -/
theorem Edge.skew {φ : Formula α} {l m : Lit α} (h : Edge φ l m) : Edge φ (neg m) (neg l) := by
  unfold Edge at h ⊢
  rw [neg_neg]
  exact h.symm

/-- If `m` is reached from `l`, then `¬l` is reached from `¬m`. -/
theorem Reach.skew {φ : Formula α} {l m : Lit α} (h : Reach φ l m) :
    Reach φ (neg m) (neg l) := by
  induction h with
  | refl => exact Reach.refl
  | step _ he ih => exact (Reach.step Reach.refl he.skew).trans ih

theorem holds_of_edge {φ : Formula α} {v : α → Bool} (hv : Sat v φ) {l m : Lit α}
    (he : Edge φ l m) (hl : holds v l = true) : holds v m = true := by
  rcases he with he | he
  · rcases hv _ he with h | h
    · rw [holds_neg, hl] at h; exact absurd h (by decide)
    · exact h
  · rcases hv _ he with h | h
    · exact h
    · rw [holds_neg, hl] at h; exact absurd h (by decide)

/-- A satisfying assignment that makes a literal true makes every literal true that is
reached from it. -/
theorem holds_of_reach {φ : Formula α} {v : α → Bool} (hv : Sat v φ) {l m : Lit α}
    (h : Reach φ l m) (hl : holds v l = true) : holds v m = true := by
  induction h with
  | refl => exact hl
  | step _ he ih => exact holds_of_edge hv he ih

/-- In a satisfiable formula no variable has two literals that reach each other. -/
theorem not_reach_both_of_satisfiable {φ : Formula α} (h : Satisfiable φ) (x : α) :
    ¬ (Reach φ (x, true) (x, false) ∧ Reach φ (x, false) (x, true)) := by
  obtain ⟨v, hv⟩ := h
  rintro ⟨h1, h2⟩
  cases hx : v x
  · have e : holds v (x, false) = true := by
      show (v x == false) = true
      rw [hx]; rfl
    have e' : (v x == true) = true := holds_of_reach hv h2 e
    rw [hx] at e'
    exact absurd e' (by decide)
  · have e : holds v (x, true) = true := by
      show (v x == true) = true
      rw [hx]; rfl
    have e' : (v x == false) = true := holds_of_reach hv h1 e
    rw [hx] at e'
    exact absurd e' (by decide)

theorem closed_reach {φ : Formula α} {A : Lit α → Prop}
    (hcl : ∀ l m, A l → Edge φ l m → A m) {l m : Lit α} (h : Reach φ l m) (hl : A l) : A m := by
  induction h with
  | refl => exact hl
  | step _ he ih => exact hcl _ _ ih he

/-- If no variable has two literals that reach each other, the formula is satisfiable. -/
theorem satisfiable_of_not_reach_both {φ : Formula α}
    (h : ∀ x, ¬ (Reach φ (x, true) (x, false) ∧ Reach φ (x, false) (x, true))) :
    Satisfiable φ := by
  -- the set of the true literals, built variable by variable: it is closed under the edges
  -- and contains no literal together with its negation
  have build : ∀ xs : List α, ∃ A : Lit α → Prop,
      (∀ l m, A l → Edge φ l m → A m) ∧ (∀ l, A l → A (neg l) → False) ∧
      ∀ x ∈ xs, A (x, true) ∨ A (x, false) := by
    intro xs
    induction xs with
    | nil => exact ⟨fun _ => False, fun _ _ h _ => h, fun _ h _ => h, fun _ hx => by simp at hx⟩
    | cons x xs ih =>
      obtain ⟨A, hcl, hcons, hall⟩ := ih
      by_cases hx : A (x, true) ∨ A (x, false)
      · refine ⟨A, hcl, hcons, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with e | hy
        · rw [e]; exact hx
        · exact hall y hy
      · -- a literal of `x` that does not reach its negation
        have hl : ∃ b : Bool, ¬ Reach φ (x, b) (neg (x, b)) := by
          by_cases h1 : Reach φ (x, true) (x, false)
          · exact ⟨false, fun h2 => h x ⟨h1, h2⟩⟩
          · exact ⟨true, h1⟩
        obtain ⟨b, hl⟩ := hl
        have hnegl : ¬ A (neg (x, b)) := by
          intro hA
          apply hx
          cases b
          · exact Or.inl hA
          · exact Or.inr hA
        refine ⟨fun m => A m ∨ Reach φ (x, b) m, ?_, ?_, ?_⟩
        · rintro m m' (hm | hm) he
          · exact Or.inl (hcl m m' hm he)
          · exact Or.inr (Reach.step hm he)
        · rintro m (hm | hm) (hm' | hm')
          · exact hcons m hm hm'
          · have hs := hm'.skew
            rw [neg_neg] at hs
            exact hnegl (closed_reach hcl hs hm)
          · exact hnegl (closed_reach hcl hm.skew hm')
          · have hs := hm'.skew
            rw [neg_neg] at hs
            exact hl (hm.trans hs)
        · intro y hy
          rcases List.mem_cons.mp hy with e | hy
          · rw [e]
            cases b
            · exact Or.inr (Or.inr Reach.refl)
            · exact Or.inl (Or.inr Reach.refl)
          · rcases hall y hy with h' | h'
            · exact Or.inl (Or.inl h')
            · exact Or.inr (Or.inl h')
  obtain ⟨A, hcl, hcons, hall⟩ := build (vars φ)
  classical
  -- a true literal holds under the assignment that makes `x` true if the literal `x` is true
  have hholds : ∀ l : Lit α, A l → holds (fun x => decide (A (x, true))) l = true := by
    rintro ⟨x, b⟩ hA
    cases b
    · have hn : ¬ A (x, true) := fun h' => hcons (x, false) hA h'
      show (decide (A (x, true)) == false) = true
      rw [decide_eq_false hn]; rfl
    · show (decide (A (x, true)) == true) = true
      rw [decide_eq_true hA]; rfl
  refine ⟨fun x => decide (A (x, true)), fun cl hmem => ?_⟩
  obtain ⟨a, b⟩ := cl
  have ha : a.1 ∈ vars φ := List.mem_flatMap.mpr ⟨(a, b), hmem, by simp⟩
  by_cases hAa : A a
  · exact Or.inl (hholds a hAa)
  · right
    apply hholds
    have hneg : A (neg a) := by
      obtain ⟨x, s⟩ := a
      rcases hall x ha with h' | h'
      · cases s
        · exact h'
        · exact absurd h' hAa
      · cases s
        · exact absurd h' hAa
        · exact h'
    exact hcl (neg a) b hneg (Or.inl (by rw [neg_neg]; exact hmem))

/-- **The criterion for 2-CNF.** A formula in 2-CNF is satisfiable exactly if no variable has
two literals that reach each other in the graph of the formula. -/
theorem satisfiable_iff (φ : Formula α) :
    Satisfiable φ ↔ ∀ x, ¬ (Reach φ (x, true) (x, false) ∧ Reach φ (x, false) (x, true)) :=
  ⟨not_reach_both_of_satisfiable, satisfiable_of_not_reach_both⟩

theorem mem_lits_of_edge {φ : Formula α} {l m : Lit α} (h : Edge φ l m) : m ∈ lits φ := by
  rcases h with h | h
  · exact List.mem_flatMap.mpr ⟨_, h, by simp⟩
  · exact List.mem_flatMap.mpr ⟨_, h, by simp⟩

theorem mem_vars_of_edge {φ : Formula α} {l m : Lit α} (h : Edge φ l m) : l.1 ∈ vars φ := by
  rcases h with h | h
  · exact List.mem_flatMap.mpr ⟨_, h, by simp [neg]⟩
  · exact List.mem_flatMap.mpr ⟨_, h, by simp [neg]⟩

/-- A literal of a variable that does not occur in the formula reaches only itself. -/
theorem eq_or_mem_vars_of_reach {φ : Formula α} {l m : Lit α} (h : Reach φ l m) :
    l = m ∨ l.1 ∈ vars φ := by
  induction h with
  | refl => exact Or.inl rfl
  | step _ he ih =>
    rcases ih with e | hv
    · rw [← e] at he
      exact Or.inr (mem_vars_of_edge he)
    · exact Or.inr hv

theorem length_lits (φ : Formula α) : (lits φ).length = 2 * φ.length := by
  unfold lits
  induction φ with
  | nil => rfl
  | cons cl φ ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp only [List.length_cons, List.length_nil]
    omega

/-! ## The decision procedure -/

section Decide

variable [DecidableEq α]

/-- The heads of the edges that leave a literal. -/
def succs (φ : Formula α) (l : Lit α) : List (Lit α) :=
  (φ.filter fun cl => decide (cl.1 = neg l)).map (fun cl => cl.2) ++
    (φ.filter fun cl => decide (cl.2 = neg l)).map (fun cl => cl.1)

theorem mem_succs {φ : Formula α} {l m : Lit α} : m ∈ succs φ l ↔ Edge φ l m := by
  unfold succs Edge
  rw [List.mem_append, List.mem_map, List.mem_map]
  constructor
  · rintro (⟨⟨a, b⟩, hcl, rfl⟩ | ⟨⟨a, b⟩, hcl, rfl⟩)
    · obtain ⟨hmem, hab⟩ := List.mem_filter.mp hcl
      have e : a = neg l := of_decide_eq_true hab
      rw [e] at hmem
      exact Or.inl hmem
    · obtain ⟨hmem, hab⟩ := List.mem_filter.mp hcl
      have e : b = neg l := of_decide_eq_true hab
      rw [e] at hmem
      exact Or.inr hmem
  · rintro (h | h)
    · exact Or.inl ⟨(neg l, m), List.mem_filter.mpr ⟨h, decide_eq_true rfl⟩, rfl⟩
    · exact Or.inr ⟨(m, neg l), List.mem_filter.mpr ⟨h, decide_eq_true rfl⟩, rfl⟩

/-- One round of the computation of the reached literals: add the heads of all edges that
leave the list, and remove repetitions. -/
def expand (φ : Formula α) (R : List (Lit α)) : List (Lit α) :=
  dedupList (R ++ R.flatMap (succs φ))

theorem mem_expand {φ : Formula α} {R : List (Lit α)} {m : Lit α} :
    m ∈ expand φ R ↔ m ∈ R ∨ ∃ l ∈ R, Edge φ l m := by
  unfold expand
  rw [mem_dedupList, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (h | ⟨l, hl, hm⟩)
    · exact Or.inl h
    · exact Or.inr ⟨l, hl, mem_succs.mp hm⟩
  · rintro (h | ⟨l, hl, hm⟩)
    · exact Or.inl h
    · exact Or.inr ⟨l, hl, mem_succs.mpr hm⟩

/-- The list after `k` rounds. -/
def closure (φ : Formula α) : Nat → List (Lit α) → List (Lit α)
  | 0, R => R
  | k + 1, R => closure φ k (expand φ R)

theorem subset_closure (φ : Formula α) :
    ∀ (k : Nat) (R : List (Lit α)) (m : Lit α), m ∈ R → m ∈ closure φ k R := by
  intro k
  induction k with
  | zero => intro R m h; exact h
  | succ k ih => intro R m h; exact ih _ m (mem_expand.mpr (Or.inl h))

theorem reach_of_mem_closure {φ : Formula α} {l₀ : Lit α} :
    ∀ (k : Nat) (R : List (Lit α)), (∀ m ∈ R, Reach φ l₀ m) →
      ∀ m ∈ closure φ k R, Reach φ l₀ m := by
  intro k
  induction k with
  | zero => intro R h m hm; exact h m hm
  | succ k ih =>
    intro R h m hm
    refine ih (expand φ R) (fun m' hm' => ?_) m hm
    rcases mem_expand.mp hm' with h' | ⟨l, hl, he⟩
    · exact h m' h'
    · exact Reach.step (h l hl) he

theorem mem_closure_sub {φ : Formula α} :
    ∀ (k : Nat) (R : List (Lit α)) (m : Lit α), m ∈ closure φ k R → m ∈ R ∨ m ∈ lits φ := by
  intro k
  induction k with
  | zero => intro R m h; exact Or.inl h
  | succ k ih =>
    intro R m h
    rcases ih _ m h with h' | h'
    · rcases mem_expand.mp h' with h'' | ⟨l, -, he⟩
      · exact Or.inl h''
      · exact Or.inr (mem_lits_of_edge he)
    · exact Or.inr h'

/-- A list of literals is closed: it contains the head of every edge that leaves it. -/
def IsClosed (φ : Formula α) (R : List (Lit α)) : Prop := ∀ l ∈ R, ∀ m, Edge φ l m → m ∈ R

theorem isClosed_expand {φ : Formula α} {R : List (Lit α)} (h : IsClosed φ R) :
    IsClosed φ (expand φ R) := by
  have hsame : ∀ m, m ∈ expand φ R → m ∈ R := by
    intro m hm
    rcases mem_expand.mp hm with h' | ⟨l, hl, he⟩
    · exact h'
    · exact h l hl m he
  intro l hl m he
  exact mem_expand.mpr (Or.inl (h l (hsame l hl) m he))

theorem isClosed_closure {φ : Formula α} :
    ∀ (k : Nat) (R : List (Lit α)), IsClosed φ R → IsClosed φ (closure φ k R) := by
  intro k
  induction k with
  | zero => intro R h; exact h
  | succ k ih => intro R h; exact ih _ (isClosed_expand h)

/-- After as many rounds as there are literals outside the list, the list is closed. -/
theorem isClosed_closure_of_measure {φ : Formula α} (U : List (Lit α))
    (hU : ∀ m ∈ lits φ, m ∈ U) :
    ∀ (k : Nat) (R : List (Lit α)), (∀ m ∈ R, m ∈ U) →
      (U.filter fun z => decide (z ∉ R)).length ≤ k → IsClosed φ (closure φ k R) := by
  intro k
  induction k with
  | zero =>
    intro R _ hlen l _ m he
    have hm : m ∈ U := hU m (mem_lits_of_edge he)
    refine Classical.byContradiction fun hmR => ?_
    have : m ∈ U.filter fun z => decide (z ∉ R) := List.mem_filter.mpr ⟨hm, decide_eq_true hmR⟩
    have hpos := List.length_pos_of_mem this
    omega
  | succ k ih =>
    intro R hR hlen
    by_cases hc : IsClosed φ R
    · exact isClosed_closure (k + 1) R hc
    · refine Classical.byContradiction fun hgoal => hc fun l hl m he =>
        Classical.byContradiction fun hmR => hgoal ?_
      have hsub : ∀ m ∈ expand φ R, m ∈ U := by
        intro m' hm'
        rcases mem_expand.mp hm' with h' | ⟨l', -, he'⟩
        · exact hR m' h'
        · exact hU m' (mem_lits_of_edge he')
      have hlt : (U.filter fun z => decide (z ∉ expand φ R)).length <
          (U.filter fun z => decide (z ∉ R)).length := by
        refine length_filter_lt_of_imp (fun z _ hz => ?_) (hU m (mem_lits_of_edge he))
          (decide_eq_true hmR) (decide_eq_false ?_)
        · have hz' := of_decide_eq_true hz
          exact decide_eq_true fun hzR => hz' (mem_expand.mpr (Or.inl hzR))
        · exact fun hno => hno (mem_expand.mpr (Or.inr ⟨l, hl, he⟩))
      exact ih (expand φ R) hsub (by omega)

/-- The literals that are reached from a literal, computed in as many rounds as there are
literals. -/
def reachList (φ : Formula α) (l : Lit α) : List (Lit α) :=
  closure φ (1 + (lits φ).length) [l]

/-- The computed list consists of the literals that are reached. -/
theorem mem_reachList {φ : Formula α} {l m : Lit α} : m ∈ reachList φ l ↔ Reach φ l m := by
  constructor
  · exact reach_of_mem_closure _ _
      (fun m hm => by rw [List.mem_singleton.mp hm]; exact Reach.refl) m
  · intro h
    have hclosed : IsClosed φ (reachList φ l) :=
      isClosed_closure_of_measure (l :: lits φ) (fun m hm => List.mem_cons_of_mem _ hm) _ [l]
        (fun m hm => by rw [List.mem_singleton.mp hm]; exact List.mem_cons_self ..)
        (by
          refine Nat.le_trans (List.length_filter_le _ _) ?_
          simp only [List.length_cons]
          omega)
    have hl : l ∈ reachList φ l := subset_closure φ _ _ l (List.mem_singleton.mpr rfl)
    induction h with
    | refl => exact hl
    | step _ he ih => exact hclosed _ ih _ he

theorem closure_succ (φ : Formula α) :
    ∀ (k : Nat) (R : List (Lit α)), closure φ (k + 1) R = expand φ (closure φ k R) := by
  intro k
  induction k with
  | zero => intro R; rfl
  | succ k ih =>
    intro R
    show closure φ (k + 1) (expand φ R) = expand φ (closure φ k (expand φ R))
    exact ih (expand φ R)

/-- The list of the reached literals has no repetitions and contains only the first literal
and literals of the formula; hence it has at most `1 + 2 |φ|` entries. -/
theorem length_reachList_le (φ : Formula α) (l : Lit α) :
    (reachList φ l).length ≤ 1 + 2 * φ.length := by
  have hnd : (reachList φ l).Nodup := by
    unfold reachList
    rw [Nat.add_comm, closure_succ]
    exact nodup_dedupList _
  have hsub : ∀ m ∈ reachList φ l, m ∈ l :: lits φ := by
    intro m hm
    rcases mem_closure_sub _ _ m hm with h | h
    · rw [List.mem_singleton.mp h]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ h
  have := length_le_of_nodup_subset hnd hsub
  rw [List.length_cons, length_lits] at this
  omega

/-- The decision procedure for formulas in 2-CNF: test for every variable of the formula that
its two literals do not reach each other. -/
def solvable (φ : Formula α) : Bool :=
  (vars φ).all fun x =>
    !(decide ((x, false) ∈ reachList φ (x, true)) && decide ((x, true) ∈ reachList φ (x, false)))

/-- **The decision procedure is correct**: it returns `true` exactly if the formula is
satisfiable. -/
theorem solvable_iff (φ : Formula α) : solvable φ = true ↔ Satisfiable φ := by
  unfold solvable
  rw [List.all_eq_true, satisfiable_iff]
  constructor
  · intro h x hx
    by_cases hv : x ∈ vars φ
    · have := h x hv
      rw [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
        decide_eq_false_iff_not, mem_reachList, mem_reachList] at this
      rcases this with h' | h'
      · exact h' hx.1
      · exact h' hx.2
    · rcases eq_or_mem_vars_of_reach hx.1 with e | hmem
      · have e' : true = false := congrArg Prod.snd e
        exact absurd e' (by decide)
      · exact hv hmem
  · intro h x _
    rw [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      decide_eq_false_iff_not, mem_reachList, mem_reachList]
    by_cases h1 : Reach φ (x, true) (x, false)
    · exact Or.inr fun h2 => h x ⟨h1, h2⟩
    · exact Or.inl h1

end Decide

end Tiling.Wang4.TwoSat
