module

public import Tiling.Rect2.Basic
import Lean.Elab.Tactic.Omega

/-!
# Closures with labels

A computation that is used twice (for the components of a set and for the labels of the
boundary points): starting from a list `S` of entries `(a, g)` (an element and a label), every
element `b` of a finite list `U` that has no entry yet receives the entry `(b, h)` if some entry
`(a, g)` gives `F a g b = some h`; this round is repeated `|U| + 1` times (`lclose`).

* `lclose_inv`: a property of entries that is preserved by the steps holds for all entries.
* `lclose_closed`: the result is closed: if an entry `(a, g)` gives `F a g b = some h` for an
  element `b` of `U`, then `b` has an entry. While a round adds an entry, the number of elements
  of `U` with an entry increases, and it is at most `|U|`.
-/

@[expose] public section

namespace Tiling.Rect2

variable {α β : Type} [DecidableEq α]

/-- The element `b` has an entry in `S`. -/
def hasEntry (S : List (α × β)) (b : α) : Bool := S.any (fun e => decide (e.1 = b))

theorem hasEntry_iff (S : List (α × β)) (b : α) : hasEntry S b = true ↔ ∃ h, (b, h) ∈ S := by
  unfold hasEntry
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e, he, hb⟩
    exact ⟨e.2, by rw [← of_decide_eq_true hb]; exact he⟩
  · rintro ⟨h, hh⟩
    exact ⟨(b, h), hh, decide_eq_true rfl⟩

/-- One round of the closure. -/
def lgrow (U : List α) (F : α → β → α → Option β) (S : List (α × β)) : List (α × β) :=
  S ++ U.filterMap (fun b => if hasEntry S b then none else
    S.findSome? (fun e => (F e.1 e.2 b).map (fun h => (b, h))))

/-- `k` rounds of the closure. -/
def lstage (U : List α) (F : α → β → α → Option β) (S : List (α × β)) : Nat → List (α × β)
  | 0 => S
  | k + 1 => lgrow U F (lstage U F S k)

/-- The closure: `|U| + 1` rounds. -/
def lclose (U : List α) (F : α → β → α → Option β) (S : List (α × β)) : List (α × β) :=
  lstage U F S (U.length + 1)

theorem mem_lgrow {U : List α} {F : α → β → α → Option β} {S : List (α × β)} {e : α × β}
    (h : e ∈ lgrow U F S) :
    e ∈ S ∨ (e.1 ∈ U ∧ ∃ e', e' ∈ S ∧ F e'.1 e'.2 e.1 = some e.2) := by
  unfold lgrow at h
  rcases List.mem_append.mp h with h | h
  · exact Or.inl h
  · right
    obtain ⟨b, hb, hf⟩ := List.mem_filterMap.mp h
    by_cases hb' : hasEntry S b = true
    · rw [ite_eq_left hb'] at hf
      cases hf
    · rw [ite_eq_right hb'] at hf
      obtain ⟨e', he', hf'⟩ := List.exists_of_findSome?_eq_some hf
      obtain ⟨h', hh', rfl⟩ := Option.map_eq_some_iff.mp hf'
      exact ⟨hb, e', he', hh'⟩

theorem sub_lgrow {U : List α} {F : α → β → α → Option β} {S : List (α × β)} {e : α × β}
    (h : e ∈ S) : e ∈ lgrow U F S := List.mem_append_left _ h

theorem sub_lstage {U : List α} {F : α → β → α → Option β} {S : List (α × β)} {e : α × β}
    (h : e ∈ S) (k : Nat) : e ∈ lstage U F S k := by
  induction k with
  | zero => exact h
  | succ k ih => exact sub_lgrow ih

theorem sub_lclose {U : List α} {F : α → β → α → Option β} {S : List (α × β)} {e : α × β}
    (h : e ∈ S) : e ∈ lclose U F S := sub_lstage h _

/-- **Invariants of the closure.** -/
theorem lclose_inv {U : List α} {F : α → β → α → Option β} {S : List (α × β)}
    (I : α × β → Prop) (h0 : ∀ e, e ∈ S → I e)
    (hstep : ∀ a g b h, b ∈ U → I (a, g) → F a g b = some h → I (b, h)) :
    ∀ e, e ∈ lclose U F S → I e := by
  have key : ∀ k e, e ∈ lstage U F S k → I e := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro e he
      rcases mem_lgrow he with he | ⟨hb, e', he', hf⟩
      · exact ih e he
      · exact hstep e'.1 e'.2 e.1 e.2 hb (ih e' he') hf
  exact key _

/-- An inequality between the lengths of two filters. -/
theorem length_filter_le_of_imp {γ : Type} {p q : γ → Bool} :
    ∀ {U : List γ}, (∀ x, x ∈ U → p x = true → q x = true) →
      (U.filter p).length ≤ (U.filter q).length
  | [], _ => Nat.le_refl _
  | b :: l, h => by
    have ih := length_filter_le_of_imp (U := l) (fun x hx hp => h x (List.mem_cons_of_mem _ hx) hp)
    cases hpb : p b <;> cases hqb : q b
    · rw [List.filter_cons_of_neg (by rw [hpb]; decide),
        List.filter_cons_of_neg (by rw [hqb]; decide)]
      exact ih
    · rw [List.filter_cons_of_neg (by rw [hpb]; decide), List.filter_cons_of_pos hqb,
        List.length_cons]
      omega
    · exact absurd (h b List.mem_cons_self hpb) (by rw [hqb]; decide)
    · rw [List.filter_cons_of_pos hpb, List.filter_cons_of_pos hqb, List.length_cons,
        List.length_cons]
      omega

/-- A strict inequality between the lengths of two filters. -/
theorem length_filter_lt {γ : Type} {p q : γ → Bool} :
    ∀ {U : List γ}, (∀ x, x ∈ U → p x = true → q x = true) →
      (∃ x, x ∈ U ∧ q x = true ∧ p x = false) → (U.filter p).length < (U.filter q).length
  | [], _, hx => by obtain ⟨x, hx, _⟩ := hx; simp at hx
  | a :: l, h, hx => by
    have hle := length_filter_le_of_imp (U := l)
      (fun x hx hp => h x (List.mem_cons_of_mem _ hx) hp)
    obtain ⟨x, hxU, hqx, hpx⟩ := hx
    rcases List.mem_cons.mp hxU with rfl | hxl
    · rw [List.filter_cons_of_neg (by rw [hpx]; decide), List.filter_cons_of_pos hqx,
        List.length_cons]
      omega
    · have ih' := length_filter_lt (U := l) (fun y hy hp => h y (List.mem_cons_of_mem _ hy) hp)
        ⟨x, hxl, hqx, hpx⟩
      cases hpa : p a
      · rw [List.filter_cons_of_neg (by rw [hpa]; decide)]
        cases hqa : q a
        · rw [List.filter_cons_of_neg (by rw [hqa]; decide)]
          exact ih'
        · rw [List.filter_cons_of_pos hqa, List.length_cons]
          omega
      · rw [List.filter_cons_of_pos hpa, List.filter_cons_of_pos (h a List.mem_cons_self hpa),
          List.length_cons, List.length_cons]
        omega

/-- The result of a round is closed if nothing new is added. -/
def LClosed (U : List α) (F : α → β → α → Option β) (S : List (α × β)) : Prop :=
  ∀ e, e ∈ S → ∀ b, b ∈ U → ∀ h, F e.1 e.2 b = some h → hasEntry S b = true

theorem lgrow_of_closed {U : List α} {F : α → β → α → Option β} {S : List (α × β)}
    (hc : LClosed U F S) : lgrow U F S = S := by
  unfold lgrow
  have : U.filterMap (fun b => if hasEntry S b then none else
      S.findSome? (fun e => (F e.1 e.2 b).map (fun h => (b, h)))) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro b hb
    by_cases hb' : hasEntry S b = true
    · rw [ite_eq_left hb']
    · rw [ite_eq_right hb']
      apply List.findSome?_eq_none_iff.mpr
      intro e he
      cases hf : F e.1 e.2 b with
      | none => rfl
      | some h => exact absurd (hc e he b hb h hf) hb'
  rw [this, List.append_nil]

/-- The number of elements of `U` with an entry. -/
def lcount (U : List α) (S : List (α × β)) : Nat := (U.filter (hasEntry S)).length

theorem lcount_le (U : List α) (S : List (α × β)) : lcount U S ≤ U.length :=
  List.length_filter_le _ _

theorem lcount_lgrow {U : List α} {F : α → β → α → Option β} {S : List (α × β)}
    (hc : ¬ LClosed U F S) : lcount U S < lcount U (lgrow U F S) := by
  unfold LClosed at hc
  have hc' : ∃ e, e ∈ S ∧ ∃ b, b ∈ U ∧ ∃ h, F e.1 e.2 b = some h ∧ hasEntry S b = false := by
    apply Classical.byContradiction
    intro hne
    apply hc
    intro e he b hb h hf
    cases hx : hasEntry S b
    · exact absurd ⟨e, he, b, hb, h, hf, hx⟩ hne
    · rfl
  obtain ⟨e, he, b, hb, h, hf, hx⟩ := hc'
  apply length_filter_lt
  · intro x _ hx'
    obtain ⟨h', hh'⟩ := (hasEntry_iff S x).mp hx'
    exact (hasEntry_iff _ x).mpr ⟨h', sub_lgrow hh'⟩
  · refine ⟨b, hb, ?_, hx⟩
    have hfs : (S.findSome? (fun e => (F e.1 e.2 b).map (fun h => (b, h)))).isSome := by
      cases hfs : S.findSome? (fun e => (F e.1 e.2 b).map (fun h => (b, h))) with
      | some _ => rfl
      | none =>
        have := (List.findSome?_eq_none_iff.mp hfs) e he
        rw [hf] at this
        cases this
    obtain ⟨e'', he''⟩ := Option.isSome_iff_exists.mp hfs
    have hmem : e'' ∈ lgrow U F S := by
      unfold lgrow
      refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨b, hb, ?_⟩)
      rw [ite_eq_right (by rw [hx]; decide)]
      exact he''
    obtain ⟨e₀, _, hf₀⟩ := List.exists_of_findSome?_eq_some he''
    obtain ⟨h₀, _, rfl⟩ := Option.map_eq_some_iff.mp hf₀
    exact (hasEntry_iff _ b).mpr ⟨h₀, hmem⟩

/-- **The closure is closed.** -/
theorem lclose_closed (U : List α) (F : α → β → α → Option β) (S : List (α × β)) :
    LClosed U F (lclose U F S) := by
  have key : ∀ k, LClosed U F (lstage U F S k) ∨ k ≤ lcount U (lstage U F S k) := by
    intro k
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ k ih =>
      by_cases hc : LClosed U F (lstage U F S k)
      · left
        show LClosed U F (lgrow U F (lstage U F S k))
        rw [lgrow_of_closed hc]
        exact hc
      · right
        have := lcount_lgrow hc
        rcases ih with ih | ih
        · exact absurd ih hc
        · show k + 1 ≤ lcount U (lgrow U F (lstage U F S k))
          omega
  rcases key (U.length + 1) with h | h
  · exact h
  · have := lcount_le U (lstage U F S (U.length + 1))
    omega

/-- In the closure, an element that is reached from an entry by `F` has an entry. -/
theorem lclose_step {U : List α} {F : α → β → α → Option β} {S : List (α × β)} {a : α} {g : β}
    (ha : (a, g) ∈ lclose U F S) {b : α} (hb : b ∈ U) {h : β} (hf : F a g b = some h) :
    ∃ h', (b, h') ∈ lclose U F S :=
  (hasEntry_iff _ b).mp (lclose_closed U F S (a, g) ha b hb h hf)

/-- The label of the first entry of an element, if there is one. -/
def lookupE (S : List (α × β)) (b : α) : Option β :=
  (S.find? (fun e => decide (e.1 = b))).map Prod.snd

theorem lookupE_some {S : List (α × β)} {b : α} {h : β} (hb : (b, h) ∈ S) :
    ∃ h', lookupE S b = some h' ∧ (b, h') ∈ S := by
  unfold lookupE
  cases hf : S.find? (fun e => decide (e.1 = b)) with
  | none =>
    have := (List.find?_eq_none.mp hf) (b, h) hb
    simp at this
  | some e =>
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    have e1 : e.1 = b := of_decide_eq_true h1
    refine ⟨e.2, rfl, ?_⟩
    rw [← e1]
    exact h2

end Tiling.Rect2
