module

public import Tiling.Poly.Repeat
import Lean.Elab.Tactic.Omega

/-!
# Inflationary fixed points in polynomial time

For a formula `φ` with bounded existential quantifiers, `grow φ w` is the word of the length
of `w` whose bit `j` is `1` if the bit `j` of `w` is `1` or `φ` holds at `(j, |w|)`: one round
that only adds ones. Since every round that changes the word adds a one, `|w|` rounds reach a
word that the round does not change, the inflationary fixed point `growFix φ w`. It is computed
in polynomial time (`polyTime_growFix`).

This is the general tool for closure computations: reachability, transitive closures, and
every relation that is defined by rules whose premises are existential statements about the
input and the relation itself. The fixed point contains the ones of `w` (`growFix_mono`), every
invariant of the round holds for it (`growFix_induction`), and it is closed under the rule
(`growFix_closed`). A round that follows can test its bits for `0`, which gives negation.

The file also provides `pad M v`, the word `v` followed by `M |v|` zeros, as the starting word
of such a computation.
-/

@[expose] public section

namespace Tiling.Poly

open Complexity Complexity.StackTableauEmitter

/-! ## The number of ones -/

/-- The number of ones of a word. -/
def ones (w : Word) : Nat := w.count true

theorem ones_le_length (w : Word) : ones w ≤ w.length := List.count_le_length

/-- If every one of `a` is a one of `b`, and the words have the same length, then `b` has at
least as many ones as `a`, and more if the words differ. -/
theorem ones_le_of_imp : ∀ {a b : List Bool}, a.length = b.length →
    (∀ j : Nat, a[j]? = some true → b[j]? = some true) →
    ones a ≤ ones b ∧ (a ≠ b → ones a < ones b)
  | [], [], _, _ => ⟨Nat.le_refl _, fun h => absurd rfl h⟩
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | x :: a, y :: b, hlen, h => by
    have hlen' : a.length = b.length := by simpa using hlen
    have h' : ∀ j : Nat, a[j]? = some true → b[j]? = some true := fun j hj => h (j + 1) hj
    obtain ⟨ih1, ih2⟩ := ones_le_of_imp hlen' h'
    have h0 : x = true → y = true := fun hx => by simpa using h 0 (by simpa using hx)
    unfold ones at ih1 ih2 ⊢
    cases x <;> cases y
    · refine ⟨by simpa using ih1, fun hne => ?_⟩
      have : a ≠ b := fun e => hne (by rw [e])
      simpa using ih2 this
    · refine ⟨by simp; omega, fun _ => by simp; omega⟩
    · simp at h0
    · refine ⟨by simpa using ih1, fun hne => ?_⟩
      have : a ≠ b := fun e => hne (by rw [e])
      simpa using ih2 this

/-! ## One inflationary round -/

/-- **One inflationary round.** The word of the length of `w` whose bit `j` is `1` if the bit
`j` of `w` is `1` or the formula `φ` holds with the variable `0` set to `j` and the variable `1`
set to `|w|`. -/
def grow (φ : Fm 2) (w : Word) : Word := parStep (.var 0) (.or (Fm.one (.var 0)) φ) w

@[simp] theorem length_grow (φ : Fm 2) (w : Word) : (grow φ w).length = w.length := by
  simp [grow, NumExpr.eval]

/-- The ones of an inflationary round. -/
theorem grow_eq_true (φ : Fm 2) (w : Word) (j : Nat) :
    (grow φ w)[j]? = some true ↔
      w[j]? = some true ∨ (j < w.length ∧ φ.eval w (extend j (fun _ => w.length))) := by
  rw [grow, parStep_eq_true]
  simp only [NumExpr.eval, Fm.eval_or, Fm.eval_one, extend_zero]
  constructor
  · rintro ⟨hj, h | h⟩
    · exact Or.inl h
    · exact Or.inr ⟨hj, h⟩
  · rintro (h | ⟨hj, h⟩)
    · exact ⟨(List.getElem?_eq_some_iff.mp h).1, Or.inl h⟩
    · exact ⟨hj, Or.inr h⟩

/-- A round keeps the ones. -/
theorem grow_mono (φ : Fm 2) (w : Word) (j : Nat) (h : w[j]? = some true) :
    (grow φ w)[j]? = some true :=
  (grow_eq_true φ w j).mpr (Or.inl h)

/-- A round is computed in polynomial time. -/
theorem polyTime_grow (φ : Fm 2) : PolyTime (grow φ) := polyTime_parStep _ _

/-- A round that changes the word adds a one. -/
theorem ones_grow_lt (φ : Fm 2) (w : Word) (h : grow φ w ≠ w) : ones w < ones (grow φ w) :=
  (ones_le_of_imp (length_grow φ w).symm (grow_mono φ w)).2 (fun e => h e.symm)

/-! ## The fixed point -/

/-- **The inflationary fixed point** of the round of `φ` that starts from `w`: the result of
`|w|` rounds. -/
def growFix (φ : Fm 2) (w : Word) : Word := iter (grow φ) w.length w

@[simp] theorem length_growFix (φ : Fm 2) (w : Word) : (growFix φ w).length = w.length :=
  iter_length (length_grow φ) _ w

/-- Some round among the first `|w|` does not change the word. -/
theorem exists_grow_fixed (φ : Fm 2) (w : Word) :
    ∃ t, t ≤ w.length ∧ grow φ (iter (grow φ) t w) = iter (grow φ) t w := by
  apply Classical.byContradiction
  intro hno
  have hno' : ∀ t, t ≤ w.length → grow φ (iter (grow φ) t w) ≠ iter (grow φ) t w :=
    fun t ht e => hno ⟨t, ht, e⟩
  have key : ∀ t, t ≤ w.length + 1 → t ≤ ones (iter (grow φ) t w) := by
    intro t
    induction t with
    | zero => intro _; exact Nat.zero_le _
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := ones_grow_lt φ _ (hno' t (by omega))
      rw [iter_succ']
      omega
  have h1 := key (w.length + 1) (Nat.le_refl _)
  have h2 := ones_le_length (iter (grow φ) (w.length + 1) w)
  rw [iter_length (length_grow φ)] at h2
  omega

/-- **The fixed point is not changed by the round.** -/
theorem grow_growFix (φ : Fm 2) (w : Word) : grow φ (growFix φ w) = growFix φ w := by
  obtain ⟨t, ht, hfix⟩ := exists_grow_fixed φ w
  have h : growFix φ w = iter (grow φ) t w := iter_stable ht hfix
  rw [h]
  exact hfix

/-- **Invariants.** A property of the starting word that every round preserves holds for the
fixed point. -/
theorem growFix_induction {φ : Fm 2} (P : Word → Prop) {w : Word} (h0 : P w)
    (hstep : ∀ v, P v → P (grow φ v)) : P (growFix φ w) :=
  iter_induction P h0 hstep _

/-- The fixed point contains the ones of the starting word. -/
theorem growFix_mono (φ : Fm 2) (w : Word) (j : Nat) (h : w[j]? = some true) :
    (growFix φ w)[j]? = some true :=
  growFix_induction (fun v => v[j]? = some true) h (fun v hv => grow_mono φ v j hv)

/-- **The fixed point is closed under the rule**: where the formula holds on the fixed point,
the fixed point has a one. -/
theorem growFix_closed (φ : Fm 2) (w : Word) {j : Nat} (hj : j < w.length)
    (h : φ.eval (growFix φ w) (extend j (fun _ => w.length))) :
    (growFix φ w)[j]? = some true := by
  rw [← grow_growFix, grow_eq_true, length_growFix]
  exact Or.inr ⟨hj, h⟩

/-- The ones of the fixed point: those of a word that is a fixed point are justified by the
rule or present at the start of the last round. -/
theorem growFix_eq_true (φ : Fm 2) (w : Word) (j : Nat) :
    (growFix φ w)[j]? = some true ↔ (growFix φ w)[j]? = some true ∨
      (j < w.length ∧ φ.eval (growFix φ w) (extend j (fun _ => w.length))) := by
  constructor
  · exact Or.inl
  · rintro (h | ⟨hj, h⟩)
    · exact h
    · exact growFix_closed φ w hj h

/-- **The inflationary fixed point is computed in polynomial time.** -/
theorem polyTime_growFix (φ : Fm 2) : PolyTime (growFix φ) :=
  polyTime_iter (fun x => x) (grow φ) polyTime_id (polyTime_grow φ) (.var 0) (fun n => n)
    PolynomialBound.identity (by
      intro x i _
      rw [iter_length (length_grow φ)]
      exact Nat.le_refl _)

/-! ## Padding with zeros -/

/-- The word `v` followed by `M |v|` zeros. -/
def pad (M : NumExpr 1) (v : Word) : Word :=
  v ++ List.replicate (M.eval (fun _ => v.length)) false

@[simp] theorem length_pad (M : NumExpr 1) (v : Word) :
    (pad M v).length = v.length + M.eval (fun _ => v.length) := by
  simp [pad]

/-- The first part of a padded word is the word. -/
theorem getElem?_pad_left (M : NumExpr 1) (v : Word) {j : Nat} (hj : j < v.length) :
    (pad M v)[j]? = v[j]? :=
  List.getElem?_append_left hj

/-- A padded word has its ones in the first part. -/
theorem pad_eq_true (M : NumExpr 1) (v : Word) (j : Nat) :
    (pad M v)[j]? = some true ↔ v[j]? = some true := by
  unfold pad
  by_cases hj : j < v.length
  · rw [List.getElem?_append_left hj]
  · have hv : v[j]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    rw [List.getElem?_append_right (by omega), hv]
    simp [List.getElem?_replicate]

theorem parStep_zeros (M : NumExpr 1) (v : Word) :
    parStep M .ff v = List.replicate (M.eval (fun _ => v.length)) false := by
  apply ext_getElem?_true
  · simp
  · intro j
    rw [parStep_eq_true]
    simp [List.getElem?_replicate]

/-- Padding with zeros is computed in polynomial time. -/
theorem polyTime_pad (M : NumExpr 1) : PolyTime (pad M) := by
  apply polyTime_congr _ (polyTime_append polyTime_id (polyTime_parStep M .ff))
  intro v
  rw [parStep_zeros]
  rfl

end Tiling.Poly
