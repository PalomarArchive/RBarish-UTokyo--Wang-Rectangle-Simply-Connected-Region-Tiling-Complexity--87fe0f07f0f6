module

public import Tiling.Poly.Iterate
public import Tiling.Poly.Round
import Lean.Elab.Tactic.Omega

/-!
# Iterating a polynomial-time function a given number of times

`iter g k w` applies `g` to `w` exactly `k` times. If `e` and `g` are computed in polynomial
time, the number of iterations is given by a numeric expression in the length of the input, and
all the words on the way have polynomial length, then `x ↦ iter g (K |x|) (e x)` is computed in
polynomial time (`polyTime_iter`).

The proof reduces the statement to the iteration that is controlled by the first bit: the word
is preceded by a counter, `c` ones and a zero, and every round removes one letter of the counter
and applies `g` to the word behind the counter.

The file also contains two general facts on words that are used to describe the results of
rounds: a word is determined by its length and the positions of its ones
(`ext_getElem?_true`), and the description of the bits of a counter.
-/

@[expose] public section

namespace Tiling.Poly

open Complexity Complexity.StackTableauEmitter

/-! ## Words as bitmaps -/

/-- Two words of the same length with ones at the same positions are equal. -/
theorem ext_getElem?_true {a b : List Bool} (hlen : a.length = b.length)
    (h : ∀ j : Nat, a[j]? = some true ↔ b[j]? = some true) : a = b := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < a.length
  · have hj' : j < b.length := hlen ▸ hj
    have h' := h j
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'] at h' ⊢
    simp only [Option.some.injEq] at h' ⊢
    cases ha : a[j] <;> cases hb : b[j] <;> simp_all
  · have hj' : ¬ j < b.length := hlen ▸ hj
    rw [List.getElem?_eq_none_iff.mpr (by omega), List.getElem?_eq_none_iff.mpr (by omega)]

/-- A position of a word that does not hold a one holds a zero or lies beyond the end. -/
theorem getElem?_ne_true_iff (a : List Bool) (j : Nat) :
    a[j]? ≠ some true ↔ a[j]? = some false ∨ a.length ≤ j := by
  by_cases hj : j < a.length
  · rw [List.getElem?_eq_getElem hj]
    cases a[j] <;> simp <;> omega
  · rw [List.getElem?_eq_none_iff.mpr (by omega)]
    simp; omega

/-! ## Exact iteration -/

/-- Apply `g` exactly `k` times. -/
def iter (g : Word → Word) : Nat → Word → Word
  | 0, w => w
  | k + 1, w => iter g k (g w)

@[simp] theorem iter_zero (g : Word → Word) (w : Word) : iter g 0 w = w := rfl

theorem iter_succ (g : Word → Word) (k : Nat) (w : Word) :
    iter g (k + 1) w = iter g k (g w) := rfl

/-- Iterating `a + b` times is iterating `a` times and then `b` times. -/
theorem iter_add (g : Word → Word) (a b : Nat) (w : Word) :
    iter g (a + b) w = iter g b (iter g a w) := by
  induction a generalizing w with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add, iter_succ, iter_succ, ih]

/-- The last application of `g`. -/
theorem iter_succ' (g : Word → Word) (k : Nat) (w : Word) :
    iter g (k + 1) w = g (iter g k w) := by
  rw [iter_add]; rfl

/-- **Invariants.** A property that holds at the start and is preserved by `g` holds after
every number of applications of `g`. -/
theorem iter_induction {g : Word → Word} (P : Word → Prop) {w : Word} (h0 : P w)
    (hstep : ∀ v, P v → P (g v)) (k : Nat) : P (iter g k w) := by
  induction k generalizing w with
  | zero => exact h0
  | succ k ih => exact ih (hstep w h0)

/-- If `g` preserves the length, so does `iter g k`. -/
theorem iter_length {g : Word → Word} (hg : ∀ w, (g w).length = w.length) (k : Nat)
    (w : Word) : (iter g k w).length = w.length :=
  iter_induction (fun v => v.length = w.length) rfl (fun v hv => (hg v).trans hv) k

/-- A fixed point of `g` is not changed by the iteration. -/
theorem iter_fixed {g : Word → Word} {w : Word} (h : g w = w) (k : Nat) : iter g k w = w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_succ, h, ih]

/-- After a fixed point is reached, more iterations change nothing. -/
theorem iter_stable {g : Word → Word} {w : Word} {k k' : Nat} (hk : k ≤ k')
    (h : g (iter g k w) = iter g k w) : iter g k' w = iter g k w := by
  obtain ⟨d, rfl⟩ : ∃ d, k' = k + d := ⟨k' - k, by omega⟩
  rw [iter_add, iter_fixed h]

/-! ## Words with a counter -/

/-- The word `v` behind a counter: `c` ones and a zero. -/
def counted (c : Nat) (v : Word) : Word := List.replicate c true ++ false :: v

theorem counted_zero (v : Word) : counted 0 v = false :: v := rfl

theorem counted_succ (c : Nat) (v : Word) : counted (c + 1) v = true :: counted c v := rfl

theorem length_counted (c : Nat) (v : Word) : (counted c v).length = c + 1 + v.length := by
  simp [counted]; omega

/-- The transducer that removes the first letter and copies the rest up to the first zero,
inclusive: it removes one from the counter and deletes the word behind it. -/
def decT : Transducer where
  states := 2
  start := 0
  next := fun q c =>
    if q = 0 then (if c then 1 else 2, none)
    else if q = 1 then (if c then 1 else 2, some c)
    else (2, none)
  flush := fun _ => none

theorem decT_runFrom_two (w : List Bool) : decT.runFrom 2 w = [] := by
  induction w with
  | nil => rfl
  | cons c w ih => exact ih

theorem decT_runFrom_one (c : Nat) (v : List Bool) :
    decT.runFrom 1 (counted c v) = List.replicate c true ++ [false] := by
  induction c with
  | zero =>
    show [false] ++ decT.runFrom 2 v = _
    rw [decT_runFrom_two]; rfl
  | succ c ih =>
    show [true] ++ decT.runFrom 1 (counted c v) = _
    rw [ih]; rfl

theorem decT_run (c : Nat) (v : List Bool) :
    decT.run (counted (c + 1) v) = List.replicate c true ++ [false] :=
  decT_runFrom_one c v

/-- One counted round: remove one from the counter and apply `g` to the word behind it. -/
def countStep (g : Word → Word) (s : Word) : Word := decT.run s ++ g (headerT.run s)

theorem countStep_counted (g : Word → Word) (c : Nat) (v : Word) :
    countStep g (counted (c + 1) v) = counted c (g v) := by
  unfold countStep
  rw [decT_run]
  have h : headerT.run (counted (c + 1) v) = v := headerT_run (c + 1) v
  rw [h]
  simp [counted]

theorem polyTime_countStep {g : Word → Word} (hg : PolyTime g) : PolyTime (countStep g) :=
  polyTime_append decT.polyTime (polyTime_comp hg headerT.polyTime)

/-- The states of the counted iteration. -/
theorem runWhile_counted_le (g : Word → Word) : ∀ (i c : Nat) (v : Word), i ≤ c →
    runWhile (countStep g) i (counted c v) = counted (c - i) (iter g i v) := by
  intro i
  induction i with
  | zero => intro c v _; rfl
  | succ i ih =>
    intro c v hc
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [runWhile_succ_of_head i (by rw [counted_succ]; rfl), countStep_counted,
      ih c' (g v) (by omega), iter_succ]
    congr 1
    omega

/-- The counted iteration ends with an empty counter in front of the result. -/
theorem runWhile_counted (g : Word → Word) (c : Nat) (v : Word) :
    runWhile (countStep g) c (counted c v) = false :: iter g c v := by
  rw [runWhile_counted_le g c c v (Nat.le_refl c), Nat.sub_self]
  rfl

/-! ## The counter as a round -/

/-- A numeric expression in the length of the word is polynomially bounded. -/
theorem polynomialBound_numExpr (K : NumExpr 1) :
    PolynomialBound (fun n => K.eval (fun _ => n)) :=
  K.upper_polynomial.weaken (fun n => K.eval_le_upper (fun _ => n) n (fun _ => Nat.le_refl n))

/-- The counter `1^K 0`, where `K` is a numeric expression in the length of the word, is the
result of a round. -/
theorem parStep_counter (K : NumExpr 1) (x : Word) :
    parStep (.add K (.const 1)) (Fm.lt (.var 0) K.lift) x =
      List.replicate (K.eval (fun _ => x.length)) true ++ [false] := by
  apply ext_getElem?_true
  · simp [NumExpr.eval]
  · intro j
    rw [parStep_eq_true]
    simp only [NumExpr.eval, Fm.eval_lt, extend_zero, NumExpr.eval_lift]
    by_cases hj : j < K.eval (fun _ => x.length)
    · rw [List.getElem?_append_left (by simpa using hj)]
      simp [hj]; omega
    · rw [List.getElem?_append_right (by simpa using hj), List.length_replicate]
      have : ¬ ([false] : List Bool)[j - K.eval (fun _ => x.length)]? = some true := by
        cases j - K.eval (fun _ => x.length) <;> simp
      simp [hj, this]

/-- **Iteration in polynomial time.** If `e` and `g` are computed in polynomial time and all
the words `g^i (e x)` with `i ≤ K |x|` have length at most `B |x|`, where `K` is a numeric
expression and `B` is polynomially bounded, then `x ↦ g^(K |x|) (e x)` is computed in
polynomial time. -/
theorem polyTime_iter (e g : Word → Word) (he : PolyTime e) (hg : PolyTime g)
    (K : NumExpr 1) (B : Nat → Nat) (hB : PolynomialBound B)
    (hsize : ∀ x i, i ≤ K.eval (fun _ => x.length) → (iter g i (e x)).length ≤ B x.length) :
    PolyTime (fun x => iter g (K.eval (fun _ => x.length)) (e x)) := by
  have he' : PolyTime (fun x => counted (K.eval (fun _ => x.length)) (e x)) := by
    apply polyTime_congr _ (polyTime_append
      (polyTime_parStep (.add K (.const 1)) (Fm.lt (.var 0) K.lift)) he)
    intro x
    rw [parStep_counter]
    simp [counted]
  have hrun := polyTime_runWhile (fun x => counted (K.eval (fun _ => x.length)) (e x))
    (countStep g) he' (polyTime_countStep hg) (fun n => K.eval (fun _ => n))
    (fun n => K.eval (fun _ => n) + 1 + B n) (polynomialBound_numExpr K)
    (((polynomialBound_numExpr K).add (PolynomialBound.constant 1)).add hB)
    (by
      intro x
      rw [runWhile_counted]
      simp)
    (by
      intro x i hi
      rw [runWhile_counted_le g i _ _ hi, length_counted]
      have := hsize x i hi
      omega)
  apply polyTime_congr _ (polyTime_transducer dropT hrun)
  intro x
  rw [runWhile_counted, dropT_run]
  rfl

end Tiling.Poly
