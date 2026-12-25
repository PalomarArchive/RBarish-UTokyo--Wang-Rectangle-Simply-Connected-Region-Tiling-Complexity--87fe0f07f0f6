module

public import Tiling.Poly.Closure
import Lean.Elab.Tactic.Omega

/-!
# Iterating a polynomial-time function

`runWhile g k w` applies `g` to `w` while the first bit of the word is `1`, at most `k` times.
If the first bit is not `1` after at most `K |x|` applications to `e x`, and all the words on the
way have polynomial length, the result is computed in polynomial time (`polyTime_runWhile`):
a stack program simulates the machine of `e`, then loops, testing the first bit of the register
and simulating the machine of `g`. Every iteration costs polynomially many instructions in the
bound on the lengths, and there are at most `K |x|` iterations.

The file also proves general facts on `runWhile`: invariants, stability after the stop, and
termination by a measure that grows in every round that does not stop.
-/

@[expose] public section

namespace Tiling.Poly

open Complexity
open Complexity.StackMachine (Registers set)
open Complexity.StackProgram

/-- Apply `g` while the first bit of the word is `1`, at most `k` times. -/
def runWhile (g : Word → Word) : Nat → Word → Word
  | 0, w => w
  | k + 1, w => if w.head? = some true then runWhile g k (g w) else w

@[simp] theorem runWhile_zero (g : Word → Word) (w : Word) : runWhile g 0 w = w := rfl

theorem runWhile_succ_of_head {g : Word → Word} {w : Word} (k : Nat)
    (h : w.head? = some true) : runWhile g (k + 1) w = runWhile g k (g w) := by
  simp [runWhile, h]

/-- A word that does not start with `1` is not changed. -/
theorem runWhile_of_not_head {g : Word → Word} {w : Word} (k : Nat)
    (h : w.head? ≠ some true) : runWhile g k w = w := by
  cases k with
  | zero => rfl
  | succ k => simp [runWhile, h]

/-- Iterating `a + b` times is iterating `a` times and then `b` times. -/
theorem runWhile_add (g : Word → Word) (a b : Nat) (w : Word) :
    runWhile g (a + b) w = runWhile g b (runWhile g a w) := by
  induction a generalizing w with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    by_cases h : w.head? = some true
    · rw [Nat.succ_add, runWhile_succ_of_head _ h, runWhile_succ_of_head _ h, ih]
    · rw [runWhile_of_not_head _ h, runWhile_of_not_head (a + 1) h, runWhile_of_not_head b h]

/-- After the stop, more iterations change nothing. -/
theorem runWhile_stable {g : Word → Word} {k k' : Nat} {w : Word} (hk : k ≤ k')
    (h : (runWhile g k w).head? ≠ some true) : runWhile g k' w = runWhile g k w := by
  obtain ⟨d, rfl⟩ : ∃ d, k' = k + d := ⟨k' - k, by omega⟩
  rw [runWhile_add, runWhile_of_not_head _ h]

/-- **Invariants.** A property that holds at the start and is preserved by every application
of `g` to a word that starts with `1` holds for the result. -/
theorem runWhile_induction {g : Word → Word} (P : Word → Prop) {w : Word} (h0 : P w)
    (hstep : ∀ v, P v → v.head? = some true → P (g v)) (k : Nat) : P (runWhile g k w) := by
  induction k generalizing w with
  | zero => exact h0
  | succ k ih =>
    by_cases h : w.head? = some true
    · rw [runWhile_succ_of_head _ h]
      exact ih (hstep w h0 h)
    · rw [runWhile_of_not_head _ h]
      exact h0

/-- If `g` preserves the length, so does `runWhile g k`. -/
theorem runWhile_length {g : Word → Word} (hg : ∀ w, (g w).length = w.length) (k : Nat)
    (w : Word) : (runWhile g k w).length = w.length :=
  runWhile_induction (fun v => v.length = w.length) rfl (fun v hv _ => (hg v).trans hv) k

/-- **Termination by a measure.** Suppose that an invariant `P` bounds a measure `μ` by `M`, and
that every application of `g` to a word that starts with `1` gives a larger measure unless the
new word does not start with `1`. Then `M + 1` iterations reach a word that does not start
with `1`. -/
theorem runWhile_stop_of_measure (g : Word → Word) (P : Word → Prop) (μ : Word → Nat) (M : Nat)
    (hP : ∀ v, P v → v.head? = some true → P (g v))
    (hμ : ∀ v, P v → μ v ≤ M)
    (hinc : ∀ v, P v → v.head? = some true → (g v).head? = some true → μ v < μ (g v))
    (w : Word) (hw : P w) : (runWhile g (M + 1) w).head? ≠ some true := by
  have key : ∀ k w, P w → M < μ w + k → (runWhile g k w).head? ≠ some true := by
    intro k
    induction k with
    | zero =>
      intro w hw hlt
      have := hμ w hw
      omega
    | succ k ih =>
      intro w hw hlt
      by_cases h : w.head? = some true
      · rw [runWhile_succ_of_head _ h]
        by_cases h' : (g w).head? = some true
        · apply ih (g w) (hP w hw h)
          have := hinc w hw h h'
          omega
        · rw [runWhile_of_not_head _ h']
          exact h'
      · rw [runWhile_of_not_head _ h]
        exact h
  exact key (M + 1) w hw (by omega)

/-! ## The loop program -/

/-- One iteration: test the first bit of register `0`; if it is `1`, simulate the machine of
`g` and continue, otherwise stop. -/
def loopBody (Mg : Machine) :
    Program 2 (Sum Unit (Sum Unit (Sum Unit (TapeToStacks.NormalLabel Mg)))) :=
  peekCase (0 : Fin 3) (stop 2 false) (stop 2 false) (TapeToStacks.normalized Mg)

/-- Simulate the machine of `e`, then iterate `loopBody`. -/
def whileProg (Me Mg : Machine) :
    Program 2 (Sum (TapeToStacks.NormalLabel Me)
      (Sum Unit (Sum Unit (Sum Unit (TapeToStacks.NormalLabel Mg))))) :=
  seq (TapeToStacks.normalized Me) (loop (loopBody Mg))

/-- The encoding of the labels of `whileProg`. -/
def whileEnc (Me Mg : Machine) :
    Encoding (Sum (TapeToStacks.NormalLabel Me)
      (Sum Unit (Sum Unit (Sum Unit (TapeToStacks.NormalLabel Mg))))) :=
  Encoding.sum (TapeToStacks.normalEncoding Me)
    (Encoding.sum Encoding.unit (Encoding.sum Encoding.unit
      (Encoding.sum Encoding.unit (TapeToStacks.normalEncoding Mg))))

theorem exec_loopBody_stop (Mg : Machine) (w : Word) (hw : w.head? ≠ some true) :
    Exec (loopBody Mg) (loopBody Mg).start (TapeToStacks.regs w [] []) 2
      (false, TapeToStacks.regs w [] []) := by
  match w, hw with
  | [], _ => exact exec_peekCase_empty _ _ _ _ rfl (exec_stop 2 false _)
  | false :: tl, _ => exact exec_peekCase_zero _ _ _ _ rfl (exec_stop 2 false _)
  | true :: tl, hw => exact absurd rfl hw

theorem exec_loopBody_run (Mg : Machine) (w : Word) (hw : w.head? = some true) (tg : Nat)
    (out : Tape) (hrun : runInput Mg tg w = some (true, out)) :
    ∃ t, t ≤ 18 * (w.length + tg + 2) + 1 ∧
      Exec (loopBody Mg) (loopBody Mg).start (TapeToStacks.regs w [] []) t
        (true, TapeToStacks.regs out.output [] []) := by
  obtain ⟨t, ht, he⟩ := TapeToStacks.exec_normalized Mg tg w out hrun
  match w, hw with
  | true :: tl, _ => exact ⟨t + 1, by omega, exec_peekCase_one _ _ _ _ rfl he⟩

/-- The loop computes `runWhile`, with a polynomial number of instructions per iteration. -/
theorem loopExec_runWhile (Mg : Machine) (g : Word → Word) (cg kg : Nat)
    (hMg : ∀ w : Word, ∃ time tape, time ≤ powerBound cg kg w.length ∧
      runInput Mg time w = some (true, tape) ∧ tape.output = g w)
    (Bd : Nat) : ∀ (k : Nat) (w : Word), (runWhile g k w).head? ≠ some true →
      (∀ i, i ≤ k → (runWhile g i w).length ≤ Bd) →
      ∃ t, t ≤ k * (18 * (Bd + powerBound cg kg Bd + 2) + 1) + 2 ∧
        LoopExec (loopBody Mg) (TapeToStacks.regs w [] []) t
          (TapeToStacks.regs (runWhile g k w) [] []) := by
  intro k
  induction k with
  | zero =>
    intro w hstop _
    exact ⟨2, by omega, .exit (exec_loopBody_stop Mg w hstop)⟩
  | succ k ih =>
    intro w hstop hsize
    by_cases h : w.head? = some true
    · rw [runWhile_succ_of_head _ h] at hstop ⊢
      obtain ⟨time, tape, htime, hrun, hout⟩ := hMg w
      obtain ⟨t1, ht1, he1⟩ := exec_loopBody_run Mg w h time tape hrun
      rw [hout] at he1
      obtain ⟨t2, ht2, he2⟩ := ih (g w) hstop (by
        intro i hi
        have := hsize (i + 1) (by omega)
        rwa [runWhile_succ_of_head _ h] at this)
      have hw : w.length ≤ Bd := hsize 0 (by omega)
      have hp := powerBound_mono cg kg hw
      refine ⟨t1 + t2, ?_, .next he1 he2⟩
      rw [Nat.succ_mul]
      omega
    · rw [runWhile_of_not_head _ h]
      exact ⟨2, by omega, .exit (exec_loopBody_stop Mg w h)⟩

/-- **Iteration in polynomial time.** If `e` and `g` are computed in polynomial time, if
`K |x|` applications of `g` to `e x` reach a word that does not start with `1`, and if all
words on the way have length at most `B |x|`, where `K` and `B` are polynomially bounded, then
the result of the iteration is computed in polynomial time. -/
theorem polyTime_runWhile (e g : Word → Word) (he : PolyTime e) (hg : PolyTime g)
    (K B : Nat → Nat) (hK : PolynomialBound K) (hB : PolynomialBound B)
    (hstop : ∀ x, (runWhile g (K x.length) (e x)).head? ≠ some true)
    (hsize : ∀ x i, i ≤ K x.length → (runWhile g i (e x)).length ≤ B x.length) :
    PolyTime (fun x => runWhile g (K x.length) (e x)) := by
  obtain ⟨Me, ce, ke, hMe⟩ := he
  obtain ⟨Mg, cg, kg, hMg⟩ := hg
  apply StackCompile.polyTime_of_stack (StackProgram.compile (whileProg Me Mg) (whileEnc Me Mg))
    (fun n => 18 * (n + powerBound ce ke n + 2) +
      (K n * (18 * (B n + powerBound cg kg (B n) + 2) + 1) + 2))
    (((PolynomialBound.constant 18).mul ((PolynomialBound.identity.add
      (PolynomialBound.power ce ke)).add (PolynomialBound.constant 2))).add
      ((hK.mul (((PolynomialBound.constant 18).mul ((hB.add
        ((PolynomialBound.power cg kg).comp hB)).add (PolynomialBound.constant 2))).add
        (PolynomialBound.constant 1))).add (PolynomialBound.constant 2)))
  intro x
  obtain ⟨time, tape, htime, hrun, hout⟩ := hMe x
  obtain ⟨t1, ht1, he1⟩ := TapeToStacks.exec_normalized Me time x tape hrun
  rw [hout] at he1
  obtain ⟨t2, ht2, he2⟩ := loopExec_runWhile Mg g cg kg hMg (B x.length) (K x.length) (e x)
    (hstop x) (hsize x)
  have hex := exec_seq _ _ he1 (loop_exec _ he2)
  refine ⟨t1 + t2, TapeToStacks.regs (runWhile g (K x.length) (e x)) [] [], ?_, ?_, rfl⟩
  · omega
  · exact runInput_compile _ _ x _ (TapeToStacks.registers_initial x) hex

theorem head?_drop_one (w : Word) : (w.drop 1).head? = w[1]? := by
  cases w with
  | nil => rfl
  | cons c w => cases w <;> rfl

/-- **Membership in P by iteration.** Under the hypotheses of `polyTime_runWhile`, a language
whose members are recognized by the second bit of the result of the iteration is in P. -/
theorem inP_of_runWhile {L : Language} (e g : Word → Word) (he : PolyTime e) (hg : PolyTime g)
    (K B : Nat → Nat) (hK : PolynomialBound K) (hB : PolynomialBound B)
    (hstop : ∀ x, (runWhile g (K x.length) (e x)).head? ≠ some true)
    (hsize : ∀ x i, i ≤ K x.length → (runWhile g i (e x)).length ≤ B x.length)
    (hL : ∀ x, L x ↔ (runWhile g (K x.length) (e x))[1]? = some true) : InP L := by
  apply inP_of_polyTime (fun x => dropT.run (runWhile g (K x.length) (e x)))
    (polyTime_transducer dropT (polyTime_runWhile e g he hg K B hK hB hstop hsize))
  intro x
  rw [hL x, dropT_run, head?_drop_one]

end Tiling.Poly
