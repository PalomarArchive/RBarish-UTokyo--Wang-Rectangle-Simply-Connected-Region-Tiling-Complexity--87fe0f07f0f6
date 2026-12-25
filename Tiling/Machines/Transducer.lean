module

public import Complexity.StackCompile
public import Complexity.StackProgram
import Lean.Elab.Tactic.Omega

/-!
# Finite-state transducers run in polynomial time

A transducer reads a binary word from left to right with finitely many states, writes at most
one bit for every bit that it reads, and may write one more bit at the end. The function that
it computes is computed in polynomial time by a machine: a program on two stacks reads the
input from the first stack, collects the output on the second, and moves it back.
-/

@[expose] public section

namespace Tiling

open Complexity
open Complexity.StackMachine (Registers set branch)
open Complexity.StackProgram (Program Encoding Op)

/-- A finite-state transducer on binary words. -/
structure Transducer where
  /-- One less than the number of states. -/
  states : Nat
  /-- The state before the first letter. -/
  start : Fin (states + 1)
  /-- The next state and the bit written, if any, on reading a letter. -/
  next : Fin (states + 1) → Bool → Fin (states + 1) × Option Bool
  /-- The bit written, if any, at the end of the word. -/
  flush : Fin (states + 1) → Option Bool

namespace Transducer

variable (T : Transducer)

/-- The word written from the state `q` on the word `w`. -/
def runFrom : Fin (T.states + 1) → List Bool → List Bool
  | q, [] => (T.flush q).toList
  | q, b :: w => (T.next q b).2.toList ++ runFrom (T.next q b).1 w

/-- The word written on `w`. -/
def run (w : List Bool) : List Bool := T.runFrom T.start w

theorem length_runFrom_le (q : Fin (T.states + 1)) (w : List Bool) :
    (T.runFrom q w).length ≤ w.length + 1 := by
  induction w generalizing q with
  | nil => simp only [runFrom, List.length_nil]; cases T.flush q <;> simp
  | cons b w ih =>
    simp only [runFrom, List.length_append, List.length_cons]
    have := ih (T.next q b).1
    cases (T.next q b).2 <;> simp <;> omega

/-- The labels of the program: read in a state, write a bit and read in a state, and six
fixed labels for moving the output back. -/
abbrev Label := Sum (Fin (T.states + 1)) (Sum (Sum (Fin (T.states + 1)) (Fin (T.states + 1))) (Fin 6))

/-- Read the next letter in the state `q`. -/
def lRead (q : Fin (T.states + 1)) : T.Label := .inl q

/-- Write the bit `c`, then read in the state `q`. -/
def lWrite (c : Bool) (q : Fin (T.states + 1)) : T.Label :=
  .inr (.inl (if c then .inr q else .inl q))

/-- A fixed label. -/
def lFix (k : Fin 6) : T.Label := .inr (.inr k)

/-- The label after reading the letter `b` in the state `q`. -/
def lAfter (q : Fin (T.states + 1)) (b : Bool) : T.Label :=
  match (T.next q b).2 with
  | none => T.lRead (T.next q b).1
  | some c => T.lWrite c (T.next q b).1

/-- The label at the end of the input in the state `q`. -/
def lEnd (q : Fin (T.states + 1)) : T.Label :=
  match T.flush q with
  | none => T.lFix 0
  | some c => T.lFix (if c then 5 else 4)

/-- The stack program of the transducer. Register 0 holds the input, register 1 collects the
output in reverse; at the end the output is moved to register 0. -/
def program : Program 1 T.Label where
  start := T.lRead T.start
  code := fun l =>
    match l with
    | .inl q => .pop 0 (T.lEnd q) (T.lAfter q false) (T.lAfter q true)
    | .inr (.inl (.inl q)) => .push 1 false (T.lRead q)
    | .inr (.inl (.inr q)) => .push 1 true (T.lRead q)
    | .inr (.inr k) =>
      if k = 0 then .pop 1 (T.lFix 3) (T.lFix 1) (T.lFix 2)
      else if k = 1 then .push 0 false (T.lFix 0)
      else if k = 2 then .push 0 true (T.lFix 0)
      else if k = 3 then .halt true
      else if k = 4 then .push 1 false (T.lFix 0)
      else .push 1 true (T.lFix 0)

/-- The encoding of the labels. -/
def encoding : Encoding T.Label :=
  (Encoding.fin T.states).sum
    (((Encoding.fin T.states).sum (Encoding.fin T.states)).sum (Encoding.fin 5))

/-- The stack machine of the transducer. -/
def machine : StackMachine.Machine := StackProgram.compile T.program T.encoding

end Transducer

/-- Two registers with the given contents. -/
def regs (a b : List Bool) : Registers 1 := fun j => if j = 0 then a else b

@[simp] theorem regs_zero (a b : List Bool) : regs a b 0 = a := rfl
@[simp] theorem regs_one (a b : List Bool) : regs a b 1 = b := rfl

@[simp] theorem set_regs_zero (a b c : List Bool) : set (regs a b) 0 c = regs c b := by
  funext j
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

@[simp] theorem set_regs_one (a b c : List Bool) : set (regs a b) 1 c = regs a c := by
  funext j
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

namespace Transducer

variable (T : Transducer)

theorem run_step {q : T.Label} {r : Registers 1} {q' : T.Label} {r' : Registers 1}
    (h : StackProgram.step T.program q r = .inr (q', r')) (fuel : Nat) :
    StackProgram.run T.program (fuel + 1) q r = StackProgram.run T.program fuel q' r' := by
  simp [StackProgram.run, h]

theorem step_read_nil (q : Fin (T.states + 1)) (acc : List Bool) :
    StackProgram.step T.program (T.lRead q) (regs [] acc) = .inr (T.lEnd q, regs [] acc) := by
  simp [StackProgram.step, program, lRead, branch]

theorem step_read_cons (q : Fin (T.states + 1)) (b : Bool) (w acc : List Bool) :
    StackProgram.step T.program (T.lRead q) (regs (b :: w) acc) = .inr (T.lAfter q b, regs w acc) := by
  cases b <;> simp [StackProgram.step, program, lRead, branch]

theorem step_write (c : Bool) (q : Fin (T.states + 1)) (w acc : List Bool) :
    StackProgram.step T.program (T.lWrite c q) (regs w acc) = .inr (T.lRead q, regs w (c :: acc)) := by
  cases c <;> simp [StackProgram.step, program, lWrite]

theorem step_fix4 (w acc : List Bool) :
    StackProgram.step T.program (T.lFix 4) (regs w acc) = .inr (T.lFix 0, regs w (false :: acc)) := by
  simp [StackProgram.step, program, lFix]

theorem step_fix5 (w acc : List Bool) :
    StackProgram.step T.program (T.lFix 5) (regs w acc) = .inr (T.lFix 0, regs w (true :: acc)) := by
  simp [StackProgram.step, program, lFix]

theorem step_fix0_nil (out : List Bool) :
    StackProgram.step T.program (T.lFix 0) (regs out []) = .inr (T.lFix 3, regs out []) := by
  simp [StackProgram.step, program, lFix, branch]

theorem step_fix0_cons (c : Bool) (out acc : List Bool) :
    StackProgram.step T.program (T.lFix 0) (regs out (c :: acc)) =
      .inr (T.lFix (if c then 2 else 1), regs out acc) := by
  cases c <;> simp [StackProgram.step, program, lFix, branch]

theorem step_fix1 (out acc : List Bool) :
    StackProgram.step T.program (T.lFix 1) (regs out acc) = .inr (T.lFix 0, regs (false :: out) acc) := by
  simp [StackProgram.step, program, lFix]

theorem step_fix2 (out acc : List Bool) :
    StackProgram.step T.program (T.lFix 2) (regs out acc) = .inr (T.lFix 0, regs (true :: out) acc) := by
  simp [StackProgram.step, program, lFix]

theorem step_fix3 (out acc : List Bool) :
    StackProgram.step T.program (T.lFix 3) (regs out acc) = .inl (true, regs out acc) := by
  simp [StackProgram.step, program, lFix]

/-- Reading: from the state `q` with the input `w`, the program reaches the fixed label 0 with
the output of `w` collected in reverse, within `2 |w| + 2` instructions. -/
theorem run_read (w : List Bool) (q : Fin (T.states + 1)) (acc : List Bool) :
    ∃ t, t ≤ 2 * w.length + 2 ∧ ∀ fuel,
      StackProgram.run T.program (fuel + t) (T.lRead q) (regs w acc) =
        StackProgram.run T.program fuel (T.lFix 0)
          (regs [] ((T.runFrom q w).reverse ++ acc)) := by
  induction w generalizing q acc with
  | nil =>
    cases hf : T.flush q with
    | none =>
      refine ⟨1, by omega, fun fuel => ?_⟩
      rw [T.run_step (T.step_read_nil q acc)]
      simp [lEnd, hf, runFrom]
    | some c =>
      refine ⟨2, by omega, fun fuel => ?_⟩
      rw [show fuel + 2 = (fuel + 1) + 1 from rfl, T.run_step (T.step_read_nil q acc)]
      cases c
      · simp only [lEnd, hf, Bool.false_eq_true, ite_false]
        rw [T.run_step (T.step_fix4 [] acc)]
        simp [runFrom, hf]
      · simp only [lEnd, hf, ite_true]
        rw [T.run_step (T.step_fix5 [] acc)]
        simp [runFrom, hf]
  | cons b w ih =>
    cases ho : (T.next q b).2 with
    | none =>
      obtain ⟨t, ht, h⟩ := ih (T.next q b).1 acc
      refine ⟨t + 1, by simp only [List.length_cons]; omega, fun fuel => ?_⟩
      rw [show fuel + (t + 1) = (fuel + t) + 1 from rfl,
        T.run_step (T.step_read_cons q b w acc)]
      simp only [lAfter, ho]
      rw [h fuel]
      simp [runFrom, ho]
    | some c =>
      obtain ⟨t, ht, h⟩ := ih (T.next q b).1 (c :: acc)
      refine ⟨t + 2, by simp only [List.length_cons]; omega, fun fuel => ?_⟩
      rw [show fuel + (t + 2) = ((fuel + t) + 1) + 1 from rfl,
        T.run_step (T.step_read_cons q b w acc)]
      simp only [lAfter, ho]
      rw [T.run_step (T.step_write c (T.next q b).1 w acc), h fuel]
      simp [runFrom, ho]

/-- Moving the output back takes two instructions for every bit and two more. -/
theorem run_back (acc out : List Bool) :
    StackProgram.run T.program (2 * acc.length + 2) (T.lFix 0) (regs out acc) =
      some (true, regs (acc.reverse ++ out) []) := by
  induction acc generalizing out with
  | nil =>
    rw [show 2 * ([] : List Bool).length + 2 = 1 + 1 from rfl,
      T.run_step (T.step_fix0_nil out)]
    simp [StackProgram.run, T.step_fix3]
  | cons c acc ih =>
    rw [show 2 * (c :: acc).length + 2 = ((2 * acc.length + 2) + 1) + 1 by
      simp only [List.length_cons]; omega,
      T.run_step (T.step_fix0_cons c out acc)]
    cases c
    · simp only [Bool.false_eq_true, ite_false]
      rw [T.run_step (T.step_fix1 out acc), ih]
      simp
    · simp only [ite_true]
      rw [T.run_step (T.step_fix2 out acc), ih]
      simp

/-- The stack machine computes the transducer within `4 n + 6` instructions. -/
theorem machine_run (input : List Bool) :
    ∃ time registers, time ≤ 4 * input.length + 6 ∧
      StackMachine.runInput T.machine time input = some (true, registers) ∧
      registers 0 = T.run input := by
  obtain ⟨t, ht, h⟩ := T.run_read input T.start []
  have hlen := T.length_runFrom_le T.start input
  refine ⟨(2 * (T.runFrom T.start input).length + 2) + t, regs (T.run input) [], by omega, ?_, rfl⟩
  have hinit : StackMachine.runInput T.machine
      ((2 * (T.runFrom T.start input).length + 2) + t) input =
      StackProgram.run T.program ((2 * (T.runFrom T.start input).length + 2) + t)
        T.program.start (regs input []) := by
    exact StackProgram.compile_run T.program T.encoding _ T.program.start (regs input [])
  rw [hinit]
  show StackProgram.run T.program _ (T.lRead T.start) (regs input []) = _
  rw [h, List.append_nil]
  have hb := T.run_back (T.runFrom T.start input).reverse []
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at hb
  exact hb

/-- **The function computed by a finite-state transducer is computable in polynomial
time.** -/
theorem polyTime : PolyTime T.run := by
  apply StackCompile.polyTime_of_stack T.machine (fun n => 4 * n + 6)
  · exact ((PolynomialBound.constant 4).mul PolynomialBound.identity).add
      (PolynomialBound.constant 6)
  · exact T.machine_run

end Transducer

end Tiling
