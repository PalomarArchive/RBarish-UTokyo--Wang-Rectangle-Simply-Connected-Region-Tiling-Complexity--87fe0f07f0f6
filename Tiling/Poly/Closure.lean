module

public import Tiling.Poly.Stack
public import Tiling.Poly.Gadgets
public import Complexity.Composition
public import Complexity.StackWords
import Lean.Elab.Tactic.Omega

/-!
# Closure properties of P

Membership in P is obtained from polynomial-time functions, and polynomial-time functions from
membership in P:

* `inP_of_polyTime`: if a polynomial-time function writes a word that starts with `1` exactly
  for the members of `L`, then `L` is in P;
* `polyTime_decide`: a language in P has a polynomial-time indicator function `[decide (L x)]`;
* `polyTime_append`: the concatenation of the values of two polynomial-time functions is
  computed in polynomial time; with `polyTime_const`, constant words.

The machines are stack programs of the Cook–Levin development: the simulation of a Turing
machine on three stacks, followed by a test of the first output bit, or run on the first three
of four registers while the fourth keeps a copy of the input. From these, P is closed under
complement, intersection, union and polynomial-time reductions, contains every language that
decides nothing (`inP_false`) or everything (`inP_true`), and is contained in NP.
-/

@[expose] public section

namespace Tiling.Poly

open Complexity
open Complexity.StackMachine (Registers set)
open Complexity.StackProgram

/-! ## From functions to decisions -/

/-- Simulate the machine `M`, then decide by the first bit of its output. -/
def headProg (M : Machine) :
    Program 2 (Sum (TapeToStacks.NormalLabel M) (Sum Unit (Sum Unit (Sum Unit Unit)))) :=
  seq (TapeToStacks.normalized M) (peekCase 0 (stop 2 false) (stop 2 false) (stop 2 true))

/-- The encoding of the labels of `headProg`. -/
def headEnc (M : Machine) :
    Encoding (Sum (TapeToStacks.NormalLabel M) (Sum Unit (Sum Unit (Sum Unit Unit)))) :=
  Encoding.sum (TapeToStacks.normalEncoding M)
    (Encoding.sum Encoding.unit (Encoding.sum Encoding.unit (Encoding.sum Encoding.unit Encoding.unit)))

theorem exec_headTest (w : List Bool) :
    Exec (peekCase (0 : Fin 3) (stop 2 false) (stop 2 false) (stop 2 true)) (.inl ())
      (TapeToStacks.regs w [] []) 2 (w.headD false, TapeToStacks.regs w [] []) := by
  match w with
  | [] => exact exec_peekCase_empty _ _ _ _ rfl (exec_stop 2 false _)
  | false :: tl => exact exec_peekCase_zero _ _ _ _ rfl (exec_stop 2 false _)
  | true :: tl => exact exec_peekCase_one _ _ _ _ rfl (exec_stop 2 true _)

theorem headD_eq_true_iff (w : List Bool) : w.headD false = true ↔ w.head? = some true := by
  cases w <;> simp

/-- **Membership in P from a polynomial-time function.** If a polynomial-time function writes
a word starting with `1` exactly on the members of `L`, then `L` is in P. -/
theorem inP_of_polyTime {L : Language} (f : Word → Word) (hf : PolyTime f)
    (hL : ∀ x, L x ↔ (f x).head? = some true) : InP L := by
  obtain ⟨M, c, k, hM⟩ := hf
  apply inP_of_stack (StackProgram.compile (headProg M) (headEnc M))
    (fun n => 18 * (n + powerBound c k n + 2) + 2)
    ((((PolynomialBound.constant 18).mul ((PolynomialBound.identity.add
      (PolynomialBound.power c k)).add (PolynomialBound.constant 2))).add
      (PolynomialBound.constant 2)))
    (fun x => (f x).headD false)
  · intro x
    obtain ⟨time, tape, ht, hrun, hout⟩ := hM x
    obtain ⟨t, ht', he⟩ := TapeToStacks.exec_normalized M time x tape hrun
    have hex := exec_seq _ _ he (exec_headTest tape.output)
    rw [hout] at hex
    refine ⟨t + 2, TapeToStacks.regs (f x) [] [], ?_, ?_⟩
    · have := powerBound_mono c k (Nat.le_refl x.length)
      omega
    · exact runInput_compile _ _ x _ (TapeToStacks.registers_initial x) hex
  · intro x
    rw [hL x, headD_eq_true_iff]

/-! ## From decisions to functions -/

/-- Simulate the machine `M` with either decision, then write the decision. -/
def bitProg (M : Machine) :
    Program 2 (Sum (Sum (Fin 4) (Fin 6)) (Sum (TapeToStacks.Label M) (Sum Bool Bool))) :=
  seq TapeToStacks.initializer (branchP (TapeToStacks.core M) (push 0 true) (push 0 false))

/-- The encoding of the labels of `bitProg`. -/
def bitEnc (M : Machine) :
    Encoding (Sum (Sum (Fin 4) (Fin 6)) (Sum (TapeToStacks.Label M) (Sum Bool Bool))) :=
  Encoding.sum (Encoding.sum (Encoding.fin 3) (Encoding.fin 5))
    (Encoding.sum (TapeToStacks.labelEncoding M) (Encoding.sum Encoding.bool Encoding.bool))

theorem exec_bitProg (M : Machine) (fuel : Nat) (x : List Bool) (b : Bool) (out : Tape)
    (hrun : runInput M fuel x = some (b, out)) :
    ∃ t, t ≤ 5 * x.length + 4 * fuel + 8 ∧ ∃ R : Registers 2,
      Exec (bitProg M) (bitProg M).start (TapeToStacks.regs x [] []) t (true, R) ∧ R 0 = [b] := by
  obtain ⟨time, ht, hcore⟩ := TapeToStacks.simulate_core M fuel x b out hrun []
  have hpush := exec_push (0 : Fin 3) b (TapeToStacks.resultRegs [] out)
  have hR : (set (TapeToStacks.resultRegs [] out) 0 (b :: TapeToStacks.resultRegs [] out 0)) 0 = [b] := by
    simp [TapeToStacks.resultRegs]
  cases b with
  | true =>
    exact ⟨_, by omega, _, exec_seq _ _ (TapeToStacks.exec_initializer x)
      (exec_branch_true _ _ _ hcore hpush), hR⟩
  | false =>
    exact ⟨_, by omega, _, exec_seq _ _ (TapeToStacks.exec_initializer x)
      (exec_branch_false _ _ _ hcore hpush), hR⟩

/-- **The indicator function of a language in P is computed in polynomial time.** It writes
the single bit that says whether the input belongs to `L`. -/
theorem polyTime_decide {L : Language} [DecidablePred L] (h : InP L) :
    PolyTime (fun x => [decide (L x)]) := by
  obtain ⟨M, ⟨c, k, hM⟩, hL⟩ := h
  apply StackCompile.polyTime_of_stack (StackProgram.compile (bitProg M) (bitEnc M))
    (fun n => 5 * n + 4 * powerBound c k n + 8)
    ((((PolynomialBound.constant 5).mul PolynomialBound.identity).add
      ((PolynomialBound.constant 4).mul (PolynomialBound.power c k))).add
      (PolynomialBound.constant 8))
  intro x
  obtain ⟨time, b, tape, ht, hrun⟩ := hM x
  obtain ⟨t, ht', R, hex, hR⟩ := exec_bitProg M time x b tape hrun
  have hb : b = decide (L x) := by
    have hacc : Accepts M x ↔ b = true := by
      constructor
      · rintro ⟨t', tape', hr'⟩
        have := run_deterministic M (initial M x) hrun hr'
        exact congrArg Prod.fst this
      · intro hb; subst hb; exact ⟨time, tape, hrun⟩
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff, hL x, hacc])
  refine ⟨t, R, by omega, ?_, ?_⟩
  · exact runInput_compile _ _ x _ (TapeToStacks.registers_initial x) hex
  · show R 0 = _
    rw [hR, hb]

/-- A language in P has a polynomial-time function that writes one bit, which is `1` exactly
on the members of the language. -/
theorem exists_polyTime_bit {L : Language} (h : InP L) :
    ∃ f : Word → Word, PolyTime f ∧ ∀ x, ∃ b : Bool, f x = [b] ∧ (b = true ↔ L x) := by
  classical
  exact ⟨fun x => [decide (L x)], polyTime_decide h, fun x => ⟨_, rfl, decide_eq_true_iff⟩⟩

/-! ## Concatenation -/

/-- The labels of `appendProg`. -/
abbrev AppendLabel (Mf Mg : Machine) :=
  Sum (Sum Bool (Sum (Fin 4) (Fin 6))) (Sum (TapeToStacks.NormalLabel Mf) (Sum (Fin 4)
    (Sum (Sum Bool (Sum (Fin 4) (Fin 6))) (Sum Bool (Sum (Fin 4) (Sum (TapeToStacks.NormalLabel Mg)
      (Sum (Fin 4) (Fin 4))))))))

/-- Compute the outputs of the machines `Mf` and `Mg` on the input and concatenate them. The
first three of four registers run the machines; the fourth keeps the input, then the first
output. -/
def appendProg (Mf Mg : Machine) : Program 3 (AppendLabel Mf Mg) :=
  seq (StackWords.copy (k := 3) 0 3 1)
  (seq (mapReg low3 (TapeToStacks.normalized Mf))
  (seq (StackWords.transfer (k := 3) 0 1)
  (seq (StackWords.copy (k := 3) 3 0 2)
  (seq (StackWords.clear (k := 3) 3)
  (seq (StackWords.transfer (k := 3) 1 3)
  (seq (mapReg low3 (TapeToStacks.normalized Mg))
  (seq (StackWords.transfer (k := 3) 3 1)
       (StackWords.transfer (k := 3) 1 0))))))))

/-- The encoding of the labels of `appendProg`. -/
def appendEnc (Mf Mg : Machine) : Encoding (AppendLabel Mf Mg) :=
  Encoding.sum StackWords.copyMapEncoding (Encoding.sum (TapeToStacks.normalEncoding Mf)
    (Encoding.sum (Encoding.fin 3) (Encoding.sum StackWords.copyMapEncoding
      (Encoding.sum Encoding.bool (Encoding.sum (Encoding.fin 3)
        (Encoding.sum (TapeToStacks.normalEncoding Mg)
          (Encoding.sum (Encoding.fin 3) (Encoding.fin 3))))))))

theorem exec_appendProg (Mf Mg : Machine) (x : List Bool) (tf tg : Nat) (outf outg : Tape)
    (hf : runInput Mf tf x = some (true, outf)) (hg : runInput Mg tg x = some (true, outg)) :
    ∃ t, t ≤ 55 * x.length + 34 * tf + 18 * tg + 100 ∧
      Exec (appendProg Mf Mg) (appendProg Mf Mg).start (regs4 x [] [] [])
        t (true, regs4 (outf.output ++ outg.output) [] [] []) := by
  obtain ⟨t1, ht1, he1⟩ := TapeToStacks.exec_normalized Mf tf x outf hf
  obtain ⟨t2, ht2, he2⟩ := TapeToStacks.exec_normalized Mg tg x outg hg
  have hlen := runInput_output_length_le Mf tf x (true, outf) hf
  simp only at hlen
  have s1 := StackWords.exec_copy (k := 3) 0 3 1 (by decide) (by decide) (by decide)
    (regs4 x [] [] []) rfl
  simp only [regs4_zero, regs4_three, set_regs4_three, List.length_nil] at s1
  have s2 := exec_low3 (d := x) _ he1
  have s3 := StackWords.exec_transfer (k := 3) 0 1 (by decide) (regs4 outf.output [] [] x)
  simp only [regs4_zero, regs4_one, set_regs4_zero, set_regs4_one, List.append_nil] at s3
  have s4 := StackWords.exec_copy (k := 3) 3 0 2 (by decide) (by decide) (by decide)
    (regs4 [] outf.output.reverse [] x) rfl
  simp only [regs4_zero, regs4_three, set_regs4_zero, List.length_nil] at s4
  have s5 := StackWords.exec_clear (k := 3) 3 (regs4 x outf.output.reverse [] x)
  simp only [regs4_three, set_regs4_three] at s5
  have s6 := StackWords.exec_transfer (k := 3) 1 3 (by decide) (regs4 x outf.output.reverse [] [])
  simp only [regs4_one, regs4_three, set_regs4_one, set_regs4_three, List.reverse_reverse,
    List.append_nil, List.length_reverse] at s6
  have s7 := exec_low3 (d := outf.output) _ he2
  have s8 := StackWords.exec_transfer (k := 3) 3 1 (by decide) (regs4 outg.output [] [] outf.output)
  simp only [regs4_one, regs4_three, set_regs4_one, set_regs4_three, List.append_nil] at s8
  have s9 := StackWords.exec_transfer (k := 3) 1 0 (by decide)
    (regs4 outg.output outf.output.reverse [] [])
  simp only [regs4_zero, regs4_one, set_regs4_zero, set_regs4_one, List.reverse_reverse,
    List.length_reverse] at s9
  have hex := exec_seq _ _ s1 (exec_seq _ _ s2 (exec_seq _ _ s3 (exec_seq _ _ s4
    (exec_seq _ _ s5 (exec_seq _ _ s6 (exec_seq _ _ s7 (exec_seq _ _ s8 s9)))))))
  exact ⟨_, by omega, hex⟩

/-- **Concatenation of polynomial-time functions.** -/
theorem polyTime_append {f g : Word → Word} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun x => f x ++ g x) := by
  obtain ⟨Mf, cf, kf, hMf⟩ := hf
  obtain ⟨Mg, cg, kg, hMg⟩ := hg
  apply StackCompile.polyTime_of_stack (StackProgram.compile (appendProg Mf Mg) (appendEnc Mf Mg))
    (fun n => 55 * n + 34 * powerBound cf kf n + 18 * powerBound cg kg n + 100)
    (((((PolynomialBound.constant 55).mul PolynomialBound.identity).add
      ((PolynomialBound.constant 34).mul (PolynomialBound.power cf kf))).add
      ((PolynomialBound.constant 18).mul (PolynomialBound.power cg kg))).add
      (PolynomialBound.constant 100))
  intro x
  obtain ⟨tf, outf, htf, hrf, hof⟩ := hMf x
  obtain ⟨tg, outg, htg, hrg, hog⟩ := hMg x
  obtain ⟨t, ht, hex⟩ := exec_appendProg Mf Mg x tf tg outf outg hrf hrg
  refine ⟨t, regs4 (outf.output ++ outg.output) [] [] [], by omega, ?_, ?_⟩
  · exact runInput_compile _ _ x _ (registers_initial4 x) hex
  · show regs4 (outf.output ++ outg.output) [] [] [] 0 = _
    rw [regs4_zero, hof, hog]

/-- **Constant words** are computed in polynomial time. -/
theorem polyTime_const (w : Word) : PolyTime (fun _ => w) := by
  induction w with
  | nil => exact polyTime_congr (fun x => emptyT_run x) emptyT.polyTime
  | cons b w ih =>
    exact polyTime_congr (fun x => consT_run b w) (polyTime_comp (consT b).polyTime ih)

/-- A function computed by a finite-state transducer after a polynomial-time function. -/
theorem polyTime_transducer {f : Word → Word} (T : Transducer) (hf : PolyTime f) :
    PolyTime (fun x => T.run (f x)) :=
  polyTime_comp T.polyTime hf

/-! ## Closure properties of P -/

/-- Membership in P depends only on the members of the language. -/
theorem InP.congr {L L' : Language} (h : InP L) (hLL' : ∀ x, L x ↔ L' x) : InP L' := by
  obtain ⟨M, hM, hL⟩ := h
  exact ⟨M, hM, fun x => (hLL' x).symm.trans (hL x)⟩

/-- **P is closed under complement.** -/
theorem InP.compl {L : Language} (h : InP L) : InP (fun x => ¬ L x) := by
  classical
  apply inP_of_polyTime (fun x => notT.run [decide (L x)])
    (polyTime_transducer notT (polyTime_decide h))
  intro x
  by_cases hx : L x <;> simp [hx]

/-- **P is closed under intersection.** -/
theorem InP.and {L L' : Language} (h : InP L) (h' : InP L') : InP (fun x => L x ∧ L' x) := by
  classical
  apply inP_of_polyTime (fun x => andT.run ([decide (L x)] ++ [decide (L' x)]))
    (polyTime_transducer andT (polyTime_append (polyTime_decide h) (polyTime_decide h')))
  intro x
  by_cases hx : L x <;> by_cases hx' : L' x <;> simp [hx, hx']

/-- **P is closed under union.** -/
theorem InP.or {L L' : Language} (h : InP L) (h' : InP L') : InP (fun x => L x ∨ L' x) := by
  classical
  apply inP_of_polyTime (fun x => orT.run ([decide (L x)] ++ [decide (L' x)]))
    (polyTime_transducer orT (polyTime_append (polyTime_decide h) (polyTime_decide h')))
  intro x
  by_cases hx : L x <;> by_cases hx' : L' x <;> simp [hx, hx']

/-- P is closed under implication. -/
theorem InP.imp {L L' : Language} (h : InP L) (h' : InP L') : InP (fun x => L x → L' x) := by
  apply InP.congr (InP.or (InP.compl h) h')
  intro x
  constructor
  · rintro (hx | hx) hl
    · exact absurd hl hx
    · exact hx
  · intro hx
    by_cases hl : L x
    · exact Or.inr (hx hl)
    · exact Or.inl hl

/-- **P is closed under polynomial-time reductions.** -/
theorem InP.of_polyRed {A B : Language} (hB : InP B) (h : PolyRed A B) : InP A := by
  classical
  obtain ⟨f, hf, hAB⟩ := h
  apply inP_of_polyTime (fun x => [decide (B (f x))]) (polyTime_comp (polyTime_decide hB) hf)
  intro x
  rw [hAB x]
  by_cases hx : B (f x) <;> simp [hx]

/-- A language in P that is the preimage of a language in P under a polynomial-time
function. -/
theorem InP.comp {B : Language} (hB : InP B) {f : Word → Word} (hf : PolyTime f) :
    InP (fun x => B (f x)) :=
  InP.of_polyRed hB ⟨f, hf, fun _ => Iff.rfl⟩

/-- The empty language is in P. -/
theorem inP_false : InP (fun _ => False) :=
  inP_of_polyTime (fun _ => []) (polyTime_const []) (fun _ => by simp)

/-- The language of all words is in P. -/
theorem inP_true : InP (fun _ => True) :=
  inP_of_polyTime (fun _ => [true]) (polyTime_const [true]) (fun _ => by simp)

/-- A language is in P if a polynomial-time function writes one bit that says whether the input
belongs to the language. -/
theorem inP_of_polyTime_bool {L : Language} (f : Word → Word) (hf : PolyTime f)
    (dec : Word → Bool) (hdec : ∀ x, f x = [dec x]) (hL : ∀ x, L x ↔ dec x = true) : InP L :=
  inP_of_polyTime f hf (fun x => by rw [hL x, hdec x]; simp)

/-- **P is contained in NP**: the verifier ignores the certificate. -/
theorem InP.inNP {L : Language} (h : InP L) : InNP L := by
  have hV : InP (fun y => L (headerT.run y)) := InP.comp h headerT.polyTime
  obtain ⟨M, hM, hacc⟩ := hV
  refine ⟨M, 0, 0, hM, fun x => ?_⟩
  have key : L x ↔ Accepts M (pairWords x []) := by
    rw [← hacc]
    show L x ↔ L (headerT.run (pairWords x []))
    rw [headerT_pairWords]
  constructor
  · intro hx
    exact ⟨[], by simp [powerBound_eq], key.mp hx⟩
  · rintro ⟨w, hw, ha⟩
    have h0 : w.length ≤ 0 := by
      have h1 := hw
      simp only [powerBound_eq, Nat.zero_mul] at h1
      exact h1
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hw0
    exact key.mpr ha

/-- **A language in P reduces to every language with a yes-instance and a no-instance.** -/
theorem polyRed_of_inP {A B : Language} (hA : InP A) {y n : Word} (hy : B y) (hn : ¬ B n) :
    PolyRed A B := by
  classical
  have h1 : PolyTime (fun x => (gateT true).run ([decide (A x)] ++ y)) :=
    polyTime_transducer _ (polyTime_append (polyTime_decide hA) (polyTime_const y))
  have h2 : PolyTime (fun x => (gateT false).run ([decide (A x)] ++ n)) :=
    polyTime_transducer _ (polyTime_append (polyTime_decide hA) (polyTime_const n))
  refine ⟨fun x => if A x then y else n, ?_, ?_⟩
  · apply polyTime_congr _ (polyTime_append h1 h2)
    intro x
    by_cases hx : A x <;> simp [hx]
  · intro x
    by_cases hx : A x <;> simp [hx, hy, hn]

end Tiling.Poly
