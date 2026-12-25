module

public import Complexity.TapeToStacks
public import Complexity.StackCompile
import Lean.Elab.Tactic.Omega

/-!
# Combinators for Boolean stack programs

Two combinators on the stack programs of the Cook–Levin development, with exact instruction
counts:

* `mapReg σ p` runs the program `p` on a larger register file, through an injective renaming
  `σ` of its registers; all other registers are left untouched (`exec_mapReg`);
* `branch p q₁ q₂` runs `p` and then `q₁` or `q₂` according to the decision of `p`
  (`exec_branch_true`, `exec_branch_false`).

The file also provides register files with four registers (`regs4`) and the theorem that turns a
counted stack computation with a decision into membership in P (`inP_of_stack`).
-/

@[expose] public section

namespace Tiling.Poly

open Complexity
open Complexity.StackMachine (Registers set branch)
open Complexity.StackProgram

/-! ## Renaming registers -/

/-- The registers of a large file seen through the renaming `σ`. -/
def pullR {k m : Nat} (σ : Fin (k + 1) → Fin (m + 1)) (R : Registers m) : Registers k :=
  fun j => R (σ j)

/-- An instruction with its registers renamed by `σ`. -/
def mapOpReg {k m : Nat} {L : Type} (σ : Fin (k + 1) → Fin (m + 1)) : Op k L → Op m L
  | .halt b => .halt b
  | .goto q => .goto q
  | .push j b q => .push (σ j) b q
  | .pop j e z o => .pop (σ j) e z o
  | .peek j e z o => .peek (σ j) e z o

/-- The program `p` with its registers renamed by `σ`. -/
def mapReg {k m : Nat} {L : Type} (σ : Fin (k + 1) → Fin (m + 1)) (p : Program k L) :
    Program m L where
  start := p.start
  code := fun q => mapOpReg σ (p.code q)

theorem pullR_set {k m : Nat} (σ : Fin (k + 1) → Fin (m + 1))
    (hσ : ∀ a b, σ a = σ b → a = b) (R : Registers m) (j : Fin (k + 1)) (v : List Bool) :
    pullR σ (set R (σ j) v) = set (pullR σ R) j v := by
  funext i
  by_cases hij : i = j
  · subst hij; simp [pullR]
  · have : σ i ≠ σ j := fun h => hij (hσ i j h)
    simp [pullR, StackMachine.set, this, hij]

theorem set_frame {m : Nat} (R : Registers m) (a i : Fin (m + 1)) (v : List Bool)
    (h : a ≠ i) : set R a v i = R i := by
  simp [StackMachine.set, Ne.symm h]

/-- One step of a renamed program: it halts when the original program halts, and otherwise
moves to the same label, with the same change of the renamed registers. -/
theorem step_mapReg {k m : Nat} {L : Type} (p : Program k L) (σ : Fin (k + 1) → Fin (m + 1))
    (hσ : ∀ a b, σ a = σ b → a = b) (q : L) (R : Registers m) :
    (∃ b, step p q (pullR σ R) = .inl (b, pullR σ R) ∧ step (mapReg σ p) q R = .inl (b, R)) ∨
    (∃ q' R', step p q (pullR σ R) = .inr (q', pullR σ R') ∧
      step (mapReg σ p) q R = .inr (q', R') ∧ ∀ i, (∀ j, σ j ≠ i) → R' i = R i) := by
  cases hc : p.code q with
  | halt b =>
    exact Or.inl ⟨b, by simp [StackProgram.step, hc], by simp [StackProgram.step, mapReg, mapOpReg, hc]⟩
  | goto q' =>
    exact Or.inr ⟨q', R, by simp [StackProgram.step, hc], by simp [StackProgram.step, mapReg, mapOpReg, hc],
      fun _ _ => rfl⟩
  | push j b q' =>
    refine Or.inr ⟨q', set R (σ j) (b :: R (σ j)), ?_, ?_, ?_⟩
    · simp only [StackProgram.step, hc]; rw [pullR_set σ hσ]; rfl
    · simp [StackProgram.step, mapReg, mapOpReg, hc]
    · intro i hi; exact set_frame R _ i _ (hi j)
  | pop j e z o =>
    refine Or.inr ⟨branch (R (σ j)) e z o, set R (σ j) (R (σ j)).tail, ?_, ?_, ?_⟩
    · simp only [StackProgram.step, hc]; rw [pullR_set σ hσ]; rfl
    · simp [StackProgram.step, mapReg, mapOpReg, hc]
    · intro i hi; exact set_frame R _ i _ (hi j)
  | peek j e z o =>
    refine Or.inr ⟨branch (R (σ j)) e z o, R, ?_, ?_, fun _ _ => rfl⟩
    · simp only [StackProgram.step, hc]; rfl
    · simp [StackProgram.step, mapReg, mapOpReg, hc]

/-- **A renamed program runs as the original one**, with the same number of instructions, on
the renamed registers; the registers outside the image of `σ` are not changed. -/
theorem exec_mapReg {k m : Nat} {L : Type} (p : Program k L) (σ : Fin (k + 1) → Fin (m + 1))
    (hσ : ∀ a b, σ a = σ b → a = b) {q : L} {t : Nat} {b : Bool} {r' : Registers k}
    (R : Registers m) (h : Exec p q (pullR σ R) t (b, r')) :
    ∃ R', Exec (mapReg σ p) q R t (b, R') ∧ pullR σ R' = r' ∧
      ∀ i, (∀ j, σ j ≠ i) → R' i = R i := by
  generalize hr : pullR σ R = r at h
  generalize hres : (b, r') = res at h
  induction h generalizing R with
  | @halt q r result hs =>
    subst hr
    rcases step_mapReg p σ hσ q R with ⟨b', h1, h2⟩ | ⟨q', R', h1, _, _⟩
    · rw [h1] at hs
      cases hs
      cases hres
      exact ⟨R, .halt h2, rfl, fun _ _ => rfl⟩
    · rw [h1] at hs; cases hs
  | @next q r q' r1 t result hs _ ih =>
    subst hr
    rcases step_mapReg p σ hσ q R with ⟨b', h1, _⟩ | ⟨q'', R1, h1, h2, hframe⟩
    · rw [h1] at hs; cases hs
    · rw [h1] at hs
      cases hs
      obtain ⟨R', hex, hpull, hframe'⟩ := ih R1 rfl hres
      exact ⟨R', .next h2 hex, hpull, fun i hi => (hframe' i hi).trans (hframe i hi)⟩

/-! ## Branching on a decision -/

/-- Run `p`; if it halts with `true`, continue with `q₁`, and otherwise with `q₂`. -/
def branchP {k : Nat} {A B C : Type} (p : Program k A) (q₁ : Program k B) (q₂ : Program k C) :
    Program k (Sum A (Sum B C)) where
  start := .inl p.start
  code := fun l => match l with
    | .inl a => mapOp Sum.inl
        (fun b => .goto (if b then .inr (.inl q₁.start) else .inr (.inr q₂.start))) (p.code a)
    | .inr (.inl b) => mapOp (fun x => .inr (.inl x)) Op.halt (q₁.code b)
    | .inr (.inr c) => mapOp (fun x => .inr (.inr x)) Op.halt (q₂.code c)

theorem step_branchP_left {k : Nat} {A B C : Type} (p : Program k A) (q₁ : Program k B)
    (q₂ : Program k C) (a : A) (r : Registers k) :
    step (branchP p q₁ q₂) (.inl a) r = match step p a r with
      | .inl (b, out) => .inr ((if b then .inr (.inl q₁.start) else .inr (.inr q₂.start)), out)
      | .inr (a', out) => .inr (.inl a', out) := by
  cases hc : p.code a with
  | halt b => simp [StackProgram.step, branchP, hc, mapOp]
  | goto a' => simp [StackProgram.step, branchP, hc, mapOp]
  | push j b a' => simp [StackProgram.step, branchP, hc, mapOp]
  | pop j e z o => simp [StackProgram.step, branchP, hc, mapOp, branch_map]
  | peek j e z o => simp [StackProgram.step, branchP, hc, mapOp, branch_map]

/-- `branchP p q₁ q₂` when `p` accepts: the instruction counts add up. -/
theorem exec_branch_true {k : Nat} {A B C : Type} (p : Program k A) (q₁ : Program k B)
    (q₂ : Program k C) {a r t middle s result} (hp : Exec p a r t (true, middle))
    (hq : Exec q₁ q₁.start middle s result) :
    Exec (branchP p q₁ q₂) (.inl a) r (t + s) result := by
  apply exec_link p (branchP p q₁ q₂) Sum.inl hp
  · intro a r a' r' hs
    rw [step_branchP_left, hs]
  · intro a r hs
    refine .next (q' := .inr (.inl q₁.start)) (r' := middle) ?_ ?_
    · rw [step_branchP_left, hs]; rfl
    · exact exec_embed q₁ (branchP p q₁ q₂) (fun x => .inr (.inl x)) (fun _ => rfl) hq

/-- `branchP p q₁ q₂` when `p` rejects. -/
theorem exec_branch_false {k : Nat} {A B C : Type} (p : Program k A) (q₁ : Program k B)
    (q₂ : Program k C) {a r t middle s result} (hp : Exec p a r t (false, middle))
    (hq : Exec q₂ q₂.start middle s result) :
    Exec (branchP p q₁ q₂) (.inl a) r (t + s) result := by
  apply exec_link p (branchP p q₁ q₂) Sum.inl hp
  · intro a r a' r' hs
    rw [step_branchP_left, hs]
  · intro a r hs
    refine .next (q' := .inr (.inr q₂.start)) (r' := middle) ?_ ?_
    · rw [step_branchP_left, hs]; rfl
    · exact exec_embed q₂ (branchP p q₁ q₂) (fun x => .inr (.inr x)) (fun _ => rfl) hq

/-! ## Four registers -/

/-- A file of four registers with the given contents. -/
def regs4 (a b c d : List Bool) : Registers 3 :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

@[simp] theorem regs4_zero (a b c d : List Bool) : regs4 a b c d 0 = a := rfl
@[simp] theorem regs4_one (a b c d : List Bool) : regs4 a b c d 1 = b := rfl
@[simp] theorem regs4_two (a b c d : List Bool) : regs4 a b c d 2 = c := rfl
@[simp] theorem regs4_three (a b c d : List Bool) : regs4 a b c d 3 = d := rfl

theorem fin_four_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have hi := i.isLt
  have hn : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases hn with hn | hn | hn | hn
  · exact Or.inl (Fin.ext hn)
  · exact Or.inr (Or.inl (Fin.ext hn))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext hn)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext hn)))

@[simp] theorem set_regs4_zero (a b c d v : List Bool) : set (regs4 a b c d) 0 v = regs4 v b c d := by
  funext i; rcases fin_four_cases i with rfl | rfl | rfl | rfl <;> rfl

@[simp] theorem set_regs4_one (a b c d v : List Bool) : set (regs4 a b c d) 1 v = regs4 a v c d := by
  funext i; rcases fin_four_cases i with rfl | rfl | rfl | rfl <;> rfl

@[simp] theorem set_regs4_two (a b c d v : List Bool) : set (regs4 a b c d) 2 v = regs4 a b v d := by
  funext i; rcases fin_four_cases i with rfl | rfl | rfl | rfl <;> rfl

@[simp] theorem set_regs4_three (a b c d v : List Bool) :
    set (regs4 a b c d) 3 v = regs4 a b c v := by
  funext i; rcases fin_four_cases i with rfl | rfl | rfl | rfl <;> rfl

/-- The first three of four registers. -/
def low3 : Fin 3 → Fin 4 := Fin.castSucc

theorem low3_injective : ∀ a b, low3 a = low3 b → a = b := by
  intro a b h
  apply Fin.ext
  have := congrArg Fin.val h
  simpa [low3] using this

theorem pullR_low3 (a b c d : List Bool) : pullR low3 (regs4 a b c d) = TapeToStacks.regs a b c := by
  funext i
  rcases TapeToStacks.fin_three_cases i with rfl | rfl | rfl <;> rfl

/-- A three-register program run on the first three of four registers. -/
theorem exec_low3 {L : Type} (p : Program 2 L) {q : L} {t : Nat} {b : Bool}
    {a b' c a' b'' c' d : List Bool}
    (h : Exec p q (TapeToStacks.regs a b' c) t (b, TapeToStacks.regs a' b'' c')) :
    Exec (mapReg low3 p) q (regs4 a b' c d) t (b, regs4 a' b'' c' d) := by
  rw [← pullR_low3 a b' c d] at h
  obtain ⟨R', hex, hpull, hframe⟩ := exec_mapReg p low3 low3_injective _ h
  have h3 : R' 3 = d := hframe 3 (by
    intro j; rcases TapeToStacks.fin_three_cases j with rfl | rfl | rfl <;> decide)
  have hR : R' = regs4 a' b'' c' d := by
    funext i
    rcases fin_four_cases i with rfl | rfl | rfl | rfl
    · exact congrFun hpull 0
    · exact congrFun hpull 1
    · exact congrFun hpull 2
    · exact h3
  rw [hR] at hex
  exact hex

theorem registers_initial4 (x : List Bool) :
    (fun j : Fin 4 => if j = 0 then x else []) = regs4 x [] [] [] := by
  funext j
  rcases fin_four_cases j with rfl | rfl | rfl | rfl <;> rfl

/-! ## From counted stack computations to P -/

/-- The compiled machine of a program runs as the program, from the initial registers. -/
theorem runInput_compile {k : Nat} {L : Type} (p : Program k L) (e : Encoding L) (x : List Bool)
    {t : Nat} {res : Bool × Registers k} (R0 : Registers k)
    (hR0 : (fun j : Fin (k + 1) => if j = 0 then x else []) = R0)
    (h : Exec p p.start R0 t res) :
    StackMachine.runInput (StackProgram.compile p e) t x = some res := by
  show StackMachine.run (StackProgram.compile p e) t
    ⟨e.encode p.start, fun j : Fin (k + 1) => if j = 0 then x else []⟩ = some res
  rw [hR0]
  exact compile_exec e h

/-- **Membership in P from a stack machine.** A stack machine that halts on every input within
a polynomial number of instructions, with a decision that says whether the input belongs to
`L`, gives membership of `L` in P. -/
theorem inP_of_stack (S : StackMachine.Machine) (bound : Nat → Nat)
    (hbound : PolynomialBound bound) (dec : Word → Bool) {L : Language}
    (hS : ∀ x, ∃ t R, t ≤ bound x.length ∧ StackMachine.runInput S t x = some (dec x, R))
    (hL : ∀ x, L x ↔ dec x = true) : InP L := by
  refine ⟨StackCompile.compile S, ?_, ?_⟩
  · apply StackCompile.polynomialTimeMachine_of_stack S bound hbound
    intro x
    obtain ⟨t, R, ht, hr⟩ := hS x
    exact ⟨t, dec x, R, ht, hr⟩
  · intro x
    obtain ⟨t, R, _, hr⟩ := hS x
    rw [StackCompile.accepts_iff S x ⟨t, dec x, R, hr⟩, hL x]
    constructor
    · intro h
      exact ⟨t, R, by rw [h] at hr; exact hr⟩
    · rintro ⟨t', R', hr'⟩
      have := StackMachine.run_deterministic S _ hr hr'
      exact congrArg Prod.fst this

end Tiling.Poly
