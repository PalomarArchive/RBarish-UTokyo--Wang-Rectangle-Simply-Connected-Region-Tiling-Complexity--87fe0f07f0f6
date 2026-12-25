module

public import Complexity.StackTableauEmitter
public import Complexity.EmitterTools
import Lean.Elab.Tactic.Omega

/-!
# Formulas with bounded existential quantifiers

`Fm n` is the type of formulas over a binary word with `n` free numeric variables: tests of
the bits of the word at positions given by numeric expressions, comparisons of numeric
expressions, conjunctions, disjunctions, and existential quantifiers bounded by a numeric
expression. Variables are de Bruijn indices: under `ex bound f`, the variable `0` of `f` is the
quantified value and the variable `i + 1` of `f` is the variable `i` outside.

A formula has a meaning (`Fm.eval`, a proposition), a truth value (`Fm.evalB`), and a number of
witnesses (`Fm.count`): the number of choices of the quantified values that make the atomic
tests true. A formula is compiled to a formula emitter of the Cook–Levin development
(`Fm.prog`) that runs a given emitter once for every witness (`emit_prog`). The file also
provides substitution of numeric expressions for variables (`substF`), with its effect on all
three meanings, and derived formulas (equality, strict order, tests of single bits, finite
disjunctions and conjunctions).
-/

@[expose] public section

namespace Tiling.Poly

open Complexity Complexity.StackTableauEmitter

/-! ## Environments -/

@[simp] theorem extend_at_one {n : Nat} (a : Nat) (env : Env (n + 1)) :
    extend a env 1 = env 0 := rfl
@[simp] theorem extend_at_two {n : Nat} (a : Nat) (env : Env (n + 2)) :
    extend a env 2 = env 1 := rfl
@[simp] theorem extend_at_three {n : Nat} (a : Nat) (env : Env (n + 3)) :
    extend a env 3 = env 2 := rfl
@[simp] theorem extend_at_four {n : Nat} (a : Nat) (env : Env (n + 4)) :
    extend a env 4 = env 3 := rfl
@[simp] theorem extend_at_five {n : Nat} (a : Nat) (env : Env (n + 5)) :
    extend a env 5 = env 4 := rfl
@[simp] theorem extend_at_six {n : Nat} (a : Nat) (env : Env (n + 6)) :
    extend a env 6 = env 5 := rfl
@[simp] theorem extend_at_seven {n : Nat} (a : Nat) (env : Env (n + 7)) :
    extend a env 7 = env 6 := rfl
@[simp] theorem extend_at_eight {n : Nat} (a : Nat) (env : Env (n + 8)) :
    extend a env 8 = env 7 := rfl
@[simp] theorem extend_at_nine {n : Nat} (a : Nat) (env : Env (n + 9)) :
    extend a env 9 = env 8 := rfl
@[simp] theorem extend_at_ten {n : Nat} (a : Nat) (env : Env (n + 10)) :
    extend a env 10 = env 9 := rfl

/-! ## Substitution in numeric expressions -/

/-- Replace every variable `i` of a numeric expression by the expression `s i`. -/
def substE {n m : Nat} (s : Fin n → NumExpr m) : NumExpr n → NumExpr m
  | .var i => s i
  | .const c => .const c
  | .add a b => .add (substE s a) (substE s b)
  | .mul a b => .mul (substE s a) (substE s b)
  | .sub a b => .sub (substE s a) (substE s b)
  | .pred a => .pred (substE s a)

@[simp] theorem eval_substE {n m : Nat} (s : Fin n → NumExpr m) (e : NumExpr n) (env : Env m) :
    (substE s e).eval env = e.eval (fun i => (s i).eval env) := by
  induction e with
  | var i => rfl
  | const c => rfl
  | add a b iha ihb => simp only [substE, NumExpr.eval, iha, ihb]
  | mul a b iha ihb => simp only [substE, NumExpr.eval, iha, ihb]
  | sub a b iha ihb => simp only [substE, NumExpr.eval, iha, ihb]
  | pred a ih => simp only [substE, NumExpr.eval, ih]

/-- A substitution under one more binder: the new variable `0` stays, the others are
substituted and lifted. -/
def liftS {n m : Nat} (s : Fin n → NumExpr m) : Fin (n + 1) → NumExpr (m + 1) :=
  Fin.cases (.var 0) (fun i => (s i).lift)

theorem eval_liftS {n m : Nat} (s : Fin n → NumExpr m) (v : Nat) (env : Env m) :
    (fun i => (liftS s i).eval (extend v env)) = extend v (fun i => (s i).eval env) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp [liftS]

/-! ## Renaming the variables of emitters -/

/-- A renaming of variables under one more binder. -/
def liftRen {n m : Nat} (f : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.cases 0 (fun i => (f i).succ)

theorem extend_liftRen {n m : Nat} (f : Fin n → Fin m) (v : Nat) (env : Env m) :
    (fun i => extend v env (liftRen f i)) = extend v (fun i => env (f i)) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rfl

/-- Rename the variables of an emitter. -/
def renameP : {n m : Nat} → (Fin n → Fin m) → ClauseProgram n → ClauseProgram m
  | _, _, f, .clause lits => .clause (lits.map (fun l => ⟨l.index.rename f, l.positive⟩))
  | _, _, f, .seq a b => .seq (renameP f a) (renameP f b)
  | _, _, f, .forDown b body => .forDown (b.rename f) (renameP (liftRen f) body)
  | _, _, f, .ifLe a b y n => .ifLe (a.rename f) (b.rename f) (renameP f y) (renameP f n)
  | _, _, f, .ifInput i e z o =>
      .ifInput (i.rename f) (renameP f e) (renameP f z) (renameP f o)

theorem emit_renameP : ∀ {n m : Nat} (f : Fin n → Fin m) (P : ClauseProgram n)
    (u : List Bool) (env : Env m), (renameP f P).emit u env = P.emit u (fun i => env (f i))
  | _, _, f, .clause lits, u, env => by
    simp only [renameP, ClauseProgram.emit_clause, List.map_map]
    congr 2
    funext l
    simp [LiteralExpr.eval]
  | _, _, f, .seq a b, u, env => by
    simp only [renameP, ClauseProgram.emit_seq, emit_renameP f a, emit_renameP f b]
  | _, _, f, .forDown b body, u, env => by
    simp only [renameP, ClauseProgram.emit_forDown, NumExpr.eval_rename]
    congr 1
    funext i
    rw [emit_renameP (liftRen f) body, extend_liftRen]
  | _, _, f, .ifLe a b y n, u, env => by
    simp only [renameP, ClauseProgram.emit, NumExpr.eval_rename, emit_renameP f y,
      emit_renameP f n]
  | _, _, f, .ifInput i e z o, u, env => by
    simp only [renameP, ClauseProgram.emit, NumExpr.eval_rename, emit_renameP f e,
      emit_renameP f z, emit_renameP f o]

/-- An emitter used under one more binder. -/
def liftP {n : Nat} (P : ClauseProgram n) : ClauseProgram (n + 1) := renameP Fin.succ P

@[simp] theorem emit_liftP {n : Nat} (P : ClauseProgram n) (u : List Bool) (v : Nat)
    (env : Env n) : (liftP P).emit u (extend v env) = P.emit u env := by
  rw [liftP, emit_renameP]
  rfl

/-! ## Repetition -/

/-- The list `K` repeated `c` times. -/
def repL {α : Type} : Nat → List α → List α
  | 0, _ => []
  | c + 1, K => K ++ repL c K

@[simp] theorem repL_zero {α : Type} (K : List α) : repL 0 K = [] := rfl

theorem repL_succ {α : Type} (c : Nat) (K : List α) : repL (c + 1) K = K ++ repL c K := rfl

theorem repL_one {α : Type} (K : List α) : repL 1 K = K := by simp [repL]

theorem repL_add {α : Type} (a b : Nat) (K : List α) : repL (a + b) K = repL a K ++ repL b K := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add, repL_succ, repL_succ, ih, List.append_assoc]

theorem repL_mul {α : Type} (a b : Nat) (K : List α) : repL (a * b) K = repL a (repL b K) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, Nat.add_comm, repL_add, ih, repL_succ]

theorem repL_singleton {α : Type} (c : Nat) (x : α) : repL c [x] = List.replicate c x := by
  induction c with
  | zero => rfl
  | succ c ih => rw [repL_succ, ih, List.replicate_succ]; rfl

/-- The sum `F 0 + ⋯ + F (b - 1)`. -/
def sumBelow (b : Nat) (F : Nat → Nat) : Nat :=
  match b with
  | 0 => 0
  | b + 1 => sumBelow b F + F b

theorem sumBelow_pos_iff (b : Nat) (F : Nat → Nat) : 0 < sumBelow b F ↔ ∃ i, i < b ∧ 0 < F i := by
  induction b with
  | zero => simp [sumBelow]
  | succ b ih =>
    simp only [sumBelow]
    constructor
    · intro h
      by_cases hF : 0 < F b
      · exact ⟨b, by omega, hF⟩
      · obtain ⟨i, hi, hFi⟩ := ih.mp (by omega)
        exact ⟨i, by omega, hFi⟩
    · rintro ⟨i, hi, hFi⟩
      by_cases hib : i = b
      · subst hib; omega
      · have := ih.mpr ⟨i, by omega, hFi⟩
        omega

theorem flatMap_range_reverse_repL {α : Type} (b : Nat) (F : Nat → Nat) (K : List α) :
    (List.range b).reverse.flatMap (fun i => repL (F i) K) = repL (sumBelow b F) K := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [range_reverse_succ_flatMap, ih, sumBelow, Nat.add_comm, repL_add]

/-! ## Formulas -/

/-- The value of a test of the bit of `u` at the position `p`: `onNone` beyond the end of the
word, `onZero` and `onOne` on the bits `0` and `1`. -/
def inpVal (u : List Bool) (p : Nat) (onNone onZero onOne : Bool) : Bool :=
  match u[p]? with
  | none => onNone
  | some false => onZero
  | some true => onOne

/-- Formulas over a binary word with `n` free numeric variables and bounded existential
quantifiers. -/
inductive Fm : Nat → Type where
  /-- True. -/
  | tt {n : Nat} : Fm n
  /-- False. -/
  | ff {n : Nat} : Fm n
  /-- A test of the bit at the position `pos`, with the values for no bit, `0`, and `1`. -/
  | inp {n : Nat} (pos : NumExpr n) (onNone onZero onOne : Bool) : Fm n
  /-- `a ≤ b`. -/
  | le {n : Nat} (a b : NumExpr n) : Fm n
  /-- Conjunction. -/
  | and {n : Nat} (f g : Fm n) : Fm n
  /-- Disjunction. -/
  | or {n : Nat} (f g : Fm n) : Fm n
  /-- Some value `v < bound` satisfies `f`; it is the variable `0` of `f`. -/
  | ex {n : Nat} (bound : NumExpr n) (f : Fm (n + 1)) : Fm n

namespace Fm

/-- The meaning of a formula on the word `u` in the environment `env`. -/
def eval (u : List Bool) : {n : Nat} → Fm n → Env n → Prop
  | _, .tt, _ => True
  | _, .ff, _ => False
  | _, .inp pos a b c, env => inpVal u (pos.eval env) a b c = true
  | _, .le x y, env => x.eval env ≤ y.eval env
  | _, .and f g, env => f.eval u env ∧ g.eval u env
  | _, .or f g, env => f.eval u env ∨ g.eval u env
  | _, .ex bound f, env => ∃ i, i < bound.eval env ∧ f.eval u (extend i env)

/-- The truth value of a formula. -/
def evalB (u : List Bool) : {n : Nat} → Fm n → Env n → Bool
  | _, .tt, _ => true
  | _, .ff, _ => false
  | _, .inp pos a b c, env => inpVal u (pos.eval env) a b c
  | _, .le x y, env => decide (x.eval env ≤ y.eval env)
  | _, .and f g, env => f.evalB u env && g.evalB u env
  | _, .or f g, env => f.evalB u env || g.evalB u env
  | _, .ex bound f, env => (List.range (bound.eval env)).any (fun i => f.evalB u (extend i env))

/-- The number of witnesses of a formula. -/
def count (u : List Bool) : {n : Nat} → Fm n → Env n → Nat
  | _, .tt, _ => 1
  | _, .ff, _ => 0
  | _, .inp pos a b c, env => if inpVal u (pos.eval env) a b c then 1 else 0
  | _, .le x y, env => if x.eval env ≤ y.eval env then 1 else 0
  | _, .and f g, env => f.count u env * g.count u env
  | _, .or f g, env => f.count u env + g.count u env
  | _, .ex bound f, env => sumBelow (bound.eval env) (fun i => f.count u (extend i env))

@[simp] theorem eval_tt {n : Nat} (u : List Bool) (env : Env n) : (tt : Fm n).eval u env := trivial
@[simp] theorem eval_ff {n : Nat} (u : List Bool) (env : Env n) : ¬ (ff : Fm n).eval u env := id
@[simp] theorem eval_inp {n : Nat} (u : List Bool) (pos : NumExpr n) (a b c : Bool) (env : Env n) :
    (inp pos a b c).eval u env ↔ inpVal u (pos.eval env) a b c = true := Iff.rfl
@[simp] theorem eval_le {n : Nat} (u : List Bool) (x y : NumExpr n) (env : Env n) :
    (le x y).eval u env ↔ x.eval env ≤ y.eval env := Iff.rfl
@[simp] theorem eval_and {n : Nat} (u : List Bool) (f g : Fm n) (env : Env n) :
    (and f g).eval u env ↔ f.eval u env ∧ g.eval u env := Iff.rfl
@[simp] theorem eval_or {n : Nat} (u : List Bool) (f g : Fm n) (env : Env n) :
    (or f g).eval u env ↔ f.eval u env ∨ g.eval u env := Iff.rfl
@[simp] theorem eval_ex {n : Nat} (u : List Bool) (bound : NumExpr n) (f : Fm (n + 1))
    (env : Env n) :
    (ex bound f).eval u env ↔ ∃ i, i < bound.eval env ∧ f.eval u (extend i env) := Iff.rfl

/-- The truth value is the meaning. -/
theorem evalB_eq_true : ∀ {n : Nat} (φ : Fm n) (u : List Bool) (env : Env n),
    φ.evalB u env = true ↔ φ.eval u env
  | _, .tt, _, _ => by simp [evalB]
  | _, .ff, _, _ => by simp [evalB]
  | _, .inp pos a b c, _, _ => by simp [evalB]
  | _, .le x y, _, _ => by simp [evalB]
  | _, .and f g, u, env => by
    simp only [evalB, eval, Bool.and_eq_true, evalB_eq_true f, evalB_eq_true g]
  | _, .or f g, u, env => by
    simp only [evalB, eval, Bool.or_eq_true, evalB_eq_true f, evalB_eq_true g]
  | _, .ex bound f, u, env => by
    simp only [evalB, eval, List.any_eq_true, List.mem_range, evalB_eq_true f]

/-- A formula has a witness exactly if it holds. -/
theorem count_pos : ∀ {n : Nat} (φ : Fm n) (u : List Bool) (env : Env n),
    0 < φ.count u env ↔ φ.eval u env
  | _, .tt, _, _ => by simp [count]
  | _, .ff, _, _ => by simp [count]
  | _, .inp pos a b c, u, env => by
    simp only [count, eval]
    split <;> simp_all
  | _, .le x y, u, env => by
    simp only [count, eval]
    split <;> simp_all
  | _, .and f g, u, env => by
    simp only [count, eval, ← count_pos f, ← count_pos g]
    constructor
    · intro h
      exact ⟨Nat.pos_of_mul_pos_right h, Nat.pos_of_mul_pos_left h⟩
    · rintro ⟨h1, h2⟩
      exact Nat.mul_pos h1 h2
  | _, .or f g, u, env => by
    simp only [count, eval, ← count_pos f, ← count_pos g]
    omega
  | _, .ex bound f, u, env => by
    simp only [count, eval, sumBelow_pos_iff, count_pos f]

theorem evalB_eq_decide_count {n : Nat} (φ : Fm n) (u : List Bool) (env : Env n) :
    φ.evalB u env = decide (0 < φ.count u env) := by
  apply Bool.eq_iff_iff.mpr
  rw [evalB_eq_true, decide_eq_true_iff, count_pos]

/-! ## Compilation to emitters -/

/-- The emitter that runs the emitter `k` once for every witness of the formula. -/
def prog : {n : Nat} → Fm n → ClauseProgram n → ClauseProgram n
  | _, .tt, k => k
  | _, .ff, _ => .skip
  | _, .inp pos a b c, k =>
      .ifInput pos (if a then k else .skip) (if b then k else .skip) (if c then k else .skip)
  | _, .le x y, k => .ifLe x y k .skip
  | _, .and f g, k => f.prog (g.prog k)
  | _, .or f g, k => .seq (f.prog k) (g.prog k)
  | _, .ex bound f, k => .forDown bound (f.prog (liftP k))

theorem emit_ite_skip {n : Nat} (c : Bool) (k : ClauseProgram n) (u : List Bool) (env : Env n) :
    (if c then k else ClauseProgram.skip).emit u env = repL (if c then 1 else 0) (k.emit u env) := by
  cases c <;> simp [repL_one]

/-- **The emitter of a formula runs its continuation once for every witness.** -/
theorem emit_prog : ∀ {n : Nat} (φ : Fm n) (k : ClauseProgram n) (u : List Bool) (env : Env n),
    (φ.prog k).emit u env = repL (φ.count u env) (k.emit u env)
  | _, .tt, k, u, env => by simp [prog, count, repL_one]
  | _, .ff, k, u, env => by simp [prog, count]
  | _, .inp pos a b c, k, u, env => by
    simp only [prog, count, ClauseProgram.emit, inpVal]
    split <;> rename_i h <;> simp only [h] <;> exact emit_ite_skip _ k u env
  | _, .le x y, k, u, env => by
    simp only [prog, count, ClauseProgram.emit]
    split <;> simp [repL_one]
  | _, .and f g, k, u, env => by
    simp only [prog, count, emit_prog f, emit_prog g, repL_mul]
  | _, .or f g, k, u, env => by
    simp only [prog, count, ClauseProgram.emit_seq, emit_prog f, emit_prog g, repL_add]
  | _, .ex bound f, k, u, env => by
    simp only [prog, count, ClauseProgram.emit_forDown]
    have : (fun i => (f.prog (liftP k)).emit u (extend i env)) =
        (fun i => repL (f.count u (extend i env)) (k.emit u env)) := by
      funext i
      rw [emit_prog f, emit_liftP]
    rw [this, flatMap_range_reverse_repL]

/-! ## Substitution in formulas -/

/-- Replace every free variable `i` of a formula by the numeric expression `s i`. -/
def substF : {n m : Nat} → (Fin n → NumExpr m) → Fm n → Fm m
  | _, _, _, .tt => .tt
  | _, _, _, .ff => .ff
  | _, _, s, .inp pos a b c => .inp (substE s pos) a b c
  | _, _, s, .le x y => .le (substE s x) (substE s y)
  | _, _, s, .and f g => .and (substF s f) (substF s g)
  | _, _, s, .or f g => .or (substF s f) (substF s g)
  | _, _, s, .ex bound f => .ex (substE s bound) (substF (liftS s) f)

/-- **Substitution lemma** for the meaning of formulas. -/
@[simp] theorem eval_substF : ∀ {n m : Nat} (s : Fin n → NumExpr m) (φ : Fm n) (u : List Bool)
    (env : Env m), (substF s φ).eval u env ↔ φ.eval u (fun i => (s i).eval env)
  | _, _, _, .tt, _, _ => Iff.rfl
  | _, _, _, .ff, _, _ => Iff.rfl
  | _, _, s, .inp pos a b c, u, env => by simp [substF]
  | _, _, s, .le x y, u, env => by simp [substF]
  | _, _, s, .and f g, u, env => by
    simp only [substF, eval, eval_substF s f, eval_substF s g]
  | _, _, s, .or f g, u, env => by
    simp only [substF, eval, eval_substF s f, eval_substF s g]
  | _, _, s, .ex bound f, u, env => by
    simp only [substF, eval, eval_substE, eval_substF (liftS s) f, eval_liftS]

/-- Substitution lemma for the number of witnesses. -/
theorem count_substF : ∀ {n m : Nat} (s : Fin n → NumExpr m) (φ : Fm n) (u : List Bool)
    (env : Env m), (substF s φ).count u env = φ.count u (fun i => (s i).eval env)
  | _, _, _, .tt, _, _ => rfl
  | _, _, _, .ff, _, _ => rfl
  | _, _, s, .inp pos a b c, u, env => by simp [substF, count]
  | _, _, s, .le x y, u, env => by simp [substF, count]
  | _, _, s, .and f g, u, env => by
    simp only [substF, count, count_substF s f, count_substF s g]
  | _, _, s, .or f g, u, env => by
    simp only [substF, count, count_substF s f, count_substF s g]
  | _, _, s, .ex bound f, u, env => by
    simp only [substF, count, eval_substE, count_substF (liftS s) f, eval_liftS]

/-- Substitution lemma for the truth value. -/
@[simp] theorem evalB_substF {n m : Nat} (s : Fin n → NumExpr m) (φ : Fm n) (u : List Bool)
    (env : Env m) : (substF s φ).evalB u env = φ.evalB u (fun i => (s i).eval env) := by
  rw [evalB_eq_decide_count, evalB_eq_decide_count, count_substF]

/-- Rename the free variables of a formula. -/
def rename {n m : Nat} (f : Fin n → Fin m) (φ : Fm n) : Fm m := substF (fun i => .var (f i)) φ

@[simp] theorem eval_rename {n m : Nat} (f : Fin n → Fin m) (φ : Fm n) (u : List Bool)
    (env : Env m) : (rename f φ).eval u env ↔ φ.eval u (fun i => env (f i)) := by
  rw [rename, eval_substF]
  rfl

/-- A formula used under one more binder. -/
def lift {n : Nat} (φ : Fm n) : Fm (n + 1) := rename Fin.succ φ

@[simp] theorem eval_lift {n : Nat} (φ : Fm n) (u : List Bool) (v : Nat) (env : Env n) :
    (lift φ).eval u (extend v env) ↔ φ.eval u env := by
  rw [lift, eval_rename]
  rfl

/-! ## Derived formulas -/

/-- The bit at `pos` exists and equals `b`. -/
def bit {n : Nat} (pos : NumExpr n) (b : Bool) : Fm n := inp pos false (!b) b

/-- The bit at `pos` is a `1`. -/
def one {n : Nat} (pos : NumExpr n) : Fm n := inp pos false false true

/-- The bit at `pos` is not a `1`: it is a `0` or beyond the end of the word. -/
def notOne {n : Nat} (pos : NumExpr n) : Fm n := inp pos true true false

/-- The position `pos` lies inside the word. -/
def inRange {n : Nat} (pos : NumExpr n) : Fm n := inp pos false true true

/-- `a < b`. -/
def lt {n : Nat} (a b : NumExpr n) : Fm n := le (.add a (.const 1)) b

/-- `a = b`. -/
def eq {n : Nat} (a b : NumExpr n) : Fm n := and (le a b) (le b a)

/-- `a ≠ b`. -/
def ne {n : Nat} (a b : NumExpr n) : Fm n := or (lt a b) (lt b a)

/-- The constant formula with the truth value `b`. -/
def ofBool {n : Nat} (b : Bool) : Fm n := if b then tt else ff

/-- The disjunction of a list of formulas. -/
def anyOf {n : Nat} : List (Fm n) → Fm n
  | [] => ff
  | f :: fs => or f (anyOf fs)

/-- The conjunction of a list of formulas. -/
def allOf {n : Nat} : List (Fm n) → Fm n
  | [] => tt
  | f :: fs => and f (allOf fs)

@[simp] theorem eval_bit {n : Nat} (u : List Bool) (pos : NumExpr n) (b : Bool) (env : Env n) :
    (bit pos b).eval u env ↔ u[pos.eval env]? = some b := by
  simp only [bit, eval_inp, inpVal]
  split <;> cases b <;> simp_all

@[simp] theorem eval_one {n : Nat} (u : List Bool) (pos : NumExpr n) (env : Env n) :
    (one pos).eval u env ↔ u[pos.eval env]? = some true := by
  simp only [one, eval_inp, inpVal]
  split <;> simp_all

@[simp] theorem eval_notOne {n : Nat} (u : List Bool) (pos : NumExpr n) (env : Env n) :
    (notOne pos).eval u env ↔ u[pos.eval env]? ≠ some true := by
  simp only [notOne, eval_inp, inpVal]
  split <;> simp_all

@[simp] theorem eval_inRange {n : Nat} (u : List Bool) (pos : NumExpr n) (env : Env n) :
    (inRange pos).eval u env ↔ pos.eval env < u.length := by
  simp only [inRange, eval_inp, inpVal]
  cases h : u[pos.eval env]? with
  | none =>
    simp only [Bool.false_eq_true, false_iff, Nat.not_lt]
    exact List.getElem?_eq_none_iff.mp h
  | some v =>
    cases v <;> simp only [true_iff] <;> exact (List.getElem?_eq_some_iff.mp h).1

@[simp] theorem eval_lt {n : Nat} (u : List Bool) (a b : NumExpr n) (env : Env n) :
    (lt a b).eval u env ↔ a.eval env < b.eval env := by
  simp only [lt, eval_le, NumExpr.eval]
  omega

@[simp] theorem eval_eq {n : Nat} (u : List Bool) (a b : NumExpr n) (env : Env n) :
    (eq a b).eval u env ↔ a.eval env = b.eval env := by
  simp only [eq, eval_and, eval_le]
  omega

@[simp] theorem eval_ne {n : Nat} (u : List Bool) (a b : NumExpr n) (env : Env n) :
    (ne a b).eval u env ↔ a.eval env ≠ b.eval env := by
  simp only [ne, eval_or, eval_lt]
  omega

@[simp] theorem eval_ofBool {n : Nat} (u : List Bool) (b : Bool) (env : Env n) :
    (ofBool b : Fm n).eval u env ↔ b = true := by
  cases b <;> simp [ofBool]

@[simp] theorem eval_anyOf {n : Nat} (u : List Bool) (fs : List (Fm n)) (env : Env n) :
    (anyOf fs).eval u env ↔ ∃ f ∈ fs, f.eval u env := by
  induction fs with
  | nil => simp [anyOf]
  | cons f fs ih => simp [anyOf, ih]

@[simp] theorem eval_allOf {n : Nat} (u : List Bool) (fs : List (Fm n)) (env : Env n) :
    (allOf fs).eval u env ↔ ∀ f ∈ fs, f.eval u env := by
  induction fs with
  | nil => simp [allOf]
  | cons f fs ih => simp [allOf, ih]

end Fm

end Tiling.Poly
