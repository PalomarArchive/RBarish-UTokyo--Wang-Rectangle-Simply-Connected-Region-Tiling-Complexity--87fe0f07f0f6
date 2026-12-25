module

public import Tiling.Rewriting.SweptTable
public import Complexity.Planar.Reduction
import Lean.Elab.Tactic.Omega

/-!
# Emitting the swept program of an occurrence table

A formula emitter that reads the occurrence table of a formula and writes the swept program of
the table, one clause with three literals for every step: the signs of the literals are the
three bits of the code of the step. The emitter follows the definition of the swept program
literally, with loops over the variables and the clauses.
-/

@[expose] public section

namespace Tiling

open Complexity Complexity.SAT Complexity.StackTableauEmitter Complexity.Planar.Emit

/-- The clause that carries a step: three literals on the variable `0` whose signs are the
bits of the code of the step. -/
def stepClause (σ : Step) : Clause := σ.code.map (fun b => ⟨0, b⟩)

/-- Descending loops enumerate the same indices as ascending ones. -/
theorem flatMap_range_reverse {α : Type} (n : Nat) (g : Nat → List α) :
    (List.range n).reverse.flatMap (fun i => g (n - 1 - i)) = (List.range n).flatMap g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [range_reverse_succ_flatMap, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    have h0 : g (n + 1 - 1 - n) = g 0 := by rw [show n + 1 - 1 - n = 0 by omega]
    rw [h0, ← ih (fun k => g (k + 1))]
    congr 1
    apply flatMap_congr_mem
    intro i hi
    simp only [List.mem_reverse, List.mem_range] at hi
    rw [show n + 1 - 1 - i = n - 1 - i + 1 by omega]

section programs

variable {k : Nat}

/-- Emit one step. -/
def stepP (σ : Step) : ClauseProgram k :=
  .clause (σ.code.map (fun b => ⟨.const 0, b⟩))

theorem stepP_emit (σ : Step) (w : List Bool) (env : Env k) :
    (stepP σ : ClauseProgram k).emit w env = [stepClause σ] := by
  simp [stepP, stepClause, List.map_map, Function.comp_def, LiteralExpr.eval, NumExpr.eval]

/-- Emit a block of rotations. -/
def rotP (count : NumExpr k) : ClauseProgram k := .forDown count (stepP .rotate)

theorem rotP_emit (count : NumExpr k) (w : List Bool) (env : Env k) :
    (rotP count).emit w env =
      (List.replicate (count.eval env) Step.rotate).map stepClause := by
  simp only [rotP, ClauseProgram.emit_forDown, stepP_emit]
  rw [flatMap_const_singleton]
  simp

/-- Emit the sweep of a step with the left-end step `front`, on strings of length `n`, at the
address `i`, needing `need` letters. -/
def sweepP (front : ClauseProgram k) (n i : NumExpr k) (need : Nat) : ClauseProgram k :=
  .seq (rotP (.add n (.const 1))) (.seq (rotP i) (.seq front
    (rotP (.sub (.sub (.add n (.const 1)) i) (.const need)))))

theorem sweepP_emit (front : ClauseProgram k) (σ : AStep) (n i : NumExpr k) (w : List Bool)
    (env : Env k) (hfront : front.emit w env = [stepClause σ.front])
    (hi : i.eval env = σ.addr) :
    (sweepP front n i σ.need).emit w env = (sweep (n.eval env) σ).map stepClause := by
  simp only [sweepP, ClauseProgram.emit_seq, rotP_emit, hfront, sweep, List.map_append,
    List.map_cons, NumExpr.eval, hi]
  simp

/-- The left-end step of a template step; a bit from the occurrence table is read from the
input at the position `pb` (positive occurrence) or `nb` (negative occurrence). -/
def tfrontP (pb nb : NumExpr k) : TStep → ClauseProgram k
  | .ins _ => stepP .append
  | .dup _ => stepP .duplicate
  | .del _ long (.lit b) => stepP (.matchDelete long b)
  | .del _ long .pos =>
    .ifInput pb (stepP (.matchDelete long false)) (stepP (.matchDelete long false))
      (stepP (.matchDelete long true))
  | .del _ long .neg =>
    .ifInput nb (stepP (.matchDelete long false)) (stepP (.matchDelete long false))
      (stepP (.matchDelete long true))

theorem tfrontP_emit (pb nb : NumExpr k) (τ : TStep) (w : List Bool) (env : Env k) :
    (tfrontP pb nb τ).emit w env =
      [stepClause (τ.inst ((w[pb.eval env]?).getD false, (w[nb.eval env]?).getD false)).front] := by
  cases τ with
  | ins i => exact stepP_emit _ _ _
  | dup i => exact stepP_emit _ _ _
  | del i long p =>
    cases p with
    | lit b => exact stepP_emit _ _ _
    | pos =>
      simp only [tfrontP]
      rw [ifInput_bool pb (fun b => stepP (.matchDelete long b)), stepP_emit]
      rfl
    | neg =>
      simp only [tfrontP]
      rw [ifInput_bool nb (fun b => stepP (.matchDelete long b)), stepP_emit]
      rfl

end programs

namespace TStep

/-- The address of a template step. -/
def addr : TStep → Nat
  | ins i => i
  | dup i => i
  | del i _ _ => i

/-- The number of letters that a template step needs. -/
def need : TStep → Nat
  | ins _ => 0
  | dup _ => 1
  | del _ long _ => blockLen long

/-- The length of the string after a template step. -/
def next : TStep → Nat → Nat
  | ins _, n => n + 1
  | dup _, n => n + 1
  | del _ long _, n => n - blockLen long

theorem inst_addr' (bits : Bool × Bool) (τ : TStep) : (τ.inst bits).addr = τ.addr := by
  cases τ <;> rfl

theorem inst_need' (bits : Bool × Bool) (τ : TStep) : (τ.inst bits).need = τ.need := by
  cases τ <;> rfl

theorem inst_next' (bits : Bool × Bool) (τ : TStep) (n : Nat) :
    (τ.inst bits).next n = τ.next n := by
  cases τ <;> rfl

end TStep

/-- Emit the sweeps of a template whose window starts with `ℓ` letters, with `o` letters
outside the window and the window at the address `b`. -/
def tsweepsP {k : Nat} (o b pb nb : NumExpr k) : Nat → List TStep → ClauseProgram k
  | _, [] => .skip
  | ℓ, τ :: T =>
    .seq (sweepP (tfrontP pb nb τ) (.add o (.const ℓ)) (.add b (.const τ.addr)) τ.need)
      (tsweepsP o b pb nb (τ.next ℓ) T)

theorem tsweepsP_emit {k : Nat} (o b pb nb : NumExpr k) (w : List Bool) (env : Env k)
    (bits : Bool × Bool)
    (hbits : bits = ((w[pb.eval env]?).getD false, (w[nb.eval env]?).getD false))
    (T : List TStep) (ℓ : Nat) (hfit : afits (tinst bits T) ℓ = true) :
    (tsweepsP o b pb nb ℓ T).emit w env =
      (sweeps (o.eval env + ℓ) (ashift (b.eval env) (tinst bits T))).map stepClause := by
  induction T generalizing ℓ with
  | nil => rfl
  | cons τ T ih =>
    simp only [tinst, List.map_cons, afits, Bool.and_eq_true] at hfit
    have hf := (AStep.fits_iff _ _).mp hfit.1
    simp only [tsweepsP, ClauseProgram.emit_seq, tinst, ashift, List.map_cons, sweeps,
      List.map_append]
    have hsweep := sweepP_emit (tfrontP pb nb τ) ((τ.inst bits).shift (b.eval env))
      (.add o (.const ℓ)) (.add b (.const τ.addr)) w env
      (by
        rw [tfrontP_emit, ← hbits]
        cases τ <;> rfl)
      (by
        rw [AStep.shift_addr, TStep.inst_addr']
        rfl)
    rw [AStep.shift_need, TStep.inst_need'] at hsweep
    rw [hsweep]
    have hnext : ((τ.inst bits).shift (b.eval env)).next (o.eval env + ℓ) =
        o.eval env + τ.next ℓ := by
      rw [TStep.inst_addr', TStep.inst_need'] at hf
      cases τ <;>
        simp only [TStep.inst, AStep.shift, AStep.next, TStep.next, TStep.addr, TStep.need]
          at hf ⊢ <;> omega
    rw [hnext]
    have hih := ih (τ.next ℓ) (by rw [← TStep.inst_next' bits]; exact hfit.2)
    simp only [tinst, ashift] at hih
    rw [hih]
    rfl

/-! ## The emitter -/

section emitter

variable (P : ClauseProgram 1)

/-- The number of variables, at depth three. -/
def weE : NumExpr 3 := at1 (Wx P)

/-- Emit the assignment: for `v = 0, …, W - 1`, the sweep of an insertion at the left end on
strings of length `v`. -/
def assignP : ClauseProgram 3 :=
  .forDown (weE P) (sweepP (stepP .append) (revE (weE P).lift (.var 0)) (.const 0) 0)

/-- Emit the block of one variable of one clause. The variables `0` and `1` count the
variables and the clauses from the last one. -/
def blockP : ClauseProgram 5 :=
  tsweepsP (.sub (weE P).lift.lift (.const 1)) (revE (weE P).lift.lift (.var 0))
    (posE (at1 (Ax P)).lift.lift (.var 2) (at1 (Rx P)).lift.lift (weE P).lift.lift
      (revE (.var 2) (.var 1)) (revE (weE P).lift.lift (.var 0)) 1)
    (posE (at1 (Ax P)).lift.lift (.var 2) (at1 (Rx P)).lift.lift (weE P).lift.lift
      (revE (.var 2) (.var 1)) (revE (weE P).lift.lift (.var 0)) 0)
    2 blockT

/-- Emit the program of one clause. -/
def clauseP : ClauseProgram 4 :=
  .seq (tsweepsP (weE P).lift (.const 0) (.const 0) (.const 0) 0 (tofA headQ))
    (.seq (.forDown (weE P).lift (blockP P))
      (tsweepsP (weE P).lift (weE P).lift (.const 0) (.const 0) 1 (tofA tailQ)))

/-- Emit the release of the variables. -/
def releaseP : ClauseProgram 3 :=
  .forDown (weE P) (tsweepsP (.var 0) (.const 0) (.const 0) (.const 0) 1 (tofA releaseQ))

/-- **The emitter of the swept program.** It runs at depth three, where the variable `0` is the
number of clauses and the variable `1` the length of the original input. -/
def rewriteG : ClauseProgram 3 :=
  .seq (stepP .append) (.seq (assignP P) (.seq (.forDown (.var 0) (clauseP P)) (releaseP P)))

theorem weE_eval (m n L : Nat) :
    (weE P).eval (extend m (extend n (fun _ => L))) = vW P n := at1_eval _ _ _ _

theorem rewriteG_emit (w : List Bool) (M n : Nat) :
    (rewriteG P).emit w (extend M (extend n (fun _ => w.length))) =
      (sweptTable M (vW P n) (bitsW w (vA P n) M (vR P n) (vW P n))).map stepClause := by
  have hW := vW_pos P n
  simp only [rewriteG, sweptTable, ClauseProgram.emit_seq, stepP_emit, List.map_cons,
    List.map_append, List.singleton_append, List.cons.injEq, true_and]
  congr 1
  · -- the assignment
    simp only [assignP, ClauseProgram.emit_forDown, weE_eval]
    rw [List.map_flatMap, ← flatMap_range_reverse]
    apply flatMap_congr_mem
    intro i _
    have := sweepP_emit (k := 4) (stepP .append) (.ins 0) (revE (weE P).lift (.var 0)) (.const 0) w
      (extend i (extend M (extend n (fun _ => w.length)))) (stepP_emit _ _ _) rfl
    simp only [AStep.need, revE_eval, NumExpr.eval_lift, weE_eval] at this
    exact this
  congr 1
  · -- the clauses
    simp only [ClauseProgram.emit_forDown]
    rw [List.map_flatMap]
    have hM : (NumExpr.var 0 : NumExpr 3).eval (extend M (extend n (fun _ => w.length))) = M := rfl
    rw [hM, ← flatMap_range_reverse]
    apply flatMap_congr_mem
    intro i hi
    simp only [List.mem_reverse, List.mem_range] at hi
    simp only [clauseP, ClauseProgram.emit_seq, List.map_append]
    congr 1
    · -- the head
      have := tsweepsP_emit (k := 4) (weE P).lift (.const 0) (.const 0) (.const 0) w
        (extend i (extend M (extend n (fun _ => w.length)))) _ rfl (tofA headQ) 0
        (by rw [tinst_tofA]; exact headQ_fits)
      rw [tinst_tofA] at this
      simp only [NumExpr.eval_lift, weE_eval, NumExpr.eval, Nat.add_zero, ashift_zero] at this
      exact this
    congr 1
    · -- the blocks
      simp only [ClauseProgram.emit_forDown, NumExpr.eval_lift, weE_eval]
      rw [List.map_flatMap, ← flatMap_range_reverse]
      apply flatMap_congr_mem
      intro i' hi'
      simp only [List.mem_reverse, List.mem_range] at hi'
      have := tsweepsP_emit (k := 5) (.sub (weE P).lift.lift (.const 1))
        (revE (weE P).lift.lift (.var 0))
        (posE (at1 (Ax P)).lift.lift (.var 2) (at1 (Rx P)).lift.lift (weE P).lift.lift
          (revE (.var 2) (.var 1)) (revE (weE P).lift.lift (.var 0)) 1)
        (posE (at1 (Ax P)).lift.lift (.var 2) (at1 (Rx P)).lift.lift (weE P).lift.lift
          (revE (.var 2) (.var 1)) (revE (weE P).lift.lift (.var 0)) 0)
        w (extend i' (extend i (extend M (extend n (fun _ => w.length))))) _ rfl blockT 2
        (blockT_fits _)
      have e2 : (NumExpr.var 2 : NumExpr 5).eval
          (extend i' (extend i (extend M (extend n (fun _ => w.length))))) = M := rfl
      have e1 : (NumExpr.var 1 : NumExpr 5).eval
          (extend i' (extend i (extend M (extend n (fun _ => w.length))))) = i := rfl
      have e0 : (NumExpr.var 0 : NumExpr 5).eval
          (extend i' (extend i (extend M (extend n (fun _ => w.length))))) = i' := rfl
      have eA : (at1 (Ax P)).eval (extend M (extend n (fun _ => w.length))) = vA P n :=
        at1_eval _ _ _ _
      have eR : (at1 (Rx P)).eval (extend M (extend n (fun _ => w.length))) = vR P n :=
        at1_eval _ _ _ _
      simp only [posE_eval, revE_eval, NumExpr.eval_lift, weE_eval, e0, e1, e2, eA, eR] at this
      have e3 : (NumExpr.sub (weE P).lift.lift (.const 1) : NumExpr 5).eval
          (extend i' (extend i (extend M (extend n (fun _ => w.length))))) = vW P n - 1 := by
        show (weE P).lift.lift.eval _ - 1 = _
        rw [NumExpr.eval_lift, NumExpr.eval_lift, weE_eval]
      rw [e3, show vW P n - 1 + 2 = vW P n + 1 by omega] at this
      exact this
    · -- the tail
      have := tsweepsP_emit (k := 4) (weE P).lift (weE P).lift (.const 0) (.const 0) w
        (extend i (extend M (extend n (fun _ => w.length)))) _ rfl (tofA tailQ) 1
        (by rw [tinst_tofA]; exact tailQ_fits)
      rw [tinst_tofA] at this
      simp only [NumExpr.eval_lift, weE_eval] at this
      exact this
  · -- the release
    simp only [releaseP, ClauseProgram.emit_forDown, weE_eval]
    rw [List.map_flatMap, ← flatMap_range_reverse]
    apply flatMap_congr_mem
    intro i hi
    simp only [List.mem_reverse, List.mem_range] at hi
    have := tsweepsP_emit (k := 4) (.var 0) (.const 0) (.const 0) (.const 0) w
      (extend i (extend M (extend n (fun _ => w.length)))) _ rfl (tofA releaseQ) 1
      (by rw [tinst_tofA]; exact releaseQ_fits)
    rw [tinst_tofA] at this
    have e0 : (NumExpr.var 0 : NumExpr 4).eval
        (extend i (extend M (extend n (fun _ => w.length)))) = i := rfl
    have ec : (NumExpr.const 0 : NumExpr 4).eval
        (extend i (extend M (extend n (fun _ => w.length)))) = 0 := rfl
    rw [e0, ec, ashift_zero] at this
    rw [this, show vW P n - (vW P n - 1 - i) = i + 1 by omega]

end emitter

end Tiling
