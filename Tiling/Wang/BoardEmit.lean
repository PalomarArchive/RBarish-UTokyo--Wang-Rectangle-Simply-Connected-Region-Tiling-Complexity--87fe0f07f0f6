module

public import Tiling.Wang.TableSeg
public import Tiling.Machines.Transducer
import Lean.Elab.Tactic.Omega

/-!
# Emitting the word of the board of an occurrence table

A formula emitter reads the occurrence table of a formula and goes through all codes below a
bound. For every code it scans the board of the swept program of the table twice, once for
the cell and once for the mark with this code, and writes a clause for every hit and a clause
at the end of each of the two groups. A finite-state transducer turns every group into one
bit: whether the group contains a hit. The result is the word of the board, which describes
the board because the bound exceeds the codes of all cells and marks.
-/

@[expose] public section

namespace Tiling

open Complexity Complexity.SAT Complexity.StackTableauEmitter Complexity.Planar.Emit

/-! ## The board of an occurrence table -/

/-- The operations of the board of the swept program of the occurrence table that the word `w`
contains. -/
def tableOps (w : List Bool) (A M R W : Nat) : List GOp :=
  plainOps (progOps (macroProg 1 (tableP M W (bitsW w A M R W))))

/-- The number of hits of the board of a complete list of operations that starts at the time
`1` with the single wire `1`, for the cell or the mark with the code `q`. -/
def boardHits (m : Mode) (q : Nat) (ops : List GOp) : Nat :=
  gHitsAt (m.ph q) (m.ch q) (closeOps ops) ⟨1, 1, 2⟩ + m.ch q 1 1 false

theorem capsHits_cch (q : Nat) : ∀ caps : List (Nat × Nat × Bool), capsHits (cch q) caps = 0 := by
  intro caps
  induction caps with
  | nil => rfl
  | cons x xs ih => simp only [capsHits, ih]; rfl

/-- The word of the board consists of the bits that say whether a code has hits. -/
theorem boardWord_eq (ops : List GOp) (Q : Nat) :
    boardWord (boardOf ops 1 1) Q = (List.range Q).flatMap (fun q =>
      [decide (0 < boardHits .cell q ops), decide (0 < boardHits .mark q ops)]) := by
  unfold boardWord
  congr 1
  funext q
  have h1 : colsHits (cph q) (boardOf ops 1 1).X₀ (boardOf ops 1 1).cols =
      boardHits .cell q ops := by
    show colsHits (cph q) 1 (gcols (closeOps ops) 1 2) =
      colsHits (cph q) 1 (gcols (closeOps ops) 1 2) +
        capsHits (cch q) (gcaps (closeOps ops) 1 1 2) + 0
    rw [capsHits_cch]
    rfl
  have h2 : colsHits (mph q) (boardOf ops 1 1).X₀ (boardOf ops 1 1).cols +
      capsHits (mch q) (boardOf ops 1 1).caps = boardHits .mark q ops := by
    show colsHits (mph q) 1 (gcols (closeOps ops) 1 2) +
        (mch q 1 1 false + capsHits (mch q) (gcaps (closeOps ops) 1 1 2)) =
      colsHits (mph q) 1 (gcols (closeOps ops) 1 2) +
        capsHits (mch q) (gcaps (closeOps ops) 1 1 2) + mch q 1 1 false
    omega
  rw [h1, h2]

/-! ## The wires of the board of a program -/

theorem mstep_grow (σ : MStep) : ggrow (plainOps σ.ops) ≤ gwidth (plainOps σ.ops) := by
  cases σ with
  | app => decide +kernel
  | rot => decide +kernel
  | rot2 => decide +kernel
  | dup => decide +kernel
  | mat long b => revert long b; decide +kernel

theorem mops_grow : ∀ M : List MStep, ggrow (mops M) ≤ gwidth (mops M) := by
  intro M
  induction M with
  | nil => exact Nat.le_refl _
  | cons σ M ih =>
    rw [mops_cons, ggrow_append, gwidth_append]
    have := mstep_grow σ
    omega

theorem start_grow : ggrow (plainOps startOps) ≤ gwidth (plainOps startOps) := by decide +kernel

theorem end_grow : ggrow (closeOps (plainOps endOps)) ≤ gwidth (closeOps (plainOps endOps)) := by
  decide +kernel

/-- The operations of the board of a program start at most as many wires to the south as they
have columns. -/
theorem prog_grow (M : List MStep) :
    ggrow (closeOps (plainOps (progOps M))) ≤ gwidth (closeOps (plainOps (progOps M))) := by
  rw [closeOps_progOps, ggrow_append, ggrow_append, gwidth_append, gwidth_append]
  have h1 := start_grow
  have h2 := mops_grow M
  have h3 := end_grow
  omega

/-! ## The emitter -/

section emitter

variable {k : Nat}

/-- Write the hits of the board for the cell or the mark with the code `q`, and the clause
that ends the group. -/
def groupP (m : Mode) (q A Mx R W : NumExpr k) : ClauseProgram k :=
  .seq ((tableS m q A Mx R W).prog (Anc.const ⟨1, 1, 2⟩))
    (.seq (capP m q (.const 1) (.const 1) false) endP)

theorem groupP_emit (m : Mode) (q A Mx R W : NumExpr k) (w : List Bool) (env : Env k)
    (hW : 1 ≤ W.eval env) :
    (groupP m q A Mx R W).emit w env =
      List.replicate (boardHits m (q.eval env)
        (tableOps w (A.eval env) (Mx.eval env) (R.eval env) (W.eval env))) hitC ++ [endC] := by
  rw [groupP, ClauseProgram.emit_seq, ClauseProgram.emit_seq,
    (tableS_ok m q A Mx R W w env hW).emit (Anc.const ⟨1, 1, 2⟩) ⟨Nat.le_refl 1, rfl⟩,
    capP_emit, endP_emit, ← List.append_assoc, rep_add]
  rfl

/-- The number of columns of the board, as an expression. -/
def widthE (A Mx R W : NumExpr k) : NumExpr k := (tableS .cell (.const 0) A Mx R W).fp.X

theorem widthE_eval (A Mx R W : NumExpr k) (w : List Bool) (env : Env k) (hW : 1 ≤ W.eval env) :
    (widthE A Mx R W).eval env =
      gwidth (closeOps (tableOps w (A.eval env) (Mx.eval env) (R.eval env) (W.eval env))) := by
  have h := (tableS_ok .cell (.const 0) A Mx R W w env hW).next ⟨0, 1, 2⟩ ⟨Nat.le_refl 1, rfl⟩
  have := congrArg Fp.X h
  simp only [gnext, Fp.add_X, Nat.zero_add] at this
  exact this.symm

/-- A bound for the times and wires of the board, as an expression. -/
def zE (A Mx R W : NumExpr k) : NumExpr k := .add (.const 4) (.mul (.const 2) (widthE A Mx R W))

/-- The bound for the codes, as an expression. -/
def boundE (A Mx R W : NumExpr k) : NumExpr k :=
  .add (pairX (pairX (zE A Mx R W) (zE A Mx R W)) (.const 19)) (.const 1)

/-- **The emitter of the word of the board.** For every code below the bound, it writes the
group of the cell and the group of the mark. -/
def boardG (A Mx R W : NumExpr k) : ClauseProgram k :=
  .forDown (boundE A Mx R W)
    (.seq (groupP .cell (revE (boundE A Mx R W).lift (.var 0)) A.lift Mx.lift R.lift W.lift)
      (groupP .mark (revE (boundE A Mx R W).lift (.var 0)) A.lift Mx.lift R.lift W.lift))

/-- The clauses of the two groups of a code. -/
def groupsOf (ops : List GOp) (q : Nat) : CNF :=
  (List.replicate (boardHits .cell q ops) hitC ++ [endC]) ++
    (List.replicate (boardHits .mark q ops) hitC ++ [endC])

theorem boardG_emit (A Mx R W : NumExpr k) (w : List Bool) (env : Env k) (hW : 1 ≤ W.eval env) :
    (boardG A Mx R W).emit w env =
      (List.range ((boundE A Mx R W).eval env)).flatMap
        (groupsOf (tableOps w (A.eval env) (Mx.eval env) (R.eval env) (W.eval env))) := by
  have hq : ∀ i : Nat, (revE (boundE A Mx R W).lift (.var 0) : NumExpr (k + 1)).eval
      (extend i env) = (boundE A Mx R W).eval env - 1 - i := by
    intro i
    rw [revE_eval, NumExpr.eval_lift]
    rfl
  have hbody : ∀ i : Nat,
      (groupP .cell (revE (boundE A Mx R W).lift (.var 0)) A.lift Mx.lift R.lift W.lift).emit w
          (extend i env) ++
        (groupP .mark (revE (boundE A Mx R W).lift (.var 0)) A.lift Mx.lift R.lift W.lift).emit w
          (extend i env) =
      groupsOf (tableOps w (A.eval env) (Mx.eval env) (R.eval env) (W.eval env))
        ((boundE A Mx R W).eval env - 1 - i) := by
    intro i
    rw [groupP_emit .cell _ _ _ _ _ w (extend i env) (by rw [NumExpr.eval_lift]; exact hW),
      groupP_emit .mark _ _ _ _ _ w (extend i env) (by rw [NumExpr.eval_lift]; exact hW)]
    simp only [NumExpr.eval_lift, hq]
    rfl
  have hfun : (fun i =>
      (ClauseProgram.seq
        (groupP .cell (revE (boundE A Mx R W).lift (.var 0)) A.lift Mx.lift R.lift W.lift)
        (groupP .mark (revE (boundE A Mx R W).lift (.var 0)) A.lift Mx.lift R.lift W.lift)).emit w
          (extend i env)) =
      (fun i => groupsOf (tableOps w (A.eval env) (Mx.eval env) (R.eval env) (W.eval env))
        ((boundE A Mx R W).eval env - 1 - i)) := by
    funext i
    rw [ClauseProgram.emit_seq]
    exact hbody i
  rw [boardG, ClauseProgram.emit_forDown, hfun]
  exact flatMap_range_reverse _ _

end emitter

/-! ## From groups of clauses to bits -/

/-- The transducer that turns the code of a formula that consists of groups of hits into the
word with one bit for every group: whether the group contains a hit. It skips the number of
clauses; the code of a clause is `1 0 c 0`, where `c` is `1` for a hit and `0` for the end of
a group. -/
def orT : Transducer where
  states := 8
  start := 0
  next := fun q b =>
    match q with
    | ⟨0, _⟩ => (if b then 0 else 1, none)
    | ⟨1, _⟩ => (2, none)
    | ⟨2, _⟩ => (3, none)
    | ⟨3, _⟩ => if b then (8, none) else (4, some false)
    | ⟨4, _⟩ => (1, none)
    | ⟨5, _⟩ => (6, none)
    | ⟨6, _⟩ => (7, none)
    | ⟨7, _⟩ => if b then (8, none) else (4, some true)
    | _ => (5, none)
  flush := fun _ => none

theorem orT_hit (rest : List Bool) :
    orT.runFrom 1 (encodeClause hitC ++ rest) = orT.runFrom 5 rest := rfl

theorem orT_hit' (rest : List Bool) :
    orT.runFrom 5 (encodeClause hitC ++ rest) = orT.runFrom 5 rest := rfl

theorem orT_end (rest : List Bool) :
    orT.runFrom 1 (encodeClause endC ++ rest) = false :: orT.runFrom 1 rest := rfl

theorem orT_end' (rest : List Bool) :
    orT.runFrom 5 (encodeClause endC ++ rest) = true :: orT.runFrom 1 rest := rfl

theorem writeValues_append {α : Type} (enc : α → List Bool) (A B : List α) :
    writeValues enc (A ++ B) = writeValues enc A ++ writeValues enc B := by
  induction A with
  | nil => rfl
  | cons a A ih => simp only [List.cons_append, writeValues, ih, List.append_assoc]

theorem orT_group' (n : Nat) (rest : List Bool) :
    orT.runFrom 5 (writeValues encodeClause (List.replicate n hitC ++ [endC]) ++ rest) =
      true :: orT.runFrom 1 rest := by
  induction n with
  | zero =>
    show orT.runFrom 5 ((encodeClause endC ++ []) ++ rest) = _
    rw [List.append_nil]
    exact orT_end' rest
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    show orT.runFrom 5 ((encodeClause hitC ++ writeValues encodeClause _) ++ rest) = _
    rw [List.append_assoc, orT_hit']
    exact ih

theorem orT_group (n : Nat) (rest : List Bool) :
    orT.runFrom 1 (writeValues encodeClause (List.replicate n hitC ++ [endC]) ++ rest) =
      decide (0 < n) :: orT.runFrom 1 rest := by
  cases n with
  | zero =>
    show orT.runFrom 1 ((encodeClause endC ++ []) ++ rest) = _
    rw [List.append_nil]
    exact orT_end rest
  | succ n =>
    rw [List.replicate_succ, List.cons_append]
    show orT.runFrom 1 ((encodeClause hitC ++ writeValues encodeClause _) ++ rest) = _
    rw [List.append_assoc, orT_hit, orT_group']
    simp

/-- The formula that consists of groups with the given numbers of hits. -/
def groupsCNF (gs : List Nat) : CNF := gs.flatMap (fun n => List.replicate n hitC ++ [endC])

theorem orT_body (gs : List Nat) :
    orT.runFrom 1 (writeValues encodeClause (groupsCNF gs)) = gs.map (fun n => decide (0 < n)) := by
  induction gs with
  | nil => rfl
  | cons n gs ih =>
    show orT.runFrom 1 (writeValues encodeClause
      ((List.replicate n hitC ++ [endC]) ++ groupsCNF gs)) = _
    rw [writeValues_append, orT_group, ih]
    rfl

theorem orT_header (m : Nat) (rest : List Bool) :
    orT.runFrom 0 (List.replicate m true ++ false :: rest) = orT.runFrom 1 rest := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ih

/-- The transducer maps the code of a formula of groups to the bits of the groups. -/
theorem orT_run (gs : List Nat) :
    orT.run (encode (groupsCNF gs)) = gs.map (fun n => decide (0 < n)) := by
  have h : encode (groupsCNF gs) = List.replicate (groupsCNF gs).length true ++
      false :: writeValues encodeClause (groupsCNF gs) := by
    unfold encode writeList
    rw [writeNat_eq]
    simp
  unfold Transducer.run
  rw [h]
  exact (orT_header _ _).trans (orT_body gs)

/-! ## The word of the board of the table -/

section word

variable {k : Nat}

/-- **The emitted word is the word of the board.** -/
theorem orT_boardG (A Mx R W : NumExpr k) (w : List Bool) (env : Env k) (hW : 1 ≤ W.eval env) :
    orT.run (encode ((boardG A Mx R W).emit w env)) =
      boardWord (boardOf (tableOps w (A.eval env) (Mx.eval env) (R.eval env) (W.eval env)) 1 1)
        ((boundE A Mx R W).eval env) := by
  rw [boardG_emit A Mx R W w env hW, boardWord_eq]
  have h : ∀ (Q : Nat) (ops : List GOp),
      (List.range Q).flatMap (groupsOf ops) =
      groupsCNF ((List.range Q).flatMap
        (fun q => [boardHits .cell q ops, boardHits .mark q ops])) := by
    intro Q ops
    unfold groupsCNF
    rw [List.flatMap_assoc]
    congr 1
    funext q
    simp [groupsOf]
  rw [h, orT_run, List.map_flatMap]
  rfl

/-- **The emitted word describes the board of the swept program of the table.** -/
theorem encodes_boardG (A Mx R W : NumExpr k) (w : List Bool) (env : Env k)
    (hW : 1 ≤ W.eval env) :
    Encodes (orT.run (encode ((boardG A Mx R W).emit w env)))
      (boardOf (tableOps w (A.eval env) (Mx.eval env) (R.eval env) (W.eval env)) 1 1) := by
  rw [orT_boardG A Mx R W w env hW]
  obtain ⟨hfit, hpos, hlen⟩ := tableP_facts (Mx.eval env) (W.eval env)
    (bitsW w (A.eval env) (Mx.eval env) (R.eval env) (W.eval env))
  have hbf := boardFit_prog _ hfit hpos hlen 1 (Nat.le_refl 1)
  have hgrow := prog_grow (macroProg 1 (tableP (Mx.eval env) (W.eval env)
    (bitsW w (A.eval env) (Mx.eval env) (R.eval env) (W.eval env))))
  have hwidth := widthE_eval A Mx R W w env hW
  have hb := boardOf_bound (tableOps w (A.eval env) (Mx.eval env) (R.eval env) (W.eval env)) 1 1
    hbf.ok ((zE A Mx R W).eval env) (by
      show 1 + gwidth (closeOps (tableOps w (A.eval env) (Mx.eval env) (R.eval env)
          (W.eval env))) + 1 + 2 + ggrow (closeOps (tableOps w (A.eval env) (Mx.eval env)
          (R.eval env) (W.eval env))) ≤ 4 + 2 * (widthE A Mx R W).eval env
      rw [hwidth]
      have : ggrow (closeOps (tableOps w (A.eval env) (Mx.eval env) (R.eval env) (W.eval env))) ≤
          gwidth (closeOps (tableOps w (A.eval env) (Mx.eval env) (R.eval env) (W.eval env))) :=
        hgrow
      omega)
  exact encodes_boardWord _ _ hb.1 hb.2

end word

end Tiling
