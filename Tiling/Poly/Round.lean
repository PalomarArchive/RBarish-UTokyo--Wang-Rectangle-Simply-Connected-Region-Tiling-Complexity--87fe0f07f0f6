module

public import Tiling.Poly.Formula
public import Tiling.Poly.Closure
public import Complexity.StackTableauMachineBounds
import Lean.Elab.Tactic.Omega

/-!
# One parallel round

`parStep N φ u` is the word of length `N |u|` whose bit `j` is the truth value of the formula
`φ` with the variable `0` set to `j` and the variable `1` set to `|u|`. It is computed in
polynomial time (`polyTime_parStep`): a formula emitter goes through the positions `j` and
writes, for each of them, one clause for every witness of `φ` and one clause that ends the
group; a finite-state transducer turns every group into one bit, whether the group contains a
witness.

Every bit of a round is thus an existential formula over the input word. A negation costs one
more round, in which the computed bit is tested for `0`.
-/

@[expose] public section

namespace Tiling.Poly

open Complexity Complexity.SAT Complexity.StackTableauEmitter

/-! ## Groups of clauses -/

/-- The clause that stands for a witness. -/
def hitCl : Clause := [⟨0, true⟩]

/-- The clause that ends a group. -/
def endCl : Clause := [⟨0, false⟩]

/-- The emitter of the clause of a witness. -/
def hitCP {n : Nat} : ClauseProgram n := .clause [⟨.const 0, true⟩]

/-- The emitter of the clause that ends a group. -/
def endCP {n : Nat} : ClauseProgram n := .clause [⟨.const 0, false⟩]

@[simp] theorem emit_hitCP {n : Nat} (u : List Bool) (env : Env n) :
    (hitCP : ClauseProgram n).emit u env = [hitCl] := rfl

@[simp] theorem emit_endCP {n : Nat} (u : List Bool) (env : Env n) :
    (endCP : ClauseProgram n).emit u env = [endCl] := rfl

/-- The formula that consists of groups with the given numbers of witnesses, each followed by
the clause that ends it. -/
def groupCNF (gs : List Nat) : CNF := gs.flatMap (fun c => List.replicate c hitCl ++ [endCl])

/-- The transducer that turns the code of a formula of groups into the word with one bit for
every group, whether the group contains a witness. It skips the number of clauses; the code of
a clause is `1 0 c 0`, where `c` is `1` for a witness and `0` for the end of a group. -/
def groupT : Transducer where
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

theorem groupT_hit (rest : List Bool) :
    groupT.runFrom 1 (encodeClause hitCl ++ rest) = groupT.runFrom 5 rest := rfl

theorem groupT_hit' (rest : List Bool) :
    groupT.runFrom 5 (encodeClause hitCl ++ rest) = groupT.runFrom 5 rest := rfl

theorem groupT_end (rest : List Bool) :
    groupT.runFrom 1 (encodeClause endCl ++ rest) = false :: groupT.runFrom 1 rest := rfl

theorem groupT_end' (rest : List Bool) :
    groupT.runFrom 5 (encodeClause endCl ++ rest) = true :: groupT.runFrom 1 rest := rfl

theorem writeValues_append' {α : Type} (enc : α → List Bool) (A B : List α) :
    writeValues enc (A ++ B) = writeValues enc A ++ writeValues enc B := by
  induction A with
  | nil => rfl
  | cons a A ih => simp only [List.cons_append, writeValues, ih, List.append_assoc]

theorem groupT_group' (n : Nat) (rest : List Bool) :
    groupT.runFrom 5 (writeValues encodeClause (List.replicate n hitCl ++ [endCl]) ++ rest) =
      true :: groupT.runFrom 1 rest := by
  induction n with
  | zero =>
    show groupT.runFrom 5 ((encodeClause endCl ++ []) ++ rest) = _
    rw [List.append_nil]
    exact groupT_end' rest
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    show groupT.runFrom 5 ((encodeClause hitCl ++ writeValues encodeClause _) ++ rest) = _
    rw [List.append_assoc, groupT_hit']
    exact ih

theorem groupT_group (n : Nat) (rest : List Bool) :
    groupT.runFrom 1 (writeValues encodeClause (List.replicate n hitCl ++ [endCl]) ++ rest) =
      decide (0 < n) :: groupT.runFrom 1 rest := by
  cases n with
  | zero =>
    show groupT.runFrom 1 ((encodeClause endCl ++ []) ++ rest) = _
    rw [List.append_nil]
    exact groupT_end rest
  | succ n =>
    rw [List.replicate_succ, List.cons_append]
    show groupT.runFrom 1 ((encodeClause hitCl ++ writeValues encodeClause _) ++ rest) = _
    rw [List.append_assoc, groupT_hit, groupT_group']
    simp

theorem groupT_body (gs : List Nat) :
    groupT.runFrom 1 (writeValues encodeClause (groupCNF gs)) =
      gs.map (fun n => decide (0 < n)) := by
  induction gs with
  | nil => rfl
  | cons n gs ih =>
    show groupT.runFrom 1 (writeValues encodeClause
      ((List.replicate n hitCl ++ [endCl]) ++ groupCNF gs)) = _
    rw [writeValues_append', groupT_group, ih]
    rfl

theorem groupT_header (m : Nat) (rest : List Bool) :
    groupT.runFrom 0 (List.replicate m true ++ false :: rest) = groupT.runFrom 1 rest := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ih

theorem writeNat_eq' (N : Nat) : writeNat N = List.replicate N true ++ [false] := by
  induction N with
  | zero => rfl
  | succ N ih => rw [writeNat, ih, List.replicate_succ, List.cons_append]

/-- The transducer maps the code of a formula of groups to the bits of the groups. -/
theorem groupT_run (gs : List Nat) :
    groupT.run (encode (groupCNF gs)) = gs.map (fun n => decide (0 < n)) := by
  have h : encode (groupCNF gs) = List.replicate (groupCNF gs).length true ++
      false :: writeValues encodeClause (groupCNF gs) := by
    unfold encode writeList
    rw [writeNat_eq']
    simp
  unfold Transducer.run
  rw [h]
  exact (groupT_header _ _).trans (groupT_body gs)

/-! ## The round -/

/-- **One parallel round.** The word of length `N |u|` whose bit `j` is the truth value of `φ`
with the variable `0` set to `j` and the variable `1` set to `|u|`. -/
def parStep (N : NumExpr 1) (φ : Fm 2) (u : List Bool) : List Bool :=
  (List.range (N.eval (fun _ => u.length))).map (fun j => φ.evalB u (extend j (fun _ => u.length)))

/-- The substitution that turns the descending loop index `i` into the position
`N - 1 - i`. -/
def revSubst (N : NumExpr 1) : Fin 2 → NumExpr 2 :=
  Fin.cases (.sub (.sub N.lift (.const 1)) (.var 0)) (fun _ => .var 1)

/-- The emitter of the round: for every position, the clauses of the witnesses and the clause
that ends the group. -/
def parProg (N : NumExpr 1) (φ : Fm 2) : ClauseProgram 1 :=
  .forDown N (.seq ((Fm.substF (revSubst N) φ).prog hitCP) endCP)

theorem flatMap_congr_mem {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a (List.mem_cons_self ..),
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- A descending loop over `N - 1 - i` is an ascending loop. -/
theorem flatMap_range_reverse_sub {α : Type} (N : Nat) (G : Nat → List α) :
    (List.range N).reverse.flatMap (fun i => G (N - 1 - i)) = (List.range N).flatMap G := by
  induction N generalizing G with
  | zero => rfl
  | succ N ih =>
    rw [range_reverse_succ_flatMap]
    have h1 : (List.range N).reverse.flatMap (fun i => G (N + 1 - 1 - i)) =
        (List.range N).flatMap (fun k => G (k + 1)) := by
      rw [← ih (fun k => G (k + 1))]
      apply flatMap_congr_mem
      intro i hi
      simp only [List.mem_reverse, List.mem_range] at hi
      show G (N + 1 - 1 - i) = G (N - 1 - i + 1)
      congr 1
      omega
    rw [h1, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp

theorem emit_parProg (N : NumExpr 1) (φ : Fm 2) (u : List Bool) :
    (parProg N φ).emit u (fun _ => u.length) =
      groupCNF ((List.range (N.eval (fun _ => u.length))).map
        (fun j => φ.count u (extend j (fun _ => u.length)))) := by
  have henv : ∀ i, (fun k => (revSubst N k).eval (extend i (fun _ => u.length))) =
      extend (N.eval (fun _ => u.length) - 1 - i) (fun _ => u.length) := by
    intro i
    funext k
    cases k using Fin.cases with
    | zero => simp [revSubst, NumExpr.eval]
    | succ k => rfl
  simp only [parProg, ClauseProgram.emit_forDown, ClauseProgram.emit_seq, Fm.emit_prog,
    emit_hitCP, emit_endCP, repL_singleton, Fm.count_substF, henv]
  rw [flatMap_range_reverse_sub (N.eval (fun _ => u.length))
    (fun j => List.replicate (φ.count u (extend j (fun _ => u.length))) hitCl ++ [endCl])]
  simp [groupCNF, List.flatMap_map]

/-- The round is the transducer applied to the code of the emitted formula. -/
theorem parStep_eq (N : NumExpr 1) (φ : Fm 2) (u : List Bool) :
    parStep N φ u = groupT.run (encode ((parProg N φ).emit u (fun _ => u.length))) := by
  rw [emit_parProg, groupT_run, List.map_map, parStep]
  congr 1
  funext j
  simp [Fm.evalB_eq_decide_count]

/-- **A round is computed in polynomial time.** -/
theorem polyTime_parStep (N : NumExpr 1) (φ : Fm 2) : PolyTime (parStep N φ) :=
  polyTime_congr (fun u => (parStep_eq N φ u).symm)
    (polyTime_transducer groupT (polyTime_emitter (parProg N φ)))

/-! ## The bits of a round -/

@[simp] theorem length_parStep (N : NumExpr 1) (φ : Fm 2) (u : List Bool) :
    (parStep N φ u).length = N.eval (fun _ => u.length) := by
  simp [parStep]

theorem getElem?_parStep (N : NumExpr 1) (φ : Fm 2) (u : List Bool) (j : Nat) :
    (parStep N φ u)[j]? = if j < N.eval (fun _ => u.length) then
      some (φ.evalB u (extend j (fun _ => u.length))) else none := by
  unfold parStep
  rw [List.getElem?_map]
  split
  · rename_i h; rw [List.getElem?_range h]; rfl
  · rename_i h
    rw [List.getElem?_eq_none_iff.mpr (by simp; omega)]
    rfl

/-- The bit `j` of a round is `1` exactly if `j` is a position of the round and the formula
holds at `j`. -/
theorem parStep_eq_true (N : NumExpr 1) (φ : Fm 2) (u : List Bool) (j : Nat) :
    (parStep N φ u)[j]? = some true ↔
      j < N.eval (fun _ => u.length) ∧ φ.eval u (extend j (fun _ => u.length)) := by
  rw [getElem?_parStep]
  split
  · rename_i h
    simp [h, Fm.evalB_eq_true]
  · rename_i h
    simp [h]

/-- The bit `j` of a round is `0` exactly if `j` is a position of the round and the formula does
not hold at `j`. -/
theorem parStep_eq_false (N : NumExpr 1) (φ : Fm 2) (u : List Bool) (j : Nat) :
    (parStep N φ u)[j]? = some false ↔
      j < N.eval (fun _ => u.length) ∧ ¬ φ.eval u (extend j (fun _ => u.length)) := by
  rw [getElem?_parStep]
  split
  · rename_i h
    simp only [Option.some.injEq, h, true_and]
    rw [← Fm.evalB_eq_true]
    cases φ.evalB u (extend j (fun _ => u.length)) <;> simp
  · rename_i h
    simp [h]

/-- A bit inside a round: its value is the truth value of the formula. -/
theorem parStep_getElem? (N : NumExpr 1) (φ : Fm 2) (u : List Bool) {j : Nat}
    (hj : j < N.eval (fun _ => u.length)) :
    (parStep N φ u)[j]? = some (φ.evalB u (extend j (fun _ => u.length))) := by
  rw [getElem?_parStep]
  simp [hj]

/-- **A language defined by one formula is in P.** If the members of `L` are the words `u` on
which `φ` holds with the variable `0` set to `0` and the variable `1` set to `|u|`, then `L` is
in P. -/
theorem inP_of_formula {L : Language} (φ : Fm 2)
    (hL : ∀ u, L u ↔ φ.eval u (extend 0 (fun _ => u.length))) : InP L := by
  apply inP_of_polyTime (parStep (.const 1) φ) (polyTime_parStep _ φ)
  intro u
  rw [hL u, List.head?_eq_getElem?, parStep_eq_true]
  simp [NumExpr.eval]

end Tiling.Poly
