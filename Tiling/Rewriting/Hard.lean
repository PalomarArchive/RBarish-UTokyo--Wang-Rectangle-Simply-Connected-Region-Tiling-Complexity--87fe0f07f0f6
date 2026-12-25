module

public import Tiling.Rewriting.Emit
public import Tiling.Machines.Transducer
import Lean.Elab.Tactic.Omega

/-!
# Feasibility of rewriting programs is NP-hard

For a language in NP, the Cook–Levin theorem provides a formula emitter. Its occurrence table
is written by one machine, the swept program of the table by a second one, and a finite-state
transducer turns the emitted clauses into the code of the program. The program is feasible
exactly if the formula is satisfiable.
-/

@[expose] public section

namespace Tiling

open Complexity Complexity.SAT Complexity.StackTableauEmitter Complexity.Planar.Emit

/-! ## The code of a program -/

theorem Step.code_length (σ : Step) : σ.code.length = 3 := by
  cases σ <;> rfl

theorem Step.code_injective {σ τ : Step} (h : σ.code = τ.code) : σ = τ := by
  cases σ <;> cases τ <;> simp_all [Step.code]

theorem encodeProgram_cons (σ : Step) (P : List Step) :
    encodeProgram (σ :: P) = σ.code ++ encodeProgram P := rfl

theorem encodeProgram_injective {P Q : List Step} (h : encodeProgram P = encodeProgram Q) :
    P = Q := by
  induction P generalizing Q with
  | nil =>
    cases Q with
    | nil => rfl
    | cons τ Q =>
      have := congrArg List.length h
      rw [encodeProgram_cons, List.length_append, Step.code_length] at this
      simp [encodeProgram] at this
      omega
  | cons σ P ih =>
    cases Q with
    | nil =>
      have := congrArg List.length h
      rw [encodeProgram_cons, List.length_append, Step.code_length] at this
      simp [encodeProgram] at this
    | cons τ Q =>
      rw [encodeProgram_cons, encodeProgram_cons] at h
      have h1 := List.append_inj h (by rw [Step.code_length, Step.code_length])
      rw [Step.code_injective h1.1, ih h1.2]

/-- The code of a program belongs to the language exactly if the program is feasible. -/
theorem rewritingFeasibility_encode (P : List Step) :
    RewritingFeasibility (encodeProgram P) ↔ Feasible P := by
  constructor
  · rintro ⟨Q, hQ, hf⟩
    rw [← encodeProgram_injective hQ]; exact hf
  · intro h; exact ⟨P, rfl, h⟩

/-! ## From clauses to codes -/

/-- The transducer that turns the code of a formula whose clauses carry steps into the code of
the program. It skips the number of clauses, and from every clause code
`1110 c₁ 0 c₂ 0 c₃ 0` it writes the three bits `c₁ c₂ c₃`. -/
def clauseT : Transducer where
  states := 10
  start := 0
  next := fun q b =>
    match q with
    | ⟨0, _⟩ => (if b then 0 else 1, none)
    | ⟨1, _⟩ => (2, none)
    | ⟨2, _⟩ => (3, none)
    | ⟨3, _⟩ => (4, none)
    | ⟨4, _⟩ => (5, none)
    | ⟨5, _⟩ => (6, some b)
    | ⟨6, _⟩ => (7, none)
    | ⟨7, _⟩ => (8, some b)
    | ⟨8, _⟩ => (9, none)
    | ⟨9, _⟩ => (10, some b)
    | _ => (1, none)
  flush := fun _ => none

theorem encodeClause_stepClause (σ : Step) :
    encodeClause (stepClause σ) =
      [true, true, true, false] ++ σ.code.flatMap (fun b => [b, false]) := by
  cases σ <;> rfl

theorem clauseT_step (σ : Step) (rest : List Bool) :
    clauseT.runFrom 1 (encodeClause (stepClause σ) ++ rest) =
      σ.code ++ clauseT.runFrom 1 rest := by
  rw [encodeClause_stepClause]
  cases σ <;> rfl

theorem clauseT_header (m : Nat) (rest : List Bool) :
    clauseT.runFrom 0 (List.replicate m true ++ false :: rest) = clauseT.runFrom 1 rest := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ih

theorem clauseT_body (P : List Step) :
    clauseT.runFrom 1 (writeValues encodeClause (P.map stepClause)) = encodeProgram P := by
  induction P with
  | nil => rfl
  | cons σ P ih =>
    rw [List.map_cons, writeValues, clauseT_step, ih, encodeProgram_cons]

/-- The transducer maps the code of the formula that carries a program to the code of the
program. -/
theorem clauseT_run (P : List Step) :
    clauseT.run (encode (P.map stepClause)) = encodeProgram P := by
  have h : encode (P.map stepClause) = List.replicate (P.map stepClause).length true ++
      false :: writeValues encodeClause (P.map stepClause) := by
    unfold encode writeList
    rw [writeNat_eq]
    simp
  unfold Transducer.run
  rw [h]
  exact (clauseT_header _ _).trans (clauseT_body P)

/-! ## Hardness -/

/-- **Feasibility of prefix-to-suffix rewriting programs is NP-hard.** -/
theorem rewritingFeasibility_np_hard : NPHard RewritingFeasibility := by
  intro L hL
  obtain ⟨P, hP⟩ := CookLevinEmitter.inNP_emitter hL
  refine ⟨fun x => clauseT.run (encode ((stage2 P (rewriteG P)).emit
      (encode ((stage1 P).emit x (fun _ => x.length)))
      (fun _ => (encode ((stage1 P).emit x (fun _ => x.length))).length))), ?_, ?_⟩
  · exact polyTime_comp
      (f := fun x => encode ((stage2 P (rewriteG P)).emit
        (encode ((stage1 P).emit x (fun _ => x.length)))
        (fun _ => (encode ((stage1 P).emit x (fun _ => x.length))).length)))
      (g := clauseT.run) clauseT.polyTime (polyTime_two_stages (stage1 P) (rewriteG P |> stage2 P))
  · intro x
    show L x ↔ RewritingFeasibility (clauseT.run (encode ((stage2 P (rewriteG P)).emit
      (word1 P x) (fun _ => (word1 P x).length))))
    rw [stage2_emit P (rewriteG P) (word1 P x) (emit_length_le P x) (word1_length P x),
      rewriteG_emit, clauseT_run, rewritingFeasibility_encode, ← swept_tableQ,
      feasible_swept_tableQ_iff, hP x, SAT_encode_iff]
    exact (sat_iff_bits _ _ (emit_var_lt P x) _ (bits_word1 P x)).symm

end Tiling
