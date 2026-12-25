module

public import Complexity.Planar.VerifierMain
import Lean.Elab.Tactic.Omega

/-!
# Membership in NP from bounded checks

A language is in NP if its members are exactly the words `x` that have a certificate `w`, of a
length `certLen |x|` that is polynomial in `|x|`, such that a fixed bounded check holds on the
paired word `1^|x| 0 x w`. A bounded check is a conjunction of universally quantified
comparisons of numeric expressions and tests of bits of the word, in the check language of the
Cook–Levin development; it is compiled to a formula emitter, and the emitter to a machine.

The check runs with slot `0` holding `|x|`; slot `1` is used to find `|x|` and is free
afterward. All other slots start with the length of the paired word.
-/

@[expose] public section

namespace Tiling

open Complexity Complexity.Planar Complexity.Planar.Chk Complexity.StackTableauEmitter

section verifier

variable {S : Nat}

/-- The paired word starts with `1^L 0`, where `L` is the value of slot `0`. -/
def headerC : Chk (S + 2) :=
  .both (.all 1 (.slot 0) (reqBit (.slot 1) true)) (reqBit (.slot 0) false)

theorem holds_headerC (u : List Bool) (ρ : Fin (S + 2) → Nat) :
    Holds u (headerC : Chk (S + 2)) ρ ↔
      (∀ i, i < ρ 0 → u[i]? = some true) ∧ u[ρ 0]? = some false := by
  simp only [headerC, holds_both, holds_all, holds_reqBit, Ex.eval_slot, setSlot_same]

/-- Slot `0` is the guessed length; the others start as the length of the word. -/
def slotMap : Fin (S + 2) → Fin 2 := fun t => if t = 0 then 0 else 1

/-- The length of the paired word for the guessed length in the variable `0`. -/
def totalE (certE : NumExpr 2) : NumExpr 2 :=
  .add (.add (.mul (.const 2) (.var 0)) (.const 1)) certE

/-- The verifier as an emitter: for the guessed length that matches the length of the word,
emit one empty clause and run the checks. -/
def checkProgram (certE : NumExpr 2) (V : Chk (S + 2)) : ClauseProgram 1 :=
  .forDown (.var 0) (.ifLe (totalE certE) (.var 1)
    (.ifLe (.var 1) (totalE certE)
      (.seq (.clause []) ((Chk.both headerC V).compile slotMap)) .skip) .skip)

variable (certLen : Nat → Nat) (certE : NumExpr 2)

/-- The emitter emits exactly one empty clause if and only if some guessed length matches the
length of the word and the checks hold for it. -/
theorem checkProgram_emit (V : Chk (S + 2))
    (hcertE : ∀ env : Env 2, certE.eval env = certLen (env 0))
    (hmono : ∀ a b, a ≤ b → certLen a ≤ certLen b) (u : List Bool) :
    (checkProgram certE V).emit u (fun _ => u.length) = [[]] ↔
      ∃ L, 2 * L + 1 + certLen L = u.length ∧
        Holds u (Chk.both headerC V) (fun t => if t = 0 then L else u.length) := by
  let total := fun L => 2 * L + 1 + certLen L
  have htotal_lt : ∀ a b, a < b → total a < total b := by
    intro a b hab
    have := hmono a b (by omega)
    simp only [total]; omega
  have htotal_inj : ∀ a b, total a = total b → a = b := by
    intro a b h
    rcases Nat.lt_trichotomy a b with hab | hab | hab
    · have := htotal_lt a b hab; omega
    · exact hab
    · have := htotal_lt b a hab; omega
  let E := fun L => ((Chk.both headerC V).compile slotMap).emit u (extend L (fun _ => u.length))
  let G := fun L => if total L = u.length then [] :: E L else []
  have heval : ∀ L, (totalE certE).eval (extend L (fun _ => u.length)) = total L := by
    intro L
    simp only [totalE, NumExpr.eval, hcertE, extend_zero, total]
  have hstep : ∀ L, (ClauseProgram.ifLe (totalE certE) (.var 1)
      (.ifLe (.var 1) (totalE certE)
        (.seq (.clause []) ((Chk.both headerC V).compile slotMap)) .skip)
      .skip).emit u (extend L (fun _ => u.length)) = G L := by
    intro L
    have h1 : (NumExpr.var 1 : NumExpr 2).eval (extend L (fun _ => u.length)) = u.length := rfl
    simp only [ClauseProgram.emit, heval, h1, G]
    by_cases hL : total L = u.length
    · simp [hL, E]
    · by_cases h2 : total L ≤ u.length
      · simp [hL, h2, show ¬ u.length ≤ total L by omega]
      · simp [hL, h2]
  have hE : ∀ L, E L = [] ↔
      Holds u (Chk.both headerC V) (fun t => if t = 0 then L else u.length) := by
    intro L
    apply compile_holds
    intro t
    by_cases ht : t = 0
    · subst ht; rfl
    · simp only [slotMap, ht, ite_false]; rfl
  simp only [checkProgram, ClauseProgram.emit_forDown, hstep]
  have hb : (NumExpr.var 0 : NumExpr 1).eval (fun _ => u.length) = u.length := rfl
  rw [hb]
  by_cases hex : ∃ L, total L = u.length
  · obtain ⟨L0, hL0⟩ := hex
    have hlt : L0 < u.length := by
      have : total L0 = u.length := hL0
      simp only [total] at this; omega
    rw [Vf.flatMap_single G L0 _ (by simp [hlt])
      (List.pairwise_reverse.mpr (List.nodup_range.imp fun h => Ne.symm h))
      (by
        intro a _ hne
        simp only [G]
        have : total a ≠ u.length := fun h => hne (htotal_inj a L0 (h.trans hL0.symm))
        simp [this])]
    simp only [G, hL0, ite_true, List.cons.injEq, true_and]
    constructor
    · intro h; exact ⟨L0, hL0, (hE L0).mp h⟩
    · rintro ⟨L, hL, hh⟩
      have := htotal_inj L L0 (hL.trans hL0.symm)
      subst this
      exact (hE L).mpr hh
  · have hz : (List.range u.length).reverse.flatMap G = [] := by
      rw [Chk.flatMap_eq_nil_iff]
      intro a _
      have : total a ≠ u.length := fun h => hex ⟨a, h⟩
      simp [G, this]
    rw [hz]
    constructor
    · intro h; cases h
    · rintro ⟨L, hL, _⟩; exact absurd ⟨L, hL⟩ hex

/-- On a paired word, the emitter accepts exactly the certificates of the right length on
which the checks hold. -/
theorem checkProgram_accepts (V : Chk (S + 2))
    (hcertE : ∀ env : Env 2, certE.eval env = certLen (env 0))
    (hmono : ∀ a b, a ≤ b → certLen a ≤ certLen b) (x w : List Bool) :
    (checkProgram certE V).emit (pairWords x w) (fun _ => (pairWords x w).length) = [[]] ↔
      w.length = certLen x.length ∧
        Holds (pairWords x w) V (fun t => if t = 0 then x.length else (pairWords x w).length) := by
  rw [checkProgram_emit certLen certE V hcertE hmono]
  constructor
  · rintro ⟨L, hL, hh⟩
    rw [holds_both, holds_headerC] at hh
    have hLx : L = x.length := by
      have := (Vf.header_pw x w L).mp hh.1
      exact this
    subst hLx
    refine ⟨?_, hh.2⟩
    rw [Vf.pw_length] at hL; omega
  · rintro ⟨hlen, hv⟩
    refine ⟨x.length, by rw [Vf.pw_length, hlen], ?_⟩
    rw [holds_both, holds_headerC]
    exact ⟨(Vf.header_pw x w x.length).mpr rfl, hv⟩

/-- **Membership in NP from bounded checks.** -/
theorem inNP_of_checks (V : Chk (S + 2))
    (hcertE : ∀ env : Env 2, certE.eval env = certLen (env 0))
    (hmono : ∀ a b, a ≤ b → certLen a ≤ certLen b)
    (c e : Nat) (hpoly : ∀ n, certLen n ≤ powerBound c e n) {L : Language}
    (hL : ∀ x, L x ↔ ∃ w : List Bool, w.length = certLen x.length ∧
      Holds (pairWords x w) V (fun t => if t = 0 then x.length else (pairWords x w).length)) :
    InNP L := by
  apply inNP_of_emitter (checkProgram certE V) c e
  intro x
  rw [hL x]
  constructor
  · rintro ⟨w, hw, hv⟩
    exact ⟨w, hw ▸ hpoly _, (checkProgram_accepts certLen certE V hcertE hmono x w).mpr ⟨hw, hv⟩⟩
  · rintro ⟨w, _, he⟩
    obtain ⟨hw, hv⟩ := (checkProgram_accepts certLen certE V hcertE hmono x w).mp he
    exact ⟨w, hw, hv⟩

end verifier

end Tiling
