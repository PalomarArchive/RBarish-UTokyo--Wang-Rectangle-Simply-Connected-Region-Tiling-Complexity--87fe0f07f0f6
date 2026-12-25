module

public import Tiling.Rewriting.RunSpec
public import Tiling.Machines.Checks
import Lean.Elab.Tactic.Omega

/-!
# The verifier for runs, as a bounded check

The certificate of a word `x` of length `L` consists of `L + 1` numeric fields of width
`L + 2`, the lengths of the strings of a run, followed by `L + 1` rows of `L + 1` bits, the
letters of these strings. The check finds the number `m` of steps with `3 m = L`, reads the
code of every step from `x`, and tests the local condition of the step on two consecutive
rows.
-/

@[expose] public section

namespace Tiling

open Complexity Complexity.Planar Complexity.Planar.Chk

namespace RunV

/-- Expressions and checks over eight slots. -/
abbrev X := Ex 8
abbrev C := Chk 8

/-- The slots: the length of the word, a counter, the number of steps, the current step, the
two lengths, a position in a row, and the index of a field. -/
def sL : Fin 8 := 0
def st : Fin 8 := 1
def sm : Fin 8 := 2
def sj : Fin 8 := 3
def sa : Fin 8 := 4
def sb : Fin 8 := 5
def sp : Fin 8 := 6
def sq : Fin 8 := 7

def E (s : Fin 8) : X := .slot s
def k (c : Nat) : X := .const c

/-- The width of a length field. -/
def Bx : X := .add (E sL) (k 2)
/-- The width of a row of letters. -/
def Dx : X := .add (E sL) (k 1)
/-- The position of the certificate in the paired word. -/
def base : X := .add (.mul (k 2) (E sL)) (k 1)
/-- The offset of the length field `j`. -/
def fo (j : X) : X := .add base (.mul j Bx)
/-- The offset of the row `j`. -/
def ro (j : X) : X := .add (.add base (.mul Dx Bx)) (.mul j Dx)
/-- The position of the bit `i` of the word. -/
def xp (i : X) : X := .add (.add (E sL) (k 1)) i

/-- The offset of the length field `j`, for a word of length `L`. -/
def fieldOff (L j : Nat) : Nat := 2 * L + 1 + j * (L + 2)
/-- The offset of the row `j`, for a word of length `L`. -/
def rowOff (L j : Nat) : Nat := 2 * L + 1 + (L + 1) * (L + 2) + j * (L + 1)
/-- The length of a certificate. -/
def certLen (L : Nat) : Nat := (L + 1) * (L + 2) + (L + 1) * (L + 1)

/-- The rows before and after the current step. -/
def rowJ : X := ro (E sj)
def rowJ' : X := ro (.add (E sj) (k 1))

/-- The local condition of the step with the code `c₁ c₂ c₃`. -/
def stepBody : Bool → Bool → Bool → C
  | false, false, false =>
    .both (reqEq (E sb) (.add (E sa) (k 1)))
      (.all sp (E sa) (eqBits (.add rowJ (E sp)) (.add rowJ' (E sp))))
  | false, false, true =>
    .both (reqLe (k 1) (E sa)) (.both (reqEq (E sb) (E sa))
      (.both (.all sp (.sub (E sa) (k 1))
          (eqBits (.add rowJ (.add (E sp) (k 1))) (.add rowJ' (E sp))))
        (eqBits (.add rowJ (k 0)) (.add rowJ' (.sub (E sa) (k 1))))))
  | false, true, false =>
    .both (reqLe (k 1) (E sa)) (.both (reqEq (E sb) (.add (E sa) (k 1)))
      (.both (.all sp (.sub (E sa) (k 1))
          (eqBits (.add rowJ (.add (E sp) (k 1))) (.add rowJ' (E sp))))
        (.both (eqBits (.add rowJ (k 0)) (.add rowJ' (.sub (E sa) (k 1))))
          (eqBits (.add rowJ (k 0)) (.add rowJ' (E sa))))))
  | false, true, true => .fail
  | true, false, b₀ =>
    .both (reqLe (k 2) (E sa)) (.both (reqEq (.add (E sb) (k 2)) (E sa))
      (.both (orBit (.add rowJ (k 0)) b₀ (orBit (.add rowJ (k 1)) b₀ .fail))
        (.all sp (E sb) (eqBits (.add rowJ (.add (E sp) (k 2))) (.add rowJ' (E sp))))))
  | true, true, b₀ =>
    .both (reqLe (k 3) (E sa)) (.both (reqEq (.add (E sb) (k 3)) (E sa))
      (.both (orBit (.add rowJ (k 0)) b₀ (orBit (.add rowJ (k 1)) b₀
          (orBit (.add rowJ (k 2)) b₀ .fail)))
        (.all sp (E sb) (eqBits (.add rowJ (.add (E sp) (k 3))) (.add rowJ' (E sp))))))

/-- Read the code of the current step and test its local condition. -/
def stepC : C :=
  caseBit (xp (.mul (k 3) (E sj))) fun c₁ =>
    caseBit (xp (.add (.mul (k 3) (E sj)) (k 1))) fun c₂ =>
      caseBit (xp (.add (.mul (k 3) (E sj)) (k 2))) fun c₃ => stepBody c₁ c₂ c₃

/-- The checks for the number of steps in the slot `sm`. -/
def mainC : C :=
  .both (readField (fo (k 0)) Bx sa (reqEq (E sa) (k 0)))
    (.both (readField (fo (E sm)) Bx sa (reqEq (E sa) (k 1)))
      (.all sj (E sm)
        (readField (fo (E sj)) Bx sa (readField (fo (.add (E sj) (k 1))) Bx sb stepC))))

/-- The length of the word is a multiple of three. -/
def divC : C :=
  .all st (.add (E sL) (k 1))
    (.both (whenEq (.add (.mul (k 3) (E st)) (k 1)) (E sL) .fail)
      (whenEq (.add (.mul (k 3) (E st)) (k 2)) (E sL) .fail))

/-- All length fields are well formed. -/
def wfC : C := .all sq (.add (E sL) (k 1)) (wfFieldC (fo (E sq)) Bx st)

/-- **The verifier for runs.** -/
def runV : C :=
  .both divC (.both wfC (.all sm (.add (E sL) (k 1)) (whenEq (.mul (k 3) (E sm)) (E sL) mainC)))

/-! ## The meaning of the checks -/

/-- The rows of the certificate in the paired word `u`. -/
def rowU (u : List Bool) (L j : Nat) : Nat → Option Bool := fun p => u[rowOff L j + p]?

theorem holds_stepBody_append (u : List Bool) (ρ : Fin 8 → Nat) :
    Holds u (stepBody false false false) ρ ↔
      StepSpec .append (ρ sa) (ρ sb) (rowU u (ρ sL) (ρ sj)) (rowU u (ρ sL) (ρ sj + 1)) := by
  simp only [stepBody, holds_both, holds_reqEq, holds_all, holds_eqBits, StepSpec, SameAt, rowU]
  simp [Ex.eval, rowJ, rowJ', ro, base, Dx, Bx, E, k, setSlot, sL, sj, sa, sb, sp, rowOff]

theorem holds_stepBody_rotate (u : List Bool) (ρ : Fin 8 → Nat) :
    Holds u (stepBody false false true) ρ ↔
      StepSpec .rotate (ρ sa) (ρ sb) (rowU u (ρ sL) (ρ sj)) (rowU u (ρ sL) (ρ sj + 1)) := by
  simp only [stepBody, holds_both, holds_reqEq, holds_reqLe, holds_all, holds_eqBits, StepSpec,
    SameAt, rowU]
  simp [Ex.eval, rowJ, rowJ', ro, base, Dx, Bx, E, k, setSlot, sL, sj, sa, sb, sp, rowOff]

theorem holds_stepBody_duplicate (u : List Bool) (ρ : Fin 8 → Nat) :
    Holds u (stepBody false true false) ρ ↔
      StepSpec .duplicate (ρ sa) (ρ sb) (rowU u (ρ sL) (ρ sj)) (rowU u (ρ sL) (ρ sj + 1)) := by
  simp only [stepBody, holds_both, holds_reqEq, holds_reqLe, holds_all, holds_eqBits, StepSpec,
    SameAt, rowU]
  simp [Ex.eval, rowJ, rowJ', ro, base, Dx, Bx, E, k, setSlot, sL, sj, sa, sb, sp, rowOff]

theorem holds_stepBody_matchTwo (u : List Bool) (ρ : Fin 8 → Nat) (b₀ : Bool) :
    Holds u (stepBody true false b₀) ρ ↔
      StepSpec (.matchDelete false b₀) (ρ sa) (ρ sb) (rowU u (ρ sL) (ρ sj))
        (rowU u (ρ sL) (ρ sj + 1)) := by
  simp only [stepBody, holds_both, holds_reqEq, holds_reqLe, holds_all, holds_eqBits, holds_orBit,
    holds_fail, or_false, StepSpec, SameAt, rowU]
  simp [Ex.eval, rowJ, rowJ', ro, base, Dx, Bx, E, k, setSlot, sL, sj, sa, sb, sp, rowOff]

theorem holds_stepBody_matchThree (u : List Bool) (ρ : Fin 8 → Nat) (b₀ : Bool) :
    Holds u (stepBody true true b₀) ρ ↔
      StepSpec (.matchDelete true b₀) (ρ sa) (ρ sb) (rowU u (ρ sL) (ρ sj))
        (rowU u (ρ sL) (ρ sj + 1)) := by
  simp only [stepBody, holds_both, holds_reqEq, holds_reqLe, holds_all, holds_eqBits, holds_orBit,
    holds_fail, or_false, StepSpec, SameAt, rowU]
  simp [Ex.eval, rowJ, rowJ', ro, base, Dx, Bx, E, k, setSlot, sL, sj, sa, sb, sp, rowOff]

/-- The local condition of a code holds exactly if the code is that of a step whose local
condition holds. -/
theorem holds_stepBody (u : List Bool) (ρ : Fin 8 → Nat) (c₁ c₂ c₃ : Bool) :
    Holds u (stepBody c₁ c₂ c₃) ρ ↔
      ∃ σ : Step, σ.code = [c₁, c₂, c₃] ∧
        StepSpec σ (ρ sa) (ρ sb) (rowU u (ρ sL) (ρ sj)) (rowU u (ρ sL) (ρ sj + 1)) := by
  have key : ∀ (σ₀ : Step) (Q : Step → Prop), σ₀.code = [c₁, c₂, c₃] →
      ((∃ σ : Step, σ.code = [c₁, c₂, c₃] ∧ Q σ) ↔ Q σ₀) := by
    intro σ₀ Q h0
    constructor
    · rintro ⟨σ, hσ, h⟩
      rw [← Step.code_injective (hσ.trans h0.symm)]; exact h
    · intro h; exact ⟨σ₀, h0, h⟩
  cases c₁ with
  | false =>
    cases c₂ with
    | false =>
      cases c₃ with
      | false => rw [holds_stepBody_append, key .append _ rfl]
      | true => rw [holds_stepBody_rotate, key .rotate _ rfl]
    | true =>
      cases c₃ with
      | false => rw [holds_stepBody_duplicate, key .duplicate _ rfl]
      | true =>
        simp only [stepBody, holds_fail, false_iff]
        rintro ⟨σ, hσ, _⟩
        cases σ <;> simp [Step.code] at hσ
  | true =>
    cases c₂ with
    | false => rw [holds_stepBody_matchTwo, key (.matchDelete false c₃) _ rfl]
    | true => rw [holds_stepBody_matchThree, key (.matchDelete true c₃) _ rfl]

theorem Step.code_eq (σ : Step) : ∃ c₁ c₂ c₃, σ.code = [c₁, c₂, c₃] := by
  cases σ <;> exact ⟨_, _, _, rfl⟩

theorem holds_stepC (u : List Bool) (ρ : Fin 8 → Nat) :
    Holds u stepC ρ ↔
      ∃ σ : Step, u[ρ sL + 1 + 3 * ρ sj]? = σ.code[0]? ∧
        u[ρ sL + 1 + (3 * ρ sj + 1)]? = σ.code[1]? ∧
        u[ρ sL + 1 + (3 * ρ sj + 2)]? = σ.code[2]? ∧
        StepSpec σ (ρ sa) (ρ sb) (rowU u (ρ sL) (ρ sj)) (rowU u (ρ sL) (ρ sj + 1)) := by
  simp only [stepC, holds_caseBit, holds_stepBody]
  have e0 : (xp (.mul (k 3) (E sj))).eval ρ = ρ sL + 1 + 3 * ρ sj := rfl
  have e1 : (xp (.add (.mul (k 3) (E sj)) (k 1))).eval ρ = ρ sL + 1 + (3 * ρ sj + 1) := rfl
  have e2 : (xp (.add (.mul (k 3) (E sj)) (k 2))).eval ρ = ρ sL + 1 + (3 * ρ sj + 2) := rfl
  rw [e0, e1, e2]
  constructor
  · rintro ⟨c₁, h1, c₂, h2, c₃, h3, σ, hσ, hs⟩
    exact ⟨σ, by rw [hσ]; exact h1, by rw [hσ]; exact h2, by rw [hσ]; exact h3, hs⟩
  · rintro ⟨σ, h1, h2, h3, hs⟩
    obtain ⟨c₁, c₂, c₃, hσ⟩ := Step.code_eq σ
    rw [hσ] at h1 h2 h3
    exact ⟨c₁, h1, c₂, h2, c₃, h3, σ, hσ, hs⟩

/-- The length stored in the field `j`. -/
def lenU (u : List Bool) (L j : Nat) : Nat := tval u (fieldOff L j) (L + 2)

theorem holds_mainC (u : List Bool) (ρ : Fin 8 → Nat)
    (hwf : ∀ q, q < ρ sL + 1 → FieldWF u (fieldOff (ρ sL) q) (ρ sL + 2))
    (hm : ρ sm < ρ sL + 1) :
    Holds u mainC ρ ↔
      RunCert (fun i => u[ρ sL + 1 + i]?) (ρ sm) (lenU u (ρ sL)) (rowU u (ρ sL)) := by
  have hB : ∀ ρ' : Fin 8 → Nat, 0 < Bx.eval ρ' := by
    intro ρ'; show 0 < ρ' sL + 2; omega
  unfold mainC
  rw [holds_both, holds_both,
    holds_readField u (fo (k 0)) Bx sa _ ρ rfl (hwf 0 (by omega)) (hB ρ),
    holds_readField u (fo (E sm)) Bx sa _ ρ rfl (hwf (ρ sm) hm) (hB ρ),
    holds_reqEq, holds_reqEq, holds_all]
  have hstep : ∀ i, i < ρ sm →
      (Holds u (readField (fo (E sj)) Bx sa (readField (fo (.add (E sj) (k 1))) Bx sb stepC))
          (setSlot ρ sj i) ↔
        ∃ σ : Step, u[ρ sL + 1 + 3 * i]? = σ.code[0]? ∧
          u[ρ sL + 1 + (3 * i + 1)]? = σ.code[1]? ∧
          u[ρ sL + 1 + (3 * i + 2)]? = σ.code[2]? ∧
          StepSpec σ (lenU u (ρ sL) i) (lenU u (ρ sL) (i + 1)) (rowU u (ρ sL) i)
            (rowU u (ρ sL) (i + 1))) := by
    intro i hi
    have hw1 : FieldWF u ((fo (E sj)).eval (setSlot ρ sj i)) (Bx.eval (setSlot ρ sj i)) :=
      hwf i (by omega)
    rw [holds_readField u (fo (E sj)) Bx sa _ (setSlot ρ sj i) rfl hw1 (hB _)]
    have hw2 : FieldWF u
        ((fo (.add (E sj) (k 1))).eval
          (setSlot (setSlot ρ sj i) sa (tval u ((fo (E sj)).eval (setSlot ρ sj i))
            (Bx.eval (setSlot ρ sj i)))))
        (Bx.eval (setSlot (setSlot ρ sj i) sa (tval u ((fo (E sj)).eval (setSlot ρ sj i))
            (Bx.eval (setSlot ρ sj i))))) :=
      hwf (i + 1) (by omega)
    rw [holds_readField u (fo (.add (E sj) (k 1))) Bx sb _ _ rfl hw2 (hB _), holds_stepC]
    rfl
  constructor
  · rintro ⟨h0, h1, hs⟩
    exact ⟨h0, h1, fun j hj => (hstep j hj).mp (hs j hj)⟩
  · intro h
    exact ⟨h.first, h.last, fun j hj => (hstep j hj).mpr (h.steps j hj)⟩

/-- The meaning of the verifier on a word `u`, for the length `L` in the slot `sL`. -/
def Spec (u : List Bool) (L : Nat) : Prop :=
  (∀ t, t < L + 1 → 3 * t + 1 ≠ L ∧ 3 * t + 2 ≠ L) ∧
  (∀ q, q < L + 1 → FieldWF u (fieldOff L q) (L + 2)) ∧
  (∀ m, m < L + 1 → 3 * m = L →
    RunCert (fun i => u[L + 1 + i]?) m (lenU u L) (rowU u L))

theorem holds_runV (u : List Bool) (ρ : Fin 8 → Nat) : Holds u runV ρ ↔ Spec u (ρ sL) := by
  unfold runV Spec
  rw [holds_both, holds_both]
  have hdiv : Holds u divC ρ ↔ ∀ t, t < ρ sL + 1 → 3 * t + 1 ≠ ρ sL ∧ 3 * t + 2 ≠ ρ sL := by
    simp only [divC, holds_all, holds_both, holds_whenEq, holds_fail]
    simp [Ex.eval, E, k, setSlot, sL, st]
  have hwf : Holds u wfC ρ ↔ ∀ q, q < ρ sL + 1 → FieldWF u (fieldOff (ρ sL) q) (ρ sL + 2) := by
    simp only [wfC, holds_all]
    constructor
    · intro h q hq
      exact (holds_wfFieldC u (fo (E sq)) Bx st _ rfl).mp (h q hq)
    · intro h q hq
      exact (holds_wfFieldC u (fo (E sq)) Bx st _ rfl).mpr (h q hq)
  rw [hdiv, hwf]
  have e1 : ∀ m, (setSlot ρ sm m) sm = m := fun m => setSlot_same ρ sm m
  have e2 : ∀ m, (setSlot ρ sm m) sL = ρ sL := fun m => setSlot_other ρ (by decide) m
  have hmain : ∀ m, m < ρ sL + 1 →
      (∀ q, q < ρ sL + 1 → FieldWF u (fieldOff (ρ sL) q) (ρ sL + 2)) →
      (Holds u mainC (setSlot ρ sm m) ↔
        RunCert (fun i => u[ρ sL + 1 + i]?) m (lenU u (ρ sL)) (rowU u (ρ sL))) := by
    intro m hm h2
    have := holds_mainC u (setSlot ρ sm m) (by rw [e2]; exact h2)
      (by rw [e1, e2]; exact hm)
    rw [e1, e2] at this
    exact this
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun m hm hL => ?_⟩
    have h := h3 m hm
    rw [holds_whenEq] at h
    have hm' := h (by
      show 3 * (setSlot ρ sm m) sm = (setSlot ρ sm m) sL
      rw [e1, e2]; exact hL)
    exact (hmain m hm h2).mp hm'
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun m hm => ?_⟩
    rw [holds_whenEq]
    intro hL
    have hm2 : m < ρ sL + 1 := hm
    have hL' : 3 * m = ρ sL := by
      have : 3 * (setSlot ρ sm m) sm = (setSlot ρ sm m) sL := hL
      rw [e1, e2] at this
      exact this
    exact (hmain m hm2 h2).mpr (h3 m hm2 hL')

end RunV

end Tiling
