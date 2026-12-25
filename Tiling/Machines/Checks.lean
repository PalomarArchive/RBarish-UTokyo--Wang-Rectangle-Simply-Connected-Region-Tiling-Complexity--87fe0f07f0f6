module

public import Tiling.Machines.Verifier
import Lean.Elab.Tactic.Omega

/-!
# Derived bounded checks

Small checks that are used by all verifiers: equality of two bits of the word, a
disjunction over bits, a case distinction on a bit, and well-formed numeric fields. A numeric
field of width `B` holds a number `v < B` as `v` ones followed by zeros.
-/

@[expose] public section

namespace Tiling

open Complexity Complexity.Planar Complexity.Planar.Chk

variable {S : Nat}

/-- The bits at the positions `p` and `q` exist and are equal. -/
def eqBits (p q : Ex S) : Chk S :=
  .bit p .fail (.bit q .fail .ok .fail) (.bit q .fail .fail .ok)

theorem holds_eqBits (u : List Bool) (p q : Ex S) (ρ : Fin S → Nat) :
    Holds u (eqBits p q) ρ ↔ ∃ c, u[p.eval ρ]? = some c ∧ u[q.eval ρ]? = some c := by
  simp only [eqBits, Holds]
  rcases hp : u[p.eval ρ]? with _ | _ | _ <;> rcases hq : u[q.eval ρ]? with _ | _ | _ <;> simp

/-- The bit at `p` exists and equals `c`, or the check `rest` holds. -/
def orBit (p : Ex S) (c : Bool) (rest : Chk S) : Chk S :=
  .bit p rest (if c then rest else .ok) (if c then .ok else rest)

theorem holds_orBit (u : List Bool) (p : Ex S) (c : Bool) (rest : Chk S) (ρ : Fin S → Nat) :
    Holds u (orBit p c rest) ρ ↔ (u[p.eval ρ]? = some c ∨ Holds u rest ρ) := by
  simp only [orBit, Holds]
  rcases hp : u[p.eval ρ]? with _ | _ | _ <;> cases c <;> simp

/-- The bit at `p` exists, and the check chosen by its value holds. -/
def caseBit (p : Ex S) (f : Bool → Chk S) : Chk S :=
  .bit p .fail (f false) (f true)

theorem holds_caseBit (u : List Bool) (p : Ex S) (f : Bool → Chk S) (ρ : Fin S → Nat) :
    Holds u (caseBit p f) ρ ↔ ∃ c, u[p.eval ρ]? = some c ∧ Holds u (f c) ρ := by
  simp only [caseBit, Holds]
  rcases hp : u[p.eval ρ]? with _ | _ | _ <;> simp

/-- The bit at `p` is not a one. -/
def notOneC (p : Ex S) : Chk S := .bit p .ok .ok .fail

theorem holds_notOneC (u : List Bool) (p : Ex S) (ρ : Fin S → Nat) :
    Holds u (notOneC p) ρ ↔ NotOne u (p.eval ρ) := by
  simp only [notOneC, Holds, NotOne]
  split <;> simp_all

/-- If the bit at `p` is not a one, the check `c` holds. -/
def whenNotOneC (p : Ex S) (c : Chk S) : Chk S := .bit p c c .ok

theorem holds_whenNotOneC (u : List Bool) (p : Ex S) (c : Chk S) (ρ : Fin S → Nat) :
    Holds u (whenNotOneC p c) ρ ↔ (NotOne u (p.eval ρ) → Holds u c ρ) := by
  simp only [whenNotOneC, Holds, NotOne]
  split <;> simp_all

/-- If the bit at `p` is a one, the check `c` holds. -/
def whenOneC (p : Ex S) (c : Chk S) : Chk S := .bit p .ok .ok c

theorem holds_whenOneC (u : List Bool) (p : Ex S) (c : Chk S) (ρ : Fin S → Nat) :
    Holds u (whenOneC p c) ρ ↔ (u[p.eval ρ]? = some true → Holds u c ρ) := by
  simp only [whenOneC, Holds]
  split <;> simp_all

/-- The field of width `B` at the offset `o` is well formed; the slot `s` is used as a
counter. -/
def wfFieldC (o B : Ex S) (s : Fin S) : Chk S :=
  .both (.all s (.sub B (.const 1))
      (whenNotOneC (.add o (.slot s)) (notOneC (.add (.add o (.slot s)) (.const 1)))))
    (notOneC (.sub (.add o B) (.const 1)))

theorem holds_wfFieldC (u : List Bool) (o B : Ex S) (s : Fin S) (ρ : Fin S → Nat)
    (hfo : o.fresh s = true) :
    Holds u (wfFieldC o B s) ρ ↔ FieldWF u (o.eval ρ) (B.eval ρ) := by
  simp only [wfFieldC, holds_both, holds_all, holds_whenNotOneC, holds_notOneC, Ex.eval,
    setSlot_same, Ex.eval_setSlot_fresh o s _ ρ hfo, FieldWF]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun b hb => h1 b (by omega), h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun b hb => h1 b (by omega), h2⟩

end Tiling
