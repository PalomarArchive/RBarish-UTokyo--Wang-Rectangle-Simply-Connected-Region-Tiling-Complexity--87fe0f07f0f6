module

public import Tiling.Machines.Transducer
import Lean.Elab.Tactic.Omega

/-!
# Small finite-state transducers

Finite-state transducers that are used to combine polynomial-time functions: writing a bit in
front of a word, deleting the first bit, deleting the header `1^n 0` of a paired word,
keeping only the first bit, negating it, the conjunction and the disjunction of two bits, and
gates that copy the rest of a word only if its first bit has a given value. By
`Transducer.polyTime`, each of them computes a polynomial-time function.
-/

@[expose] public section

namespace Tiling.Poly

open Complexity

/-! ## Writing a bit in front -/

/-- The bit that the transducer `consT` still has to write in the state `q`. -/
def pendingBit (b : Bool) (q : Fin 3) : Bool :=
  if q = 1 then false else if q = 2 then true else b

/-- The transducer that writes the bit `b` in front of its input: it writes every letter one
step late. -/
def consT (b : Bool) : Transducer where
  states := 2
  start := 0
  next := fun q c => (if c then 2 else 1, some (pendingBit b q))
  flush := fun q => some (pendingBit b q)

theorem consT_runFrom (b : Bool) (q : Fin 3) (w : List Bool) :
    (consT b).runFrom q w = pendingBit b q :: w := by
  induction w generalizing q with
  | nil => rfl
  | cons c w ih =>
    cases c
    · exact congrArg (pendingBit b q :: ·) (ih 1)
    · exact congrArg (pendingBit b q :: ·) (ih 2)

@[simp] theorem consT_run (b : Bool) (w : List Bool) : (consT b).run w = b :: w :=
  consT_runFrom b 0 w

/-! ## Deleting letters -/

/-- The transducer that deletes the first letter of its input. -/
def dropT : Transducer where
  states := 1
  start := 0
  next := fun q c => if q = 0 then (1, none) else (1, some c)
  flush := fun _ => none

theorem dropT_runFrom_one (w : List Bool) : dropT.runFrom 1 w = w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    show [c] ++ dropT.runFrom 1 w = _
    rw [ih]; rfl

@[simp] theorem dropT_run (w : List Bool) : dropT.run w = w.drop 1 := by
  cases w with
  | nil => rfl
  | cons c w => exact dropT_runFrom_one w

/-- The transducer that deletes everything up to the first letter `0`, inclusive. -/
def headerT : Transducer where
  states := 1
  start := 0
  next := fun q c => if q = 0 then (if c then 0 else 1, none) else (1, some c)
  flush := fun _ => none

theorem headerT_runFrom_one (w : List Bool) : headerT.runFrom 1 w = w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    show [c] ++ headerT.runFrom 1 w = _
    rw [ih]; rfl

/-- The header `1^n 0` is deleted. -/
theorem headerT_run (n : Nat) (w : List Bool) :
    headerT.run (List.replicate n true ++ false :: w) = w := by
  unfold Transducer.run
  induction n with
  | zero => exact headerT_runFrom_one w
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ih

/-- The transducer `headerT` recovers the first word of a pair. -/
theorem headerT_pairWords (x : List Bool) : headerT.run (pairWords x []) = x := by
  unfold pairWords
  rw [headerT_run, List.append_nil]

/-- The transducer that writes nothing. -/
def emptyT : Transducer where
  states := 0
  start := 0
  next := fun _ _ => (0, none)
  flush := fun _ => none

@[simp] theorem emptyT_run (w : List Bool) : emptyT.run w = [] := by
  unfold Transducer.run
  induction w with
  | nil => rfl
  | cons c w ih => exact ih

/-! ## Bits -/

/-- The transducer that writes one bit: whether its input starts with a `1`. -/
def headT : Transducer where
  states := 1
  start := 0
  next := fun q c => if q = 0 then (1, some c) else (1, none)
  flush := fun q => if q = 0 then some false else none

theorem headT_runFrom_one (w : List Bool) : headT.runFrom 1 w = [] := by
  induction w with
  | nil => rfl
  | cons c w ih => exact ih

@[simp] theorem headT_run (w : List Bool) : headT.run w = [w.headD false] := by
  cases w with
  | nil => rfl
  | cons c w =>
    show [c] ++ headT.runFrom 1 w = _
    rw [headT_runFrom_one]; rfl

/-- The transducer that writes one bit: whether its input does not start with a `1`. -/
def notT : Transducer where
  states := 1
  start := 0
  next := fun q c => if q = 0 then (1, some (!c)) else (1, none)
  flush := fun q => if q = 0 then some true else none

theorem notT_runFrom_one (w : List Bool) : notT.runFrom 1 w = [] := by
  induction w with
  | nil => rfl
  | cons c w ih => exact ih

@[simp] theorem notT_run (w : List Bool) : notT.run w = [!(w.headD false)] := by
  cases w with
  | nil => rfl
  | cons c w =>
    show [!c] ++ notT.runFrom 1 w = _
    rw [notT_runFrom_one]; rfl

/-- The transducer that writes the conjunction of the first two letters (missing letters count
as `0`). -/
def andT : Transducer where
  states := 3
  start := 0
  next := fun q c =>
    if q = 0 then (if c then 1 else 2, none)
    else if q = 1 then (3, some c)
    else if q = 2 then (3, some false)
    else (3, none)
  flush := fun q => if q = 3 then none else some false

theorem andT_runFrom_three (w : List Bool) : andT.runFrom 3 w = [] := by
  induction w with
  | nil => rfl
  | cons c w ih => exact ih

@[simp] theorem andT_run (a b : Bool) (w : List Bool) : andT.run (a :: b :: w) = [a && b] := by
  cases a <;> cases b <;>
    (show _ ++ (_ ++ andT.runFrom 3 w) = _; rw [andT_runFrom_three]; rfl)

/-- The transducer that writes the disjunction of the first two letters (missing letters count
as `0`). -/
def orT : Transducer where
  states := 3
  start := 0
  next := fun q c =>
    if q = 0 then (if c then 1 else 2, none)
    else if q = 1 then (3, some true)
    else if q = 2 then (3, some c)
    else (3, none)
  flush := fun q => if q = 3 then none else if q = 1 then some true else some false

theorem orT_runFrom_three (w : List Bool) : orT.runFrom 3 w = [] := by
  induction w with
  | nil => rfl
  | cons c w ih => exact ih

@[simp] theorem orT_run (a b : Bool) (w : List Bool) : orT.run (a :: b :: w) = [a || b] := by
  cases a <;> cases b <;>
    (show _ ++ (_ ++ orT.runFrom 3 w) = _; rw [orT_runFrom_three]; rfl)

/-! ## Gates -/

/-- The transducer that copies the rest of its input if the first letter is `v`, and writes
nothing otherwise. -/
def gateT (v : Bool) : Transducer where
  states := 2
  start := 0
  next := fun q c =>
    if q = 0 then (if c = v then 1 else 2, none)
    else if q = 1 then (1, some c)
    else (2, none)
  flush := fun _ => none

theorem gateT_runFrom_one (v : Bool) (w : List Bool) : (gateT v).runFrom 1 w = w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    show [c] ++ (gateT v).runFrom 1 w = _
    rw [ih]; rfl

theorem gateT_runFrom_two (v : Bool) (w : List Bool) : (gateT v).runFrom 2 w = [] := by
  induction w with
  | nil => rfl
  | cons c w ih => exact ih

@[simp] theorem gateT_run (v c : Bool) (w : List Bool) :
    (gateT v).run (c :: w) = if c = v then w else [] := by
  cases c <;> cases v
  · exact gateT_runFrom_one false w
  · exact gateT_runFrom_two true w
  · exact gateT_runFrom_two false w
  · exact gateT_runFrom_one true w

end Tiling.Poly
