module

public import Tiling.Rect3.Signals
import Lean.Elab.Tactic.Omega

/-!
# The region of a plan

For an integer `t`, line `t` is the horizontal line between the rows `t - 1` and `t`. A stored
bit is `710` columns wide: three markers, the storage stack, and three more markers, in slots
of widths `98, 98, 98, 122, 98, 98, 98`; with the bridge to the next stored bit it is `808`
columns wide. The column `xi P j n` is the left end of stored bit `j` below the rows in which
`n` signals have passed it; every signal moves the stacks that it passes `97` columns to the
left.

The region of a plan consists of a main part and of branches.

* The main part has one interval in every row between the join line of step `0` and the split
  line of the discard. It contains the stored bits of the string, side by side, and the signals
  that have entered and not left. Its left end moves left by `97` on the entry line of a
  signal and right on a split line, where the stored bits that a step removes leave it; its
  right end moves left by `97` on the exit line of a signal and right on a join line, where the
  stored bits that a step creates are added.
* The upper branch of a step holds the stored bits that the step creates, from the top lines
  of their slots down to the join line of the step.
* The lower branch of a step holds the stored bits that the step removes, from the split line
  of the step down to the bottom lines of their slots.
-/

@[expose] public section

namespace Tiling.Rect3

open Tiling

/-! ## Lines of the steps -/

/-- The join line of step `i`: the line on which the stored bits that the step creates are
joined to the main part. -/
def joinLine (P : Plan) (i : Nat) : Int := (base P i + 45) * 2938 + 1356 * Rb P i - 6

/-- The split line of step `i`: the line on which the stored bits that the step removes are
split off from the main part. -/
def splitLine (P : Plan) (i : Nat) : Int := (base P i + 74) * 2938 + 1356 * Lb P (i + 1) - 6

/-! ## The main part -/

/-- The stored bits of the main part in row `y` end before the stored bit `Rrow P y`: this is
`Rb P (i + 1)` for the last step `i` whose join line is at most `y`. -/
def Rrow (P : Plan) (y : Int) : Nat :=
  Rb P ((List.range P.length).countP fun i => joinLine P i ≤ y)

/-- The stored bits of the main part in row `y` begin with the stored bit `Lrow P y`: this is
`Lb P (i + 1)` for the last step `i` whose split line is at most `y`, and `0` if there is no
such step. -/
def Lrow (P : Plan) (y : Int) : Nat :=
  Lb P ((List.range P.length).countP fun i => splitLine P i ≤ y)

/-- The number of signals whose entry line is at most `y`. -/
def nIn (P : Plan) (y : Int) : Nat := (signals P).countP fun s => s.entry ≤ y

/-- The number of signals whose exit line is at most `y`. -/
def nOut (P : Plan) (y : Int) : Nat := (signals P).countP fun s => s.exit ≤ y

/-- The number of signals up to the last guard of step `i`: the signals of level less than
`base P i + 45`. -/
def nMinus (P : Plan) (i : Nat) : Nat := (signals P).countP fun s => s.level < base P i + 45

/-- The number of signals up to the signals of step `i`: the signals of level less than
`base P i + 74`. -/
def nPlus (P : Plan) (i : Nat) : Nat := (signals P).countP fun s => s.level < base P i + 74

/-- The left end of stored bit `j` below the rows in which `n` signals have passed it. -/
def xi (P : Plan) (j n : Nat) : Int := 97 * (10 * P.length + 2) + 808 * j - 97 * n

/-- The main part: in every row `y` from the join line of step `0` to the row above the split
line of the last step, the columns from `xi P (Lrow P y) (nIn P y)` to the column before
`xi P (Rrow P y) (nOut P y) - 98`. -/
def mainPart (P : Plan) (c : Cell) : Prop :=
  joinLine P 0 ≤ c.2 ∧ c.2 < splitLine P (P.length - 1) ∧
    xi P (Lrow P c.2) (nIn P c.2) ≤ c.1 ∧ c.1 < xi P (Rrow P c.2) (nOut P c.2) - 98

/-! ## Slots and branches -/

/-- The first column of a slot, relative to the left end of its stored bit. The slots `0` to
`5` are those of the markers, the slot `6` is the slot of the bridge to the next stored bit,
and the slot `7` is the slot of the storage stack, which lies between the markers `2`
and `3`. -/
def slotOff : Nat → Int
  | 0 => 0
  | 1 => 98
  | 2 => 196
  | 3 => 416
  | 4 => 514
  | 5 => 612
  | 6 => 710
  | _ => 294

/-- The width of a slot. -/
def slotWidth (q : Nat) : Int := if q = 7 then 122 else 98

/-- The top line of a slot in an upper branch, relative to the line of the marker `0` on the
level eight levels below the base level of the step. -/
def slotTop (q : Nat) : Int := if q = 7 then 1363 else dq q

/-- The bottom line of a slot in a lower branch, relative to the line of the marker `0` on
the level `84` levels below the base level of the step. -/
def slotBot (q : Nat) : Int := if q = 7 then -1479 else dq q

/-- The top line of the slot `q` of the stored bit `Rb P i + e`, which step `i` creates. -/
def upperTop (P : Plan) (i e q : Nat) : Int :=
  (base P i + 8) * 2938 + 1356 * (Rb P i + e) + slotTop q

/-- The bottom line of the slot `q` of the stored bit `Lb P i + e`, which step `i` removes. -/
def lowerBot (P : Plan) (i e q : Nat) : Int :=
  (base P i + 84) * 2938 + 1356 * (Lb P i + e) + slotBot q

/-- The upper branches: for every step `i` and every stored bit `Rb P i + e` that it creates,
the slots of the six markers and of the storage stack, and the slot of the bridge to the next
stored bit if the step creates that one as well; every slot from its top line down to the row
above the join line of the step. -/
def upperBranch (P : Plan) (c : Cell) : Prop :=
  ∃ i e q, i < P.length ∧ e < creAt P i ∧ q < 8 ∧ (q = 6 → e + 1 < creAt P i) ∧
    xi P (Rb P i + e) (nMinus P i) + slotOff q ≤ c.1 ∧
    c.1 < xi P (Rb P i + e) (nMinus P i) + slotOff q + slotWidth q ∧
    upperTop P i e q ≤ c.2 ∧ c.2 < joinLine P i

/-- The lower branches: for every step `i` and every stored bit `Lb P i + e` that it removes,
the slots of the six markers and of the storage stack, and the slot of the bridge to the next
stored bit if the step removes that one as well; every slot from the split line of the step
down to the row above its bottom line. -/
def lowerBranch (P : Plan) (c : Cell) : Prop :=
  ∃ i e q, i < P.length ∧ e < remAt P i ∧ q < 8 ∧ (q = 6 → e + 1 < remAt P i) ∧
    xi P (Lb P i + e) (nPlus P i) + slotOff q ≤ c.1 ∧
    c.1 < xi P (Lb P i + e) (nPlus P i) + slotOff q + slotWidth q ∧
    splitLine P i ≤ c.2 ∧ c.2 < lowerBot P i e q

/-- **The region of a plan**: the main part, the upper branches and the lower branches. -/
def region (P : Plan) (c : Cell) : Prop :=
  mainPart P c ∨ upperBranch P c ∨ lowerBranch P c

end Tiling.Rect3
