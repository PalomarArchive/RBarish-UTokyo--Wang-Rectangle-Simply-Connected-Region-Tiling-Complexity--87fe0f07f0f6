module

public import Tiling.Rewriting.Addressed
import Lean.Elab.Tactic.Omega

/-!
# Gates

No step negates a bit, and no step exchanges two bits. Both operations are obtained from a
NAND gate, whose output is inserted as a free bit and then forced to the right value by three
deleting steps. Each gate is a fixed addressed program; its effect on a window of two (or one)
letters is found by evaluation, and it acts in the same way with any letters before and behind
the window.
-/

@[expose] public section

namespace Tiling

open AStep

/-- NAND of two bits. -/
def nandBit (x y : Bool) : Bool := !(x && y)

/-- The NAND gate: it replaces the two letters `x y` at the left end by `nandBit x y`. -/
def gNand : List AStep :=
  [dup 0, dup 2, ins 3, dup 3, del 1 true false, dup 1, dup 1, del 0 false true,
    del 1 false true]

/-- From a gate `G` for `f`, a program that maps `x y` to `f x t`, `f t y` with `t = f x y`. -/
def gOuter (G : List AStep) : List AStep :=
  [dup 0, dup 2] ++ ashift 1 G ++ [dup 1] ++ G ++ ashift 1 G

/-- The XOR gate. -/
def gXor : List AStep := gOuter gNand ++ gNand

/-- The exchange of two adjacent letters. -/
def gSwap : List AStep := gOuter gXor

/-- The negation of the letter at the left end. -/
def gNot : List AStep := dup 0 :: gNand

/-- The OR gate. -/
def gOr : List AStep := gNot ++ ashift 1 gNot ++ gNand

theorem gNand_length : gNand.length = 9 := rfl
theorem gXor_length : gXor.length = 39 := rfl
theorem gSwap_length : gSwap.length = 120 := rfl
theorem gNot_length : gNot.length = 10 := rfl
theorem gOr_length : gOr.length = 29 := rfl

theorem gNand_window : ∀ x y : Bool, aexec gNand [x, y] = [[nandBit x y]] := by decide

theorem gXor_window : ∀ x y : Bool, aexec gXor [x, y] = [[xor x y]] := by decide

theorem gSwap_window : ∀ x y : Bool, aexec gSwap [x, y] = [[y, x]] := by decide +kernel

theorem gNot_window : ∀ x : Bool, aexec gNot [x] = [[!x]] := by decide

theorem gOr_window : ∀ x y : Bool, aexec gOr [x, y] = [[x || y]] := by decide

theorem gNand_fits : afits gNand 2 = true := by decide
theorem gXor_fits : afits gXor 2 = true := by decide
theorem gSwap_fits : afits gSwap 2 = true := by decide +kernel
theorem gNot_fits : afits gNot 1 = true := by decide
theorem gOr_fits : afits gOr 2 = true := by decide

theorem gNand_alen : alen gNand 2 = 1 := by decide
theorem gXor_alen : alen gXor 2 = 1 := by decide
theorem gSwap_alen : alen gSwap 2 = 2 := by decide +kernel
theorem gNot_alen : alen gNot 1 = 1 := by decide
theorem gOr_alen : alen gOr 2 = 1 := by decide

/-- The NAND gate acts on two adjacent letters anywhere in a string. -/
theorem aexec_gNand (u : List Bool) (x y : Bool) (r : List Bool) :
    aexec (ashift u.length gNand) (u ++ x :: y :: r) = [u ++ nandBit x y :: r] := by
  have := aexec_window gNand u [x, y] r gNand_fits
  simpa [gNand_window, List.append_assoc] using this

/-- The exchange gate acts on two adjacent letters anywhere in a string. -/
theorem aexec_gSwap (u : List Bool) (x y : Bool) (r : List Bool) :
    aexec (ashift u.length gSwap) (u ++ x :: y :: r) = [u ++ y :: x :: r] := by
  have := aexec_window gSwap u [x, y] r gSwap_fits
  simpa [gSwap_window, List.append_assoc] using this

/-- The negation gate acts on a letter anywhere in a string. -/
theorem aexec_gNot (u : List Bool) (x : Bool) (r : List Bool) :
    aexec (ashift u.length gNot) (u ++ x :: r) = [u ++ (!x) :: r] := by
  have := aexec_window gNot u [x] r gNot_fits
  simpa [gNot_window, List.append_assoc] using this

end Tiling
