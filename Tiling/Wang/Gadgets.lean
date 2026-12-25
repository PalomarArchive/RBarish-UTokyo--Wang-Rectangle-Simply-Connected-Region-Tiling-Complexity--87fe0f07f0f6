module

public import Tiling.Wang.Real
import Lean.Elab.Tactic.Omega

/-!
# The gadgets

A stored bit is a group of four wires, and a block is a stored bit between two groups of four
wires with the bit `0`. The gadgets act on words that consist of blocks: one gadget appends a
block with a stored bit of free value, one moves the block at the left end to the right end,
one moves it there as a pair of two copies, two further gadgets take the pair apart again, and
the match gadgets remove two or three blocks if some stored bit has a prescribed value.

This file defines the gadgets as lists of annotated operations and collects the facts about
them that are found by evaluation: the outputs of the three patches, the targets, the least
gains, and the efficient runs on a block followed by an unknown calm word.
-/

@[expose] public section

namespace Tiling

/-! ## Stored bits and blocks -/

/-- The four bits that store the bit `x`. -/
def sig (x : Bool) : List Bool :=
  if x then [false, false, false, true] else [false, true, false, false]

/-- The targets of a stored bit. -/
def tb4 : List Bool := [false, false, true, true]

/-- The nine bits that store two copies of the bit `x`. -/
def pi9 (x : Bool) : List Bool :=
  if x then [false, false, false, true, false, false, false, true, true]
  else [false, true, false, false, false, true, false, false, false]

/-- The targets of a stored pair. -/
def tp9 : List Bool := [false, false, true, true, false, false, true, true, true]

/-- The targets of the outputs of the patch that moves a stored bit. -/
def tm4 : List Bool := [false, false, true, false]

/-- The targets of the outputs of the patch that copies a stored bit. -/
def tc9 : List Bool := [false, false, true, true, false, false, true, true, false]

/-- The wires of a block with the stored bit `x`. -/
def blockW (x : Bool) : List Wire := sp4 ++ ((sig x).zip tb4 ++ sp4)

/-- The wires of a block with a stored pair of copies of `x`. -/
def pblockW (x : Bool) : List Wire := sp4 ++ ((pi9 x).zip tp9 ++ sp4)

/-! ## The gadgets -/

/-- The outputs of least cost of the patch that moves a stored bit. -/
def moveCands : List (List Bool) := [[false, true, false, true], [false, false, false, false]]

/-- The outputs of least cost of the patch that copies a stored bit. -/
def copyCands : List (List Bool) :=
  [[false, true, false, false, false, true, false, false, true],
    [false, false, false, true, false, false, false, true, false]]

/-- The gadget that appends a block with a stored bit of free value. -/
def gApp : List AOp := [.join sourcePatch tb4 [sig false, sig true], .elem (.keep sp4)]

/-- The common part of the gadgets that move a stored bit from the left end to the right
end. The stored bit at the left end is rewritten to its targets by two switches at a `0`, and
the output of the patch becomes the stored bit at the right end. -/
def gCore (C : List Op) (τ : List Bool) (cands : List (List Bool)) (mid : List Bool) :
    List AOp :=
  [.join C τ cands, .elem (.sw false), .elem (.endL [false]), .elem (.sw false),
    .elem (.endL mid), .elem (.endR false), .elem (.obs (true, true) (true, false)),
    .elem (.sw true), .elem (.endL [true]),
    .elem (.keep [(false, false), (false, false), (false, false)])]

/-- The gadget that moves the block at the left end to the right end. -/
def gRot : List AOp :=
  .elem (.endL [false, false, false, false]) ::
    (gCore movePatch tm4 moveCands [false, true] ++ [.elem (.endL [false, false, false, false])])

/-- The gadget that moves the block at the left end to the right end as a pair. -/
def gDup : List AOp :=
  .elem (.endL [false, false, false, false]) ::
    (gCore copyPatch tc9 copyCands [false, true] ++ [.elem (.endL [false, false, false, false])])

/-- The gadget that moves the first half of the pair at the left end to the right end. -/
def gRotFst : List AOp :=
  .elem (.endL [false, false, false, false]) :: gCore movePatch tm4 moveCands [false, true]

/-- The gadget that moves the second half of the pair at the left end to the right end. -/
def gRotSnd : List AOp :=
  gCore movePatch tm4 moveCands [false, true, true] ++
    [.elem (.endL [false, false, false, false])]

/-- The list of a match gadget for two blocks and the bit `1`. -/
def tauTwoOne : List XOp :=
  [.sw false, .endL [false], .flip (false, true), .sw false, .endL [false], .sw true,
    .endL [true], .endL [true]] ++ List.replicate 9 (.endL [false]) ++
  [.sw false, .endL [false], .sw true, .endL [true], .endL [true], .endL [true]]

/-- The list of a match gadget for two blocks and the bit `0`. -/
def tauTwoZero : List XOp :=
  [.sw false, .sw false, .endL [false], .endL [false], .endL [true], .flip (true, true),
    .sw true, .endL [true], .sw false] ++ List.replicate 10 (.endL [false]) ++
  [.endL [true], .sw true, .endL [true], .endL [true]]

/-- The list of a match gadget for three blocks and the bit `1`. -/
def tauThreeOne : List XOp :=
  [.sw false, .endL [false], .flip (false, true), .sw false, .endL [false], .sw true,
    .endL [true], .endL [true], .sw false] ++ List.replicate 9 (.endL [false]) ++
  [.flip (false, true), .sw false, .endL [false], .sw true, .endL [true], .endL [true]] ++
  List.replicate 9 (.endL [false]) ++
  [.sw false, .endL [false], .sw true, .endL [true], .endL [true], .endL [true],
    .endL [true]]

/-- The list of a match gadget for three blocks and the bit `0`. -/
def tauThreeZero : List XOp :=
  [.sw false, .sw false, .endL [false], .endL [false], .endL [true], .flip (true, true),
    .sw true, .endL [true], .sw false, .sw false] ++ List.replicate 10 (.endL [false]) ++
  [.endL [true], .flip (true, true), .sw true, .endL [true], .sw false] ++
  List.replicate 10 (.endL [false]) ++
  [.endL [true], .sw true, .endL [true], .endL [true], .endL [true]]

/-- The list of the match gadget for two (`long = false`) or three blocks and the bit `b`. -/
def tauMatch (long b : Bool) : List XOp :=
  match long, b with
  | false, false => tauTwoZero
  | false, true => tauTwoOne
  | true, false => tauThreeZero
  | true, true => tauThreeOne

/-- The number of wires of the piece that a match gadget cuts off. -/
def pieceLen (long : Bool) : Nat := if long then 28 else 16

/-- The match gadget: it removes two or three blocks, which is possible exactly if one of
their stored bits is `b`. -/
def gMatch (long b : Bool) : List AOp :=
  [.elem (.endL [false, false, false, false]), .cut (tauMatch long b) (pieceLen long)]

end Tiling
