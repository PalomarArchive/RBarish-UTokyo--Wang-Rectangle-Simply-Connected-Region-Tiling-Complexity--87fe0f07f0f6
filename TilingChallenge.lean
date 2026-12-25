module

public import Init

/-!
# Tiling simply connected regions with Wang tiles and with rectangles: the statements

The theorems at the end state that the feasibility problem of prefix-to-suffix rewriting
programs is NP-complete; that the tiling problems for a fixed finite set of rectangles and for
a fixed finite set of Wang tiles, on simply connected regions given cell by cell, are in NP;
that the tiling problem for the three rectangles `97 × 3`, `98 × 2938` and `122 × 148` is
NP-complete; that the tiling problem for the five Wang tiles `0000`, `0010`, `1110`, `1011` and
`0101` is NP-complete, also if the frames are restricted to the colors `0` and `1`; that the
tiling problem is in P for every set of at most two rectangles, for every set of at most four
Wang tiles, and for every set of Wang tiles that show one color on one side; and that, unless
P = NP, three rectangles, five Wang tiles and two colors are the least numbers for which the
tiling problem is NP-complete.

* Machines, polynomial time, P, NP and NP-completeness are those of the Cook–Levin development
  on which the proofs build: deterministic single-tape Turing machines over
  {blank, 0, 1, separator}, polynomial bounds `c * (n + 1) ^ k`, P by machines that halt,
  accepting or rejecting, within a polynomial number of steps on every input and accept exactly
  the words of the language, NP by verifiers and polynomially bounded certificates, and
  polynomial-time many-one reductions. The namespace `Complexity`
  below repeats these definitions word for word.
* A region is a nonempty finite set of cells of the square grid such that the set and its
  complement are connected. The input word describes a region by a bitmap, and for Wang
  tiles also the colors of the frame; a word that does not describe a region, or a frame, is
  not in the language.
* Only Lean core is imported. The definitions of the namespace `Tiling` below are those of the
  library, word for word; `TilingSolution.lean` proves the theorems without importing this file.
-/

@[expose] public section

namespace Complexity

/-- Tape symbols: the blank, the two bits, and a separator `sep` (a work symbol). -/
inductive Symbol where
  | blank | bit (value : Bool) | sep

/-- A head movement: one cell left, none, or one cell right. -/
inductive Move where
  | left | stay | right

/-- A two-way infinite tape: `right` is the scanned cell and the cells to its right,
`left` the cells to its left, nearest first; all other cells are blank. -/
structure Tape where
  left : List Symbol
  right : List Symbol

namespace Tape

/-- The scanned symbol (blank beyond the stored cells). -/
def read (t : Tape) : Symbol := t.right.headD .blank

/-- Overwrite the scanned cell with `a`. -/
def write (a : Symbol) (t : Tape) : Tape :=
  { t with right := a :: t.right.drop 1 }

/-- Move the head by `d`, storing a blank cell when it moves past the stored cells. -/
def move (d : Move) (t : Tape) : Tape :=
  match d with
  | .stay => t
  | .left =>
    match t.left with
    | [] => ⟨[], .blank :: t.right⟩
    | a :: rest => ⟨rest, a :: t.right⟩
  | .right =>
    match t.right with
    | [] => ⟨.blank :: t.left, []⟩
    | a :: rest => ⟨a :: t.left, rest⟩

/-- The tape holding `input` as bits, head on its first cell, blank elsewhere. -/
def ofInput (input : List Bool) : Tape := ⟨[], input.map Symbol.bit⟩

/-- The longest prefix of a symbol list made of bits, as a binary word. -/
def bits : List Symbol → List Bool
  | .bit b :: rest => b :: bits rest
  | _ => []

/-- The output: the bits from the head rightward, up to the first non-bit cell. -/
def output (t : Tape) : List Bool := bits t.right

end Tape

/-- An instruction: `halt b` (`true` accepts), or write, move, and enter state `next`. -/
inductive Instruction (states : Nat) where
  | halt (decision : Bool)
  | step (write : Symbol) (move : Move) (next : Fin states)

/-- A deterministic single-tape Turing machine: control states `Fin (states + 1)`,
a start state, and an instruction for every control state and scanned symbol. -/
structure Machine where
  states : Nat
  start : Fin (states + 1)
  code : Fin (states + 1) → Symbol → Instruction (states + 1)

/-- A configuration of `M`: control state and tape (with head). -/
structure Config (M : Machine) where
  state : Fin (M.states + 1)
  tape : Tape

/-- The initial configuration on `input`: start state, input tape (`Tape.ofInput`). -/
def initial (M : Machine) (input : List Bool) : Config M :=
  ⟨M.start, Tape.ofInput input⟩

/-- One step from `c`: `.inl (b, tape)` on `halt b`, else the next configuration. -/
def step (M : Machine) (c : Config M) : (Bool × Tape) ⊕ Config M :=
  match M.code c.state c.tape.read with
  | .halt b => .inl (b, c.tape)
  | .step a d q => .inr ⟨q, (c.tape.write a).move d⟩

/-- `run M fuel c` executes at most `fuel` steps from `c`. It is `some (b, t)` if
the machine executes `halt b` within these steps (halting counts as a step),
`t` being the final tape, and `none` if it has not halted after `fuel` steps. -/
def run (M : Machine) : Nat → Config M → Option (Bool × Tape)
  | 0, _ => none
  | fuel + 1, c =>
    match M.code c.state c.tape.read with
    | .halt b => some (b, c.tape)
    | .step a d q => run M fuel ⟨q, (c.tape.write a).move d⟩

/-- `run` from the initial configuration on `input`. -/
def runInput (M : Machine) (fuel : Nat) (input : List Bool) :
    Option (Bool × Tape) := run M fuel (initial M input)

/-- Binary words. -/
abbrev Word := List Bool
/-- A language (decision problem): a set of binary words. -/
abbrev Language := Word → Prop

/-- The bound `c * (n + 1) ^ k`. Every polynomial in `n` with natural coefficients
is at most such a bound, so these bounds express polynomial time and length.
`Nat.pow` is written out so that this term is the same when Mathlib is imported. -/
def powerBound (coefficient exponent inputSize : Nat) : Nat :=
  coefficient * Nat.pow (inputSize + 1) exponent

/-- The pair `(x, y)` as one word, `|x|` ones, a zero, `x`, `y`: how NP verifiers get input. -/
def pairWords (x y : Word) : Word :=
  List.replicate x.length true ++ false :: (x ++ y)

/-- `M` accepts `input`: its run on `input` halts with decision `true`. -/
def Accepts (M : Machine) (input : Word) : Prop :=
  ∃ time tape, runInput M time input = some (true, tape)

/-- `M` halts, accepting or rejecting, within `c * (n + 1) ^ k` steps on every input. -/
def PolynomialTimeMachine (M : Machine) : Prop :=
  ∃ coefficient exponent, ∀ input : Word,
    ∃ time decision tape,
      time ≤ powerBound coefficient exponent input.length ∧
      runInput M time input = some (decision, tape)

/-- Deterministic polynomial-time decision of a binary-word language. -/
def InP (L : Language) : Prop :=
  ∃ M : Machine, PolynomialTimeMachine M ∧
    ∀ input, L input ↔ Accepts M input

/-- `f` is computable in polynomial time: one machine, on every input `x` of
length `n`, halts with decision `true` within `c * (n + 1) ^ k` steps, with
`f x` as the output (`Tape.output`) of its final tape. -/
def PolyTime (f : Word → Word) : Prop :=
  ∃ M : Machine, ∃ coefficient exponent, ∀ input : Word,
    ∃ time tape,
      time ≤ powerBound coefficient exponent input.length ∧
      runInput M time input = some (true, tape) ∧
      tape.output = f input

/-- NP, in its certificate (verifier) form: some polynomial-time machine `M` and
bound `p n = c * (n + 1) ^ k` satisfy, for every word `x`: `x ∈ L` iff `M`
accepts `pairWords x w` for some certificate `w` with `|w| ≤ p |x|`. -/
def InNP (L : Language) : Prop :=
  ∃ M : Machine, ∃ coefficient exponent,
    PolynomialTimeMachine M ∧
    ∀ input, L input ↔
      ∃ witness : Word,
        witness.length ≤ powerBound coefficient exponent input.length ∧
        Accepts M (pairWords input witness)

/-- Karp reducibility: a polynomial-time `f` with `x ∈ A ↔ f x ∈ B` for every word `x`. -/
def PolyRed (A B : Language) : Prop :=
  ∃ f : Word → Word, PolyTime f ∧ ∀ input, A input ↔ B (f input)

/-- `L` is NP-hard: every language in NP reduces to `L`. -/
def NPHard (L : Language) : Prop :=
  ∀ A : Language, InNP A → PolyRed A L

/-- `L` is NP-complete: `L` is in NP and is NP-hard. -/
def NPComplete (L : Language) : Prop :=
  InNP L ∧ NPHard L

end Complexity

namespace Tiling

/-- A step of a prefix-to-suffix rewriting program. In the rules below, `s` stands for the
rest of the string and `x` for either bit.

* `append`: `s → s0` or `s → s1`; a bit of free value is added at the right end.
* `rotate`: `xs → sx`; the leftmost bit moves to the right end.
* `duplicate`: `xs → sxx`; the leftmost bit moves to the right end, twice.
* `matchDelete long bit`: `gs → s` for a prefix `g` of length 2 (`long = false`) or 3
  (`long = true`) in which at least one letter equals `bit`; the prefix is deleted. -/
inductive Step where
  | append
  | rotate
  | duplicate
  | matchDelete (long : Bool) (bit : Bool)

/-- `Rule σ s t`: the step `σ` can turn the string `s` into the string `t`. -/
inductive Rule : Step → List Bool → List Bool → Prop where
  | append (s : List Bool) (x : Bool) : Rule .append s (s ++ [x])
  | rotate (x : Bool) (s : List Bool) : Rule .rotate (x :: s) (s ++ [x])
  | duplicate (x : Bool) (s : List Bool) : Rule .duplicate (x :: s) (s ++ [x, x])
  | matchTwo (b g₁ g₂ : Bool) (s : List Bool) (h : g₁ = b ∨ g₂ = b) :
      Rule (.matchDelete false b) (g₁ :: g₂ :: s) s
  | matchThree (b g₁ g₂ g₃ : Bool) (s : List Bool) (h : g₁ = b ∨ g₂ = b ∨ g₃ = b) :
      Rule (.matchDelete true b) (g₁ :: g₂ :: g₃ :: s) s

/-- `Runs P s t`: the steps of the program `P` can be carried out once each, in order,
starting with the string `s` and ending with the string `t`. -/
inductive Runs : List Step → List Bool → List Bool → Prop where
  | nil (s : List Bool) : Runs [] s s
  | cons {σ : Step} {P : List Step} {s u t : List Bool}
      (first : Rule σ s u) (rest : Runs P u t) : Runs (σ :: P) s t

/-- A program is feasible: starting with the empty string, all its steps can be carried out,
and the last string has length exactly one. -/
def Feasible (P : List Step) : Prop :=
  ∃ x : Bool, Runs P [] [x]

/-- The three-bit code of a step. -/
def Step.code : Step → List Bool
  | .append => [false, false, false]
  | .rotate => [false, false, true]
  | .duplicate => [false, true, false]
  | .matchDelete long bit => [true, long, bit]

/-- The code of a program: the codes of its steps, one after the other. -/
def encodeProgram (P : List Step) : List Bool :=
  P.flatMap Step.code

/-- The feasibility problem of prefix-to-suffix rewriting programs: the words `encodeProgram P`
with `P` feasible (no other word belongs to the language). -/
def RewritingFeasibility (input : List Bool) : Prop :=
  ∃ P, encodeProgram P = input ∧ Feasible P

end Tiling

namespace Tiling

/-- A cell of the square grid. The cell `(x, y)` is the unit square `[x, x + 1] × [y, y + 1]`;
`x` increases to the east and `y` increases to the south. -/
abbrev Cell := Int × Int

/-- Two cells are adjacent: they share a side. -/
def Adjacent (c d : Cell) : Prop :=
  (c.1 = d.1 ∧ (c.2 + 1 = d.2 ∨ d.2 + 1 = c.2)) ∨ (c.2 = d.2 ∧ (c.1 + 1 = d.1 ∨ d.1 + 1 = c.1))

/-- `Joined S c d`: the cell `d` is reached from the cell `c` by a sequence of cells in which
consecutive cells are adjacent and every cell after `c` belongs to `S`. -/
inductive Joined (S : Cell → Prop) : Cell → Cell → Prop where
  | refl (c : Cell) : Joined S c c
  | step {c d e : Cell} (path : Joined S c d) (adjacent : Adjacent d e) (mem : S e) : Joined S c e

/-- A set of cells is connected: any two of its cells are joined by a sequence of cells of the
set in which consecutive cells are adjacent. -/
def Connected (S : Cell → Prop) : Prop :=
  ∀ c d, S c → S d → Joined S c d

/-- A region: a nonempty finite set of cells such that both the set and its complement in the
grid are connected (a finite simply connected region). -/
def IsRegion (S : Cell → Prop) : Prop :=
  (∃ c, S c) ∧ (∃ cells : List Cell, ∀ c, S c → c ∈ cells) ∧
    Connected S ∧ Connected (fun c => ¬ S c)

/-- The pairing `(a + b)² + a` of two natural numbers, which is injective. -/
def pair (a b : Nat) : Nat := (a + b) * (a + b) + a

/-- The set of cells that a binary word describes: the cell `(x, y)` with `x, y ≥ 1` belongs
to the set if and only if the bit of the word at the position `2 ((x + y)² + x)` is `1`. Bits
beyond the end of the word count as `0`. -/
def wordCells (u : List Bool) (c : Cell) : Prop :=
  1 ≤ c.1 ∧ 1 ≤ c.2 ∧ u[2 * pair c.1.toNat c.2.toNat]? = some true

end Tiling

namespace Tiling

/-- The cell `c` lies in the rectangle of width `w` and height `h` whose north-west cell is
`p`: the rectangle consists of the cells `(p.1 + i, p.2 + j)` with `0 ≤ i < w`, `0 ≤ j < h`. -/
def InRect (w h : Nat) (p c : Cell) : Prop :=
  p.1 ≤ c.1 ∧ c.1 < p.1 + w ∧ p.2 ≤ c.2 ∧ c.2 < p.2 + h

/-- A tiling of the set `S` by rectangles with sizes in `sizes`: a list of placed rectangles
`(w, h, p)`, with width `w`, height `h` and north-west cell `p`, that have sizes in `sizes`,
are pairwise disjoint, and whose union is `S`. -/
def IsRectTiling (sizes : List (Nat × Nat)) (S : Cell → Prop)
    (placed : List (Nat × Nat × Cell)) : Prop :=
  (∀ t, t ∈ placed → (t.1, t.2.1) ∈ sizes) ∧
  placed.Pairwise (fun t t' => ∀ c, ¬ (InRect t.1 t.2.1 t.2.2 c ∧ InRect t'.1 t'.2.1 t'.2.2 c)) ∧
  ∀ c, S c ↔ ∃ t, t ∈ placed ∧ InRect t.1 t.2.1 t.2.2 c

/-- The tiling problem for a fixed set of rectangles: the words that describe a region which
has a tiling by rectangles with sizes in `sizes`. A word that does not describe a region is
not in the language. -/
def RectTiling (sizes : List (Nat × Nat)) (u : List Bool) : Prop :=
  IsRegion (wordCells u) ∧ ∃ placed, IsRectTiling sizes (wordCells u) placed

/-- The three rectangles `97 × 3`, `98 × 2938` and `122 × 148` (width × height). -/
def threeRectangles : List (Nat × Nat) := [(97, 3), (98, 2938), (122, 148)]

end Tiling

namespace Tiling

/-- The four sides of a cell. -/
inductive Side where
  | north | east | south | west

/-- The opposite side. -/
def Side.opposite : Side → Side
  | .north => .south
  | .east => .west
  | .south => .north
  | .west => .east

/-- The number of a side: north 0, east 1, south 2, west 3. -/
def Side.index : Side → Nat
  | .north => 0
  | .east => 1
  | .south => 2
  | .west => 3

/-- The cell on the other side of the side `d` of the cell `c` (recall that `y` increases to
the south). -/
def neighbor (c : Cell) : Side → Cell
  | .north => (c.1, c.2 - 1)
  | .east => (c.1 + 1, c.2)
  | .south => (c.1, c.2 + 1)
  | .west => (c.1 - 1, c.2)

/-- A Wang tile: a unit square with a color on each side. Colors are natural numbers. A tile
is written as the word of its colors on the north, east, south and west side. -/
structure WangTile where
  north : Nat
  east : Nat
  south : Nat
  west : Nat

/-- The color of a tile on a side. -/
def WangTile.color (t : WangTile) : Side → Nat
  | .north => t.north
  | .east => t.east
  | .south => t.south
  | .west => t.west

/-- A tiling of the set `S` with the frame `frame` by the tiles of `T`: every cell of `S`
receives a tile of `T`; two tiles on adjacent cells have the same color on their common side;
and on every boundary edge (a side of a cell of `S` whose other cell is not in `S`) the tile
has the color that the frame prescribes. -/
def IsWangTiling (T : List WangTile) (S : Cell → Prop) (frame : Cell → Side → Nat)
    (tile : Cell → WangTile) : Prop :=
  ∀ c, S c → tile c ∈ T ∧ ∀ d : Side,
    (S (neighbor c d) → (tile c).color d = (tile (neighbor c d)).color d.opposite) ∧
    (¬ S (neighbor c d) → (tile c).color d = frame c d)

/-- The marks of a word for the frame: the triple of the cell `(x, y)`, the side `d` and the
color `k` is marked if the bit of the word at the odd position
`2 * pair (pair x y) (pair d.index k) + 1` is `1`. -/
def wordMarks (u : List Bool) (c : Cell) (d : Side) (k : Nat) : Prop :=
  u[2 * pair (pair c.1.toNat c.2.toNat) (pair d.index k) + 1]? = some true

/-- `frame` is the frame that the word `u` describes on the set `S`: on every boundary edge
of `S` the word marks the color of the frame and no other color. -/
def IsFrameOf (u : List Bool) (S : Cell → Prop) (frame : Cell → Side → Nat) : Prop :=
  ∀ c d, S c → ¬ S (neighbor c d) → ∀ k, wordMarks u c d k ↔ k = frame c d

/-- The tiling problem for a fixed set of Wang tiles: the words that describe a region and a
frame of it such that the framed region has a tiling by the tiles of `T`. A word that does
not describe a region, or that does not mark exactly one color on every boundary edge, is not
in the language. -/
def WangTiling (T : List WangTile) (u : List Bool) : Prop :=
  IsRegion (wordCells u) ∧ ∃ frame, IsFrameOf u (wordCells u) frame ∧
    ∃ tile, IsWangTiling T (wordCells u) frame tile

/-- The word marks only the colors `0` and `1`, so that a frame that it describes has at most
two colors. -/
def BinaryFrame (u : List Bool) : Prop :=
  ∀ c d k, wordMarks u c d k → k ≤ 1

/-- The tiling problem for a fixed set of Wang tiles and frames with the colors `0` and `1`:
the words of `WangTiling T` that mark only these two colors. -/
def WangTilingBinary (T : List WangTile) (u : List Bool) : Prop :=
  BinaryFrame u ∧ WangTiling T u

/-- The five Wang tiles `0000`, `0010`, `1110`, `1011` and `0101`, written with their colors
on the north, east, south and west side. -/
def fiveTiles : List WangTile :=
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨1, 1, 1, 0⟩, ⟨1, 0, 1, 1⟩, ⟨0, 1, 0, 1⟩]

end Tiling

namespace Tiling

open Complexity

/-- `P = NP`: every language in NP is in P. -/
def PEqualsNP : Prop := ∀ L : Language, InNP L → InP L

/-- The set of Wang tiles `T` uses exactly `k` colors. -/
def UsesColors (T : List WangTile) (k : Nat) : Prop :=
  ∃ cs : List Nat, cs.Nodup ∧ cs.length = k ∧ ∀ c, c ∈ cs ↔ ∃ t ∈ T, ∃ d : Side, t.color d = c

/-- `k` is least possible for the number of rectangles: some set of `k` rectangles gives an
NP-complete tiling problem, and every set of fewer rectangles gives a problem that is in P and
not NP-complete. -/
def LeastRectangles (k : Nat) : Prop :=
  (∃ sizes : List (Nat × Nat), sizes.Nodup ∧ sizes.length = k ∧
      (∀ s ∈ sizes, 0 < s.1 ∧ 0 < s.2) ∧ NPComplete (RectTiling sizes)) ∧
    ∀ sizes : List (Nat × Nat), sizes.length < k →
      InP (RectTiling sizes) ∧ ¬ NPComplete (RectTiling sizes)

/-- `k` is least possible for the number of Wang tiles. -/
def LeastWangTiles (k : Nat) : Prop :=
  (∃ T : List WangTile, T.Nodup ∧ T.length = k ∧ NPComplete (WangTiling T)) ∧
    ∀ T : List WangTile, T.length < k → InP (WangTiling T) ∧ ¬ NPComplete (WangTiling T)

/-- `k` is least possible for the number of colors of Wang tiles. -/
def LeastColors (k : Nat) : Prop :=
  (∃ T : List WangTile, UsesColors T k ∧ NPComplete (WangTiling T)) ∧
    ∀ (T : List WangTile) (j : Nat), UsesColors T j → j < k →
      InP (WangTiling T) ∧ ¬ NPComplete (WangTiling T)

end Tiling

namespace Tiling

open Complexity

/-- **The feasibility problem of prefix-to-suffix rewriting programs is NP-complete.** -/
theorem rewritingFeasibility_np_complete : NPComplete RewritingFeasibility := by sorry

/-- **For every finite set of rectangles, the tiling problem for regions is in NP.** -/
theorem rectTiling_inNP (sizes : List (Nat × Nat)) : InNP (RectTiling sizes) := by sorry

/-- **For every finite set of Wang tiles, the tiling problem for framed regions is in NP.** -/
theorem wangTiling_inNP (T : List WangTile) : InNP (WangTiling T) := by sorry

/-- The tiling problem for the three rectangles `97 × 3`, `98 × 2938` and `122 × 148` is in
NP. -/
theorem threeRectangles_inNP : InNP (RectTiling threeRectangles) := by sorry

/-- **The tiling problem for the three rectangles `97 × 3`, `98 × 2938` and `122 × 148` is
NP-complete.** -/
theorem threeRectangles_np_complete : NPComplete (RectTiling threeRectangles) := by sorry

/-- **The tiling problem for the five Wang tiles `0000`, `0010`, `1110`, `1011` and `0101` is
NP-complete.** -/
theorem fiveTiles_np_complete : NPComplete (WangTiling fiveTiles) := by sorry

/-- **The tiling problem for the five Wang tiles is NP-complete for frames with the colors
`0` and `1`.** -/
theorem fiveTiles_binary_np_complete : NPComplete (WangTilingBinary fiveTiles) := by sorry

/-- **For every set of at most two rectangles, the tiling problem for regions is in P.** -/
theorem rectTiling_inP_of_length_le_two (sizes : List (Nat × Nat)) (h : sizes.length ≤ 2) :
    InP (RectTiling sizes) := by sorry

/-- **For every set of at most four Wang tiles, the tiling problem for framed regions is in
P.** -/
theorem wangTiling_inP_of_length_le_four (T : List WangTile) (hT : T.length ≤ 4) :
    InP (WangTiling T) := by sorry

/-- **If all tiles of a set of Wang tiles show the same color on one side, the tiling problem
for framed regions is in P.** -/
theorem wangTiling_inP_of_constant_side (T : List WangTile) (d : Side) (k : Nat)
    (h : ∀ t ∈ T, t.color d = k) : InP (WangTiling T) := by sorry

/-- **The thresholds are sharp.** Unless P = NP, three rectangles, five Wang tiles and two
colors are the least numbers for which the tiling problem is NP-complete; and if P ≠ NP, every
set of Wang tiles with an NP-hard tiling problem shows two different colors on each of the four
sides. -/
theorem leastPossible :
    ((¬ PEqualsNP ↔ LeastRectangles 3) ∧ (¬ PEqualsNP ↔ LeastWangTiles 5) ∧
      (¬ PEqualsNP ↔ LeastColors 2)) ∧
    (¬ PEqualsNP → ∀ T : List WangTile, NPHard (WangTiling T) →
      ∀ d : Side, ∃ t ∈ T, ∃ t' ∈ T, t.color d ≠ t'.color d) := by sorry

end Tiling
