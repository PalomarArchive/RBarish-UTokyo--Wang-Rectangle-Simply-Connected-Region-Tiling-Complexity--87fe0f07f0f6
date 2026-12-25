module

public import Tiling.Wang4.Palette
import Lean.Elab.Tactic.Omega

/-!
# The classes of binary palettes: the data and its verification by evaluation

This file contains the data of the classification of the binary palettes of four tiles under
the group of order 32, and the finite facts about this data that are verified by evaluation
in the kernel:

* the 32 tables of the group, written out (`tablesLit`, `tables_eq`); they are pairwise
  different, contain the identity, and are closed under composition and under inverses;
* a list of 101 palettes (`classReps`), each of which is the least palette of its class
  (`classReps_least`), split into 42 palettes with a separating corner (`cornerReps`), 32
  palettes without a separating corner but with a functional side (`functionalReps`), and 27
  palettes with neither (`remainingPalettes`);
* every palette is the image of one of these 101 palettes under a table of the group
  (`cover_check`): the keys of all images are collected in one number, used as a set of bits,
  and the bit of every palette is tested.

The 27 remaining palettes are listed by the method that solves their tiling problem: ten
palettes whose tiles are the satisfying assignments of a formula in 2-CNF, ten palettes whose
rows or columns of tiles show few words on one side, and seven palettes that are treated one
by one.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling

/-! ## The tables of the group -/

/-- The 32 tables of the group, written out: the entry `k` of a table is the code of the image
of the tile with the code `k`. -/
def tablesLit : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
   [5, 4, 7, 6, 1, 0, 3, 2, 13, 12, 15, 14, 9, 8, 11, 10],
   [10, 11, 8, 9, 14, 15, 12, 13, 2, 3, 0, 1, 6, 7, 4, 5],
   [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
   [0, 1, 8, 9, 4, 5, 12, 13, 2, 3, 10, 11, 6, 7, 14, 15],
   [5, 4, 13, 12, 1, 0, 9, 8, 7, 6, 15, 14, 3, 2, 11, 10],
   [10, 11, 2, 3, 14, 15, 6, 7, 8, 9, 0, 1, 12, 13, 4, 5],
   [15, 14, 7, 6, 11, 10, 3, 2, 13, 12, 5, 4, 9, 8, 1, 0],
   [0, 4, 2, 6, 1, 5, 3, 7, 8, 12, 10, 14, 9, 13, 11, 15],
   [5, 1, 7, 3, 4, 0, 6, 2, 13, 9, 15, 11, 12, 8, 14, 10],
   [10, 14, 8, 12, 11, 15, 9, 13, 2, 6, 0, 4, 3, 7, 1, 5],
   [15, 11, 13, 9, 14, 10, 12, 8, 7, 3, 5, 1, 6, 2, 4, 0],
   [0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15],
   [5, 1, 13, 9, 4, 0, 12, 8, 7, 3, 15, 11, 6, 2, 14, 10],
   [10, 14, 2, 6, 11, 15, 3, 7, 8, 12, 0, 4, 9, 13, 1, 5],
   [15, 11, 7, 3, 14, 10, 6, 2, 13, 9, 5, 1, 12, 8, 4, 0],
   [0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15],
   [5, 13, 1, 9, 7, 15, 3, 11, 4, 12, 0, 8, 6, 14, 2, 10],
   [10, 2, 14, 6, 8, 0, 12, 4, 11, 3, 15, 7, 9, 1, 13, 5],
   [15, 7, 11, 3, 13, 5, 9, 1, 14, 6, 10, 2, 12, 4, 8, 0],
   [0, 2, 4, 6, 8, 10, 12, 14, 1, 3, 5, 7, 9, 11, 13, 15],
   [5, 7, 1, 3, 13, 15, 9, 11, 4, 6, 0, 2, 12, 14, 8, 10],
   [10, 8, 14, 12, 2, 0, 6, 4, 11, 9, 15, 13, 3, 1, 7, 5],
   [15, 13, 11, 9, 7, 5, 3, 1, 14, 12, 10, 8, 6, 4, 2, 0],
   [0, 8, 1, 9, 2, 10, 3, 11, 4, 12, 5, 13, 6, 14, 7, 15],
   [5, 13, 4, 12, 7, 15, 6, 14, 1, 9, 0, 8, 3, 11, 2, 10],
   [10, 2, 11, 3, 8, 0, 9, 1, 14, 6, 15, 7, 12, 4, 13, 5],
   [15, 7, 14, 6, 13, 5, 12, 4, 11, 3, 10, 2, 9, 1, 8, 0],
   [0, 2, 1, 3, 8, 10, 9, 11, 4, 6, 5, 7, 12, 14, 13, 15],
   [5, 7, 4, 6, 13, 15, 12, 14, 1, 3, 0, 2, 9, 11, 8, 10],
   [10, 8, 11, 9, 2, 0, 3, 1, 14, 12, 15, 13, 6, 4, 7, 5],
   [15, 13, 14, 12, 7, 5, 6, 4, 11, 9, 10, 8, 3, 1, 2, 0]]

set_option maxRecDepth 100000 in
/-- The tables of the group elements are the tables that are written out. -/
theorem tables_eq : tables = tablesLit := by decide +kernel

theorem length_tablesLit : tablesLit.length = 32 := by decide

set_option maxRecDepth 100000 in
/-- The 32 tables are pairwise different: the group acts faithfully on the binary tiles. -/
theorem nodup_tablesLit : tablesLit.Nodup := by decide +kernel

theorem idTable_mem_tablesLit : idTable ∈ tablesLit := by decide

set_option maxRecDepth 100000 in
/-- The tables are closed under composition. -/
theorem tablesLit_closed : ∀ τ ∈ tablesLit, ∀ σ ∈ tablesLit, compTable τ σ ∈ tablesLit := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Every table has an inverse among the tables. -/
theorem tablesLit_inv : ∀ τ ∈ tablesLit, ∃ σ ∈ tablesLit, compTable σ τ = idTable := by
  decide +kernel

/-! ## The representatives of the classes -/

/-- The least palettes of the 42 classes in which some corner separates the tiles. -/
def cornerReps : List (List Nat) :=
  [[0, 1, 2, 3], [0, 1, 2, 7], [0, 1, 2, 15], [0, 1, 3, 6], [0, 1, 3, 10], [0, 1, 3, 14],
   [0, 1, 6, 7], [0, 1, 6, 11], [0, 1, 6, 15], [0, 1, 7, 10], [0, 1, 7, 14], [0, 1, 10, 11],
   [0, 1, 10, 15], [0, 1, 11, 14], [0, 1, 14, 15], [0, 3, 5, 6], [0, 3, 5, 10], [0, 3, 5, 14],
   [0, 3, 6, 9], [0, 3, 6, 13], [0, 3, 7, 12], [0, 3, 7, 13], [0, 3, 12, 15], [0, 3, 13, 14],
   [0, 5, 10, 15], [0, 5, 11, 14], [0, 7, 11, 13], [1, 2, 3, 4], [1, 2, 3, 12], [1, 2, 4, 7],
   [1, 2, 4, 11], [1, 2, 6, 12], [1, 2, 6, 13], [1, 2, 7, 12], [1, 2, 13, 14], [1, 3, 4, 6],
   [1, 3, 4, 14], [1, 3, 6, 12], [1, 3, 12, 14], [1, 4, 11, 14], [1, 6, 11, 12], [3, 6, 9, 12]]

/-- The least palettes of the 32 classes in which no corner separates the tiles and some side
is functional. -/
def functionalReps : List (List Nat) :=
  [[0, 1, 2, 4], [0, 1, 2, 5], [0, 1, 2, 6], [0, 1, 3, 4], [0, 1, 3, 5], [0, 1, 3, 7],
   [0, 1, 3, 9], [0, 1, 3, 11], [0, 1, 4, 5], [0, 1, 4, 7], [0, 1, 4, 10], [0, 1, 4, 11],
   [0, 1, 4, 15], [0, 1, 5, 6], [0, 1, 5, 10], [0, 1, 5, 11], [0, 1, 5, 14], [0, 1, 10, 14],
   [0, 1, 11, 15], [0, 3, 6, 7], [1, 2, 3, 6], [1, 2, 3, 7], [1, 2, 6, 7], [1, 3, 4, 9],
   [1, 3, 4, 11], [1, 3, 4, 12], [1, 3, 6, 9], [1, 3, 6, 11], [1, 3, 6, 14], [1, 3, 9, 11],
   [1, 3, 9, 14], [1, 3, 11, 12]]

/-- The ten palettes whose tiles are the satisfying assignments of a formula in 2-CNF. -/
def twoCNFPalettes : List (List Nat) :=
  [[0, 1, 2, 12], [0, 1, 2, 13], [0, 1, 3, 12], [0, 1, 3, 13], [0, 1, 3, 15], [0, 1, 6, 14],
   [0, 1, 7, 15], [0, 3, 7, 11], [1, 2, 3, 13], [1, 2, 6, 9]]

/-- The four palettes in which the north sides of a row of tiles show at most one `1`. -/
def rowWordPalettes : List (List Nat) :=
  [[0, 1, 7, 11], [0, 3, 5, 9], [0, 3, 5, 11], [1, 2, 7, 11]]

/-- The three palettes in which the east sides of a column of tiles show at most one `1`. -/
def columnOnePalettes : List (List Nat) :=
  [[0, 1, 6, 10], [0, 3, 6, 11], [1, 2, 6, 11]]

/-- The three palettes in which the east sides of a column of tiles show a word of the form
`0 … 0 1 … 1`. -/
def columnStepPalettes : List (List Nat) :=
  [[0, 3, 6, 15], [0, 3, 7, 14], [1, 2, 7, 14]]

/-- The seven palettes that are treated one by one. -/
def specialPalettes : List (List Nat) :=
  [[0, 1, 6, 12], [0, 1, 6, 13], [1, 2, 4, 8], [0, 3, 5, 12], [1, 2, 4, 13], [0, 1, 7, 13],
   [1, 2, 4, 9]]

/-- The least palettes of the 27 classes in which no corner separates the tiles and no side is
functional. -/
def remainingPalettes : List (List Nat) :=
  twoCNFPalettes ++ rowWordPalettes ++ columnOnePalettes ++ columnStepPalettes ++ specialPalettes

/-- The least palettes of all 101 classes. -/
def classReps : List (List Nat) := cornerReps ++ functionalReps ++ remainingPalettes

theorem length_cornerReps : cornerReps.length = 42 := by decide

theorem length_functionalReps : functionalReps.length = 32 := by decide

theorem length_remainingPalettes : remainingPalettes.length = 27 := by decide

theorem length_classReps : classReps.length = 101 := by decide

set_option maxRecDepth 100000 in
/-- The 101 representatives are pairwise different. -/
theorem nodup_classReps : classReps.Nodup := by decide +kernel

set_option maxRecDepth 100000 in
/-- Every representative is a palette, and it is the least palette of its class: no table of
the group maps it to a palette with a smaller key. -/
theorem classReps_least : ∀ R ∈ classReps, IsPalette R ∧
    ∀ τ ∈ tablesLit, palKey R ≤ palKey (imgPal τ R) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- In each of the first 42 representatives some corner separates the tiles. -/
theorem cornerReps_spec : ∀ R ∈ cornerReps, HasSeparatingCorner (paletteTiles R) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- In each of the next 32 representatives no corner separates the tiles and some side is
functional. -/
theorem functionalReps_spec : ∀ R ∈ functionalReps,
    ¬ HasSeparatingCorner (paletteTiles R) ∧ HasFunctionalSide (paletteTiles R) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- In each of the last 27 representatives no corner separates the tiles and no side is
functional. -/
theorem remainingPalettes_spec : ∀ R ∈ remainingPalettes,
    ¬ HasSeparatingCorner (paletteTiles R) ∧ ¬ HasFunctionalSide (paletteTiles R) := by
  decide +kernel

/-! ## All palettes are covered -/

set_option maxRecDepth 100000 in
/-- There are 1820 palettes. -/
theorem length_allPalettes : allPalettes.length = 1820 := by decide +kernel

/-- The keys of the images of the representatives under all tables of the group. -/
def orbitKeys : List Nat :=
  classReps.flatMap fun R => tablesLit.map fun τ => palKey (imgPal τ R)

/-- The set of the numbers of a list, as the number whose binary digits mark its members. -/
def bitSet (keys : List Nat) : Nat := keys.foldl (fun m k => m ||| 2 ^ k) 0

theorem testBit_foldl_or (keys : List Nat) (m j : Nat) :
    (keys.foldl (fun m k => m ||| 2 ^ k) m).testBit j = true ↔
      m.testBit j = true ∨ j ∈ keys := by
  induction keys generalizing m with
  | nil => simp
  | cons k keys ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h.symm)
      · exact Or.inr h

/-- A bit of the set of a list is set exactly if its position belongs to the list. -/
theorem testBit_bitSet (keys : List Nat) (j : Nat) :
    (bitSet keys).testBit j = true ↔ j ∈ keys := by
  unfold bitSet
  rw [testBit_foldl_or, Nat.zero_testBit]
  simp

set_option maxRecDepth 100000 in
/-- The key of every palette is the key of an image of a representative. -/
theorem cover_check :
    (allPalettes.all fun P => (bitSet orbitKeys).testBit (palKey P)) = true := by
  decide +kernel

end Tiling.Wang4
