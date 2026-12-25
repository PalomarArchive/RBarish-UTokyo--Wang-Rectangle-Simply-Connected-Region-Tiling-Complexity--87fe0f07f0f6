module

public import Tiling.Wang4.Criteria
import Lean.Elab.Tactic.Omega

/-!
# Finite instances: tools for algorithms on framed sets of cells

Tools that the algorithms for tiling problems share.

* A tiling is determined by the tiles on the cells of the set (`isWangTiling_congr_tile`), and
  for a set of cells given by a list the test whether a placement of tiles is a tiling is a
  computation (`checkTiling`, `checkTiling_iff`).
* Each side `d` has a coordinate that decreases by one when passing to the neighbor on the
  side `d`, that increases by one when passing to the neighbor on the opposite side, and that
  does not change when passing to the neighbors on the two other sides (`sideCoord`).
* The *rank* of a cell in a list of cells with respect to a height function is the number of
  cells of the list with a smaller height (`rankIn`). It is smaller than the length of the
  list, and it increases with the height. Algorithms that proceed in rounds settle the cell of
  rank `r` in the round `r + 1`, and hence finish after as many rounds as there are cells.
* A partial function on the cells of a list is stored as a table (`tabulate`), and looking up
  a cell in the table returns the value of the function (`tableFun`, `tableFun_tabulate`). In
  this way every round of an algorithm computes one table from the table of the previous
  round.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling

/-! ## Tilings and their test -/

/-- A tiling is determined by the tiles on the cells of the set: a placement that agrees with
a tiling on the set is a tiling. -/
theorem isWangTiling_congr_tile {T : List WangTile} {S : Cell → Prop}
    {frame : Cell → Side → Nat} {tile tile' : Cell → WangTile}
    (h : ∀ c, S c → tile c = tile' c) (ht : IsWangTiling T S frame tile) :
    IsWangTiling T S frame tile' := by
  intro c hc
  obtain ⟨hmem, hsides⟩ := ht c hc
  rw [← h c hc]
  refine ⟨hmem, fun d => ⟨fun hn => ?_, (hsides d).2⟩⟩
  rw [← h _ hn]
  exact (hsides d).1 hn

/-- A tiling depends only on the colors of the frame on the boundary edges. -/
theorem isWangTiling_congr_frame {T : List WangTile} {S : Cell → Prop}
    {frame frame' : Cell → Side → Nat} {tile : Cell → WangTile}
    (h : ∀ c d, S c → ¬ S (neighbor c d) → frame c d = frame' c d)
    (ht : IsWangTiling T S frame tile) : IsWangTiling T S frame' tile := by
  intro c hc
  obtain ⟨hmem, hsides⟩ := ht c hc
  refine ⟨hmem, fun d => ⟨(hsides d).1, fun hn => ?_⟩⟩
  rw [← h c d hc hn]
  exact (hsides d).2 hn

/-- The test whether a placement of tiles is a tiling of the framed set of the cells of a
list: every cell has a tile of `T` that agrees with the tiles of its neighbors in the list and
with the frame on its other sides. -/
def checkTiling (T : List WangTile) (cells : List Cell) (frame : Cell → Side → Nat)
    (tile : Cell → WangTile) : Bool :=
  cells.all fun c => decide (tile c ∈ T) && allSides.all fun d =>
    if neighbor c d ∈ cells then (tile c).color d == (tile (neighbor c d)).color d.opposite
    else (tile c).color d == frame c d

/-- The test of a placement succeeds exactly if the placement is a tiling. -/
theorem checkTiling_iff {T : List WangTile} {cells : List Cell} {frame : Cell → Side → Nat}
    {tile : Cell → WangTile} :
    checkTiling T cells frame tile = true ↔
      IsWangTiling T (fun c => c ∈ cells) frame tile := by
  unfold checkTiling IsWangTiling
  rw [List.all_eq_true]
  constructor
  · intro h c hc
    have hc' := h c hc
    rw [Bool.and_eq_true, List.all_eq_true] at hc'
    refine ⟨of_decide_eq_true hc'.1, fun d => ?_⟩
    have hd := hc'.2 d (mem_allSides d)
    by_cases hn : neighbor c d ∈ cells
    · rw [ite_eq_left hn] at hd
      exact ⟨fun _ => beq_iff_eq.mp hd, fun h' => absurd hn h'⟩
    · rw [ite_eq_right hn] at hd
      exact ⟨fun h' => absurd h' hn, fun _ => beq_iff_eq.mp hd⟩
  · intro h c hc
    obtain ⟨hmem, hsides⟩ := h c hc
    rw [Bool.and_eq_true, List.all_eq_true]
    refine ⟨decide_eq_true hmem, fun d _ => ?_⟩
    by_cases hn : neighbor c d ∈ cells
    · rw [ite_eq_left hn]
      exact beq_iff_eq.mpr ((hsides d).1 hn)
    · rw [ite_eq_right hn]
      exact beq_iff_eq.mpr ((hsides d).2 hn)

/-! ## The coordinate of a side -/

/-- The coordinate of a cell that decreases by one when passing to the neighbor on the side
`d`: the second coordinate for the north side, the first coordinate for the west side, and
their negatives for the south and the east side. -/
def sideCoord : Side → Cell → Int
  | .north, c => c.2
  | .east, c => -c.1
  | .south, c => -c.2
  | .west, c => c.1

theorem sideCoord_neighbor (d : Side) (c : Cell) :
    sideCoord d (neighbor c d) = sideCoord d c - 1 := by
  obtain ⟨x, y⟩ := c
  cases d <;> simp only [sideCoord, neighbor] <;> omega

theorem sideCoord_neighbor_opposite (d : Side) (c : Cell) :
    sideCoord d (neighbor c d.opposite) = sideCoord d c + 1 := by
  obtain ⟨x, y⟩ := c
  cases d <;> simp only [sideCoord, neighbor, Side.opposite] <;> omega

theorem sideCoord_neighbor_adj {d e : Side} (h : SidesAdj d e) (c : Cell) :
    sideCoord d (neighbor c e) = sideCoord d c := by
  cases d <;> cases e <;> first | rfl | exact absurd h (by decide)

/-- The neighbor on the opposite side of the neighbor on a side is the cell itself. -/
theorem neighbor_neighbor_opposite (c : Cell) (d : Side) :
    neighbor (neighbor c d) d.opposite = c := by
  obtain ⟨x, y⟩ := c
  cases d <;> simp only [neighbor, Side.opposite, Prod.mk.injEq, true_and, and_true] <;> omega

theorem neighbor_opposite_neighbor (c : Cell) (d : Side) :
    neighbor (neighbor c d.opposite) d = c := by
  obtain ⟨x, y⟩ := c
  cases d <;> simp only [neighbor, Side.opposite, Prod.mk.injEq, true_and, and_true] <;> omega

/-! ## Ranks -/

theorem length_filter_le_of_imp {α : Type} {p q : α → Bool} {l : List α}
    (himp : ∀ a ∈ l, p a = true → q a = true) : (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have ih' := ih (fun b hb => himp b (List.mem_cons_of_mem a hb))
    have ha := himp a (List.mem_cons_self ..)
    rw [List.filter_cons, List.filter_cons]
    cases hp : p a
    · cases hq : q a
      · simpa using ih'
      · simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons]; omega
    · rw [ha hp]
      simp only [ite_true, List.length_cons]; omega

/-- A filter that passes strictly more elements of a list gives a strictly longer list. -/
theorem length_filter_lt_of_imp {α : Type} {p q : α → Bool} {l : List α}
    (himp : ∀ a ∈ l, p a = true → q a = true) {z : α} (hz : z ∈ l) (hq : q z = true)
    (hp : p z = false) : (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => simp at hz
  | cons a l ih =>
    have himp' : ∀ b ∈ l, p b = true → q b = true := fun b hb => himp b (List.mem_cons_of_mem a hb)
    rw [List.filter_cons, List.filter_cons]
    rcases List.mem_cons.mp hz with rfl | hz'
    · have := length_filter_le_of_imp himp'
      rw [hp, hq]
      simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons]; omega
    · have ih' := ih himp' hz'
      have ha := himp a (List.mem_cons_self ..)
      cases hpa : p a
      · cases hqa : q a
        · simpa using ih'
        · simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons]; omega
      · rw [ha hpa]
        simp only [ite_true, List.length_cons]; omega

/-- The rank of a cell in a list of cells with respect to a height function: the number of
cells of the list with a smaller height. -/
def rankIn (φ : Cell → Int) (cells : List Cell) (c : Cell) : Nat :=
  (cells.filter fun c' => decide (φ c' < φ c)).length

/-- The rank of a cell of the list is smaller than the length of the list. -/
theorem rankIn_lt_length {φ : Cell → Int} {cells : List Cell} {c : Cell} (hc : c ∈ cells) :
    rankIn φ cells c < cells.length := by
  have h := length_filter_lt_of_imp (p := fun c' => decide (φ c' < φ c)) (q := fun _ => true)
    (l := cells) (fun _ _ _ => rfl) hc rfl (decide_eq_false (Int.lt_irrefl _))
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)] at h
  exact h

/-- A cell of the list with a smaller height has a smaller rank. -/
theorem rankIn_lt_of_lt {φ : Cell → Int} {cells : List Cell} {c c' : Cell} (hc' : c' ∈ cells)
    (h : φ c' < φ c) : rankIn φ cells c' < rankIn φ cells c := by
  refine length_filter_lt_of_imp (fun a _ ha => ?_) hc' (decide_eq_true h)
    (decide_eq_false (Int.lt_irrefl _))
  have := of_decide_eq_true ha
  exact decide_eq_true (Int.lt_trans this h)

/-! ## Tables -/

/-- The value stored for a cell in a table: the value of the first entry for this cell. -/
def lookupCell {α : Type} (c : Cell) : List (Cell × α) → Option α
  | [] => none
  | (c', a) :: l => if c' = c then some a else lookupCell c l

/-- The table of the values of a partial function on the cells of a list. -/
def tabulate {α : Type} (cells : List Cell) (f : Cell → Option α) : List (Cell × α) :=
  cells.filterMap fun c => (f c).map fun a => (c, a)

/-- Looking up a cell in the table of a function returns the value of the function, for the
cells of the list. -/
theorem lookupCell_tabulate {α : Type} (cells : List Cell) (f : Cell → Option α) (c : Cell) :
    lookupCell c (tabulate cells f) = if c ∈ cells then f c else none := by
  induction cells with
  | nil => rfl
  | cons c' cells ih =>
    unfold tabulate at ih ⊢
    rw [List.filterMap_cons]
    by_cases hcc : c' = c
    · subst hcc
      rw [ite_eq_left (List.mem_cons_self ..)]
      cases hf : f c' with
      | none =>
        simp only [Option.map_none]
        rw [ih, hf]
        split <;> rfl
      | some a =>
        simp only [Option.map_some]
        unfold lookupCell
        rw [ite_eq_left rfl]
    · have hmem : c ∈ c' :: cells ↔ c ∈ cells := by
        rw [List.mem_cons]
        exact ⟨fun h => h.resolve_left (fun e => hcc e.symm), Or.inr⟩
      cases hf : f c' with
      | none =>
        simp only [Option.map_none]
        rw [ih]
        by_cases hm : c ∈ cells
        · rw [ite_eq_left hm, ite_eq_left (hmem.mpr hm)]
        · rw [ite_eq_right hm, ite_eq_right (fun h => hm (hmem.mp h))]
      | some a =>
        simp only [Option.map_some]
        unfold lookupCell
        rw [ite_eq_right hcc, ih]
        by_cases hm : c ∈ cells
        · rw [ite_eq_left hm, ite_eq_left (hmem.mpr hm)]
        · rw [ite_eq_right hm, ite_eq_right (fun h => hm (hmem.mp h))]

/-- The partial function that a table stores. -/
def tableFun {α : Type} (tbl : List (Cell × α)) (c : Cell) : Option α := lookupCell c tbl

/-- The table of a function stores the function on the cells of the list. -/
theorem tableFun_tabulate {α : Type} (cells : List Cell) (f : Cell → Option α) (c : Cell) :
    tableFun (tabulate cells f) c = if c ∈ cells then f c else none :=
  lookupCell_tabulate cells f c

/-- The placement of tiles that a table stores; cells without an entry receive a default
tile. -/
def placement (tbl : List (Cell × WangTile)) (c : Cell) : WangTile := (tableFun tbl c).getD default

/-- A table has at most one entry for each cell of the list. -/
theorem length_tabulate_le {α : Type} (cells : List Cell) (f : Cell → Option α) :
    (tabulate cells f).length ≤ cells.length :=
  List.length_filterMap_le _ _

end Tiling.Wang4
