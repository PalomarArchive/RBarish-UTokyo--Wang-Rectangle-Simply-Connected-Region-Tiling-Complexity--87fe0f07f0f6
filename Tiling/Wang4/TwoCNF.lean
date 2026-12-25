module

public import Tiling.Wang4.TwoSat
import Lean.Elab.Tactic.Omega

/-!
# Tiles that are the satisfying assignments of a formula in 2-CNF

Let all colors be `0` or `1`, and let the set `T` of tiles, as a set of assignments to the
four sides, be the set of satisfying assignments of a formula `φ` in 2-CNF. Then the tiling
problem of `T` reduces to the satisfiability of formulas in 2-CNF.

Take one Boolean variable for every edge of the grid: the horizontal edge on the north side of
a cell and the vertical edge on its west side are named by the cell (`edgeVar`), so that the
two cells at an edge use the same variable (`edgeVar_neighbor`). The formula of an instance
(`tilingFormula`) consists of one copy of `φ` for every cell and of one clause with a single
literal for every boundary edge, which fixes the color of the frame; a boundary edge with a
color other than `0` and `1` gives two contradictory clauses.

The formula of an instance is satisfiable exactly if the instance has a tiling
(`satisfiable_tilingFormula_iff`); it has at most `2 |φ| + 8` clauses per cell
(`length_tilingFormula_le`). With the decision procedure for 2-CNF this decides the tiling
problem (`twoCNFDecide_iff`, `twoCNFSetDecide_iff`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling

/-! ## Variables for the edges -/

/-- The variable of the edge on the side `d` of the cell `c`. The variable `(c, true)` stands
for the horizontal edge on the north side of `c`, and `(c, false)` for the vertical edge on
its west side. -/
def edgeVar (c : Cell) : Side → Cell × Bool
  | .north => (c, true)
  | .east => (neighbor c .east, false)
  | .south => (neighbor c .south, true)
  | .west => (c, false)

/-- The two cells at an edge use the same variable for it. -/
theorem edgeVar_neighbor (c : Cell) (d : Side) :
    edgeVar (neighbor c d) d.opposite = edgeVar c d := by
  obtain ⟨x, y⟩ := c
  cases d <;>
    simp only [edgeVar, neighbor, Side.opposite, Prod.mk.injEq, and_true, true_and] <;> omega

/-- The color of a truth value. -/
def bit (b : Bool) : Nat := if b then 1 else 0

theorem bit_le (b : Bool) : bit b ≤ 1 := by cases b <;> decide

theorem bit_beq (b p : Bool) : (bit b == if p then 1 else 0) = (b == p) := by
  cases b <;> cases p <;> rfl

theorem beq_one_beq {k : Nat} (hk : k ≤ 1) (p : Bool) :
    ((k == 1) == p) = (k == if p then 1 else 0) := by
  have h : k = 0 ∨ k = 1 := by omega
  rcases h with rfl | rfl <;> cases p <;> rfl

/-- The tiles that an assignment to the edges places on the cells. -/
def tileOfAssignment (v : Cell × Bool → Bool) (c : Cell) : WangTile :=
  ⟨bit (v (edgeVar c .north)), bit (v (edgeVar c .east)), bit (v (edgeVar c .south)),
    bit (v (edgeVar c .west))⟩

theorem color_tileOfAssignment (v : Cell × Bool → Bool) (c : Cell) (d : Side) :
    (tileOfAssignment v c).color d = bit (v (edgeVar c d)) := by
  cases d <;> rfl

theorem isBinary_tileOfAssignment (v : Cell × Bool → Bool) (c : Cell) :
    IsBinary (tileOfAssignment v c) :=
  ⟨bit_le _, bit_le _, bit_le _, bit_le _⟩

/-- The assignment to the edges that a placement of tiles on the cells of a list defines: an
edge is true if a tile at this edge has the color `1` on it. -/
def assignmentOfTiling (cells : List Cell) (tile : Cell → WangTile) : Cell × Bool → Bool
  | (c, true) =>
    if c ∈ cells then (tile c).north == 1 else (tile (neighbor c .north)).south == 1
  | (c, false) =>
    if c ∈ cells then (tile c).west == 1 else (tile (neighbor c .west)).east == 1

theorem assignmentOfTiling_edgeVar {T : List WangTile} {cells : List Cell}
    {frame : Cell → Side → Nat} {tile : Cell → WangTile}
    (ht : IsWangTiling T (fun c => c ∈ cells) frame tile) {c : Cell} (hc : c ∈ cells)
    (d : Side) :
    assignmentOfTiling cells tile (edgeVar c d) = ((tile c).color d == 1) := by
  obtain ⟨-, hsides⟩ := ht c hc
  cases d with
  | north =>
    show (if c ∈ cells then (tile c).north == 1 else _) = _
    rw [ite_eq_left hc]; rfl
  | west =>
    show (if c ∈ cells then (tile c).west == 1 else _) = _
    rw [ite_eq_left hc]; rfl
  | south =>
    show (if neighbor c .south ∈ cells then (tile (neighbor c .south)).north == 1
      else (tile (neighbor (neighbor c .south) .north)).south == 1) = ((tile c).south == 1)
    by_cases hn : neighbor c .south ∈ cells
    · have e : (tile c).south = (tile (neighbor c .south)).north := (hsides .south).1 hn
      rw [ite_eq_left hn, e]
    · have e : neighbor (neighbor c .south) .north = c := neighbor_neighbor_opposite c .south
      rw [ite_eq_right hn, e]
  | east =>
    show (if neighbor c .east ∈ cells then (tile (neighbor c .east)).west == 1
      else (tile (neighbor (neighbor c .east) .west)).east == 1) = ((tile c).east == 1)
    by_cases hn : neighbor c .east ∈ cells
    · have e : (tile c).east = (tile (neighbor c .east)).west := (hsides .east).1 hn
      rw [ite_eq_left hn, e]
    · have e : neighbor (neighbor c .east) .west = c := neighbor_neighbor_opposite c .east
      rw [ite_eq_right hn, e]

/-! ## The formula of an instance -/

/-- The literal on the edges for a literal on the sides of the cell `c`. -/
def litAt (c : Cell) (l : Lit) : TwoSat.Lit (Cell × Bool) := (edgeVar c l.side, l.pos)

/-- Two clauses that contradict each other: the variable `x` is true, and it is false. -/
def falseClauses (x : Cell × Bool) : TwoSat.Formula (Cell × Bool) :=
  [((x, true), (x, true)), ((x, false), (x, false))]

/-- The clauses on the edges for a clause with at most two literals on the sides of the cell
`c`. The empty clause becomes two contradictory clauses. -/
def clauseAt (c : Cell) : Clause → TwoSat.Formula (Cell × Bool)
  | [] => falseClauses (c, true)
  | [a] => [(litAt c a, litAt c a)]
  | [a, b] => [(litAt c a, litAt c b)]
  | _ :: _ :: _ :: _ => []

/-- The clauses that fix the colors of the frame on the boundary edges of the cell `c`. -/
def frameClauses (cells : List Cell) (frame : Cell → Side → Nat) (c : Cell) :
    TwoSat.Formula (Cell × Bool) :=
  allSides.flatMap fun d =>
    if neighbor c d ∈ cells then []
    else if frame c d = 1 then [((edgeVar c d, true), (edgeVar c d, true))]
    else if frame c d = 0 then [((edgeVar c d, false), (edgeVar c d, false))]
    else falseClauses (edgeVar c d)

/-- The formula in 2-CNF of an instance: a copy of the formula `φ` for every cell, and the
clauses of the frame. -/
def tilingFormula (φ : CNF) (cells : List Cell) (frame : Cell → Side → Nat) :
    TwoSat.Formula (Cell × Bool) :=
  cells.flatMap fun c => φ.flatMap (clauseAt c) ++ frameClauses cells frame c

theorem mem_tilingFormula_of_clause {φ : CNF} {cells : List Cell} {frame : Cell → Side → Nat}
    {c : Cell} (hc : c ∈ cells) {cl : Clause} (hcl : cl ∈ φ)
    {x : TwoSat.Lit (Cell × Bool) × TwoSat.Lit (Cell × Bool)} (hx : x ∈ clauseAt c cl) :
    x ∈ tilingFormula φ cells frame :=
  List.mem_flatMap.mpr ⟨c, hc, List.mem_append_left _ (List.mem_flatMap.mpr ⟨cl, hcl, hx⟩)⟩

theorem mem_tilingFormula_of_frame {φ : CNF} {cells : List Cell} {frame : Cell → Side → Nat}
    {c : Cell} (hc : c ∈ cells)
    {x : TwoSat.Lit (Cell × Bool) × TwoSat.Lit (Cell × Bool)}
    (hx : x ∈ frameClauses cells frame c) : x ∈ tilingFormula φ cells frame :=
  List.mem_flatMap.mpr ⟨c, hc, List.mem_append_right _ hx⟩

theorem false_of_sat_falseClauses {v : Cell × Bool → Bool} {ψ : TwoSat.Formula (Cell × Bool)}
    (hv : TwoSat.Sat v ψ) {x : Cell × Bool} (h : ∀ cl ∈ falseClauses x, cl ∈ ψ) : False := by
  have h1 : (v x == true) = true := by
    rcases hv _ (h _ (List.mem_cons_self ..)) with h' | h' <;> exact h'
  have h2 : (v x == false) = true := by
    rcases hv _ (h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) with h' | h' <;> exact h'
  cases hx : v x
  · rw [hx] at h1; exact absurd h1 (by decide)
  · rw [hx] at h2; exact absurd h2 (by decide)

theorem eval_tileOfAssignment (v : Cell × Bool → Bool) (c : Cell) (l : Lit) :
    l.eval (tileOfAssignment v c) = TwoSat.holds v (litAt c l) := by
  unfold Lit.eval
  rw [color_tileOfAssignment, bit_beq]
  rfl

theorem holds_assignmentOfTiling {T : List WangTile} {cells : List Cell}
    {frame : Cell → Side → Nat} {tile : Cell → WangTile}
    (ht : IsWangTiling T (fun c => c ∈ cells) frame tile) {c : Cell} (hc : c ∈ cells)
    (hb : IsBinary (tile c)) (l : Lit) :
    TwoSat.holds (assignmentOfTiling cells tile) (litAt c l) = l.eval (tile c) := by
  show (assignmentOfTiling cells tile (edgeVar c l.side) == l.pos) = _
  rw [assignmentOfTiling_edgeVar ht hc, beq_one_beq (color_le_of_isBinary hb _)]
  rfl

/-- **The reduction to 2-CNF.** If the tiles of `T` are the satisfying assignments of the
formula `φ` in 2-CNF, the formula of an instance is satisfiable exactly if the framed set of
the cells of the list has a tiling by `T`. -/
theorem satisfiable_tilingFormula_iff {T : List WangTile} {φ : CNF} (hφ : φ.IsTwo)
    (hT : IsSolutionSet T φ) (cells : List Cell) (frame : Cell → Side → Nat) :
    TwoSat.Satisfiable (tilingFormula φ cells frame) ↔
      ∃ tile, IsWangTiling T (fun c => c ∈ cells) frame tile := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨tileOfAssignment v, fun c hc => ⟨?_, fun d => ⟨fun hn => ?_, fun hn => ?_⟩⟩⟩
    · -- the tile satisfies the formula
      refine (hT _).mpr ⟨isBinary_tileOfAssignment v c, ?_⟩
      unfold CNF.eval
      rw [List.all_eq_true]
      intro cl hcl
      have hlen := hφ cl hcl
      match cl, hcl, hlen with
      | [], hcl, _ =>
        exact (false_of_sat_falseClauses hv
          (fun x hx => mem_tilingFormula_of_clause hc hcl hx)).elim
      | [a], hcl, _ =>
        have hx := hv _ (mem_tilingFormula_of_clause hc hcl (List.mem_cons_self ..))
        have ha : TwoSat.holds v (litAt c a) = true := by rcases hx with h | h <;> exact h
        simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false]
        rw [eval_tileOfAssignment]; exact ha
      | [a, b], hcl, _ =>
        have hx := hv _ (mem_tilingFormula_of_clause hc hcl (List.mem_cons_self ..))
        simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
        rw [eval_tileOfAssignment, eval_tileOfAssignment]
        exact hx
      | _ :: _ :: _ :: _, _, hlen => simp at hlen
    · rw [color_tileOfAssignment, color_tileOfAssignment, edgeVar_neighbor]
    · -- the frame
      rw [color_tileOfAssignment]
      have hmem : ∀ x ∈ (if neighbor c d ∈ cells then []
          else if frame c d = 1 then [((edgeVar c d, true), (edgeVar c d, true))]
          else if frame c d = 0 then [((edgeVar c d, false), (edgeVar c d, false))]
          else falseClauses (edgeVar c d)), x ∈ tilingFormula φ cells frame :=
        fun x hx => mem_tilingFormula_of_frame hc
          (List.mem_flatMap.mpr ⟨d, mem_allSides d, hx⟩)
      rw [ite_eq_right hn] at hmem
      by_cases h1 : frame c d = 1
      · rw [ite_eq_left h1] at hmem
        have hx := hv _ (hmem _ (List.mem_cons_self ..))
        have hval : (v (edgeVar c d) == true) = true := by rcases hx with h | h <;> exact h
        rw [beq_iff_eq.mp hval, h1]; rfl
      · rw [ite_eq_right h1] at hmem
        by_cases h0 : frame c d = 0
        · rw [ite_eq_left h0] at hmem
          have hx := hv _ (hmem _ (List.mem_cons_self ..))
          have hval : (v (edgeVar c d) == false) = true := by rcases hx with h | h <;> exact h
          rw [beq_iff_eq.mp hval, h0]; rfl
        · rw [ite_eq_right h0] at hmem
          exact (false_of_sat_falseClauses hv hmem).elim
  · rintro ⟨tile, ht⟩
    refine ⟨assignmentOfTiling cells tile, fun x hx => ?_⟩
    obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨hbin, hev⟩ := (hT _).mp (ht c hc).1
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨cl, hcl, hx⟩ := List.mem_flatMap.mp hx
      unfold CNF.eval at hev
      have hclev := List.all_eq_true.mp hev cl hcl
      match cl, hclev, hx with
      | [], hclev, _ => simp [Clause.eval] at hclev
      | [a], hclev, hx =>
        simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false] at hclev
        rw [List.mem_singleton.mp hx]
        exact Or.inl (by rw [holds_assignmentOfTiling ht hc hbin]; exact hclev)
      | [a, b], hclev, hx =>
        simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
          Bool.or_eq_true] at hclev
        rw [List.mem_singleton.mp hx]
        rw [holds_assignmentOfTiling ht hc hbin, holds_assignmentOfTiling ht hc hbin]
        exact hclev
      | _ :: _ :: _ :: _, _, hx => simp [clauseAt] at hx
    · obtain ⟨d, -, hx⟩ := List.mem_flatMap.mp hx
      by_cases hn : neighbor c d ∈ cells
      · rw [ite_eq_left hn] at hx; simp at hx
      · rw [ite_eq_right hn] at hx
        have hfr : (tile c).color d = frame c d := ((ht c hc).2 d).2 hn
        have hle := color_le_of_isBinary hbin d
        have hval := assignmentOfTiling_edgeVar ht hc d
        by_cases h1 : frame c d = 1
        · rw [ite_eq_left h1, List.mem_singleton] at hx
          rw [hx]
          left
          show (assignmentOfTiling cells tile (edgeVar c d) == true) = true
          rw [hval, hfr, h1]; rfl
        · rw [ite_eq_right h1] at hx
          by_cases h0 : frame c d = 0
          · rw [ite_eq_left h0, List.mem_singleton] at hx
            rw [hx]
            left
            show (assignmentOfTiling cells tile (edgeVar c d) == false) = true
            rw [hval, hfr, h0]; rfl
          · omega

/-! ## The size of the formula -/

theorem length_flatMap_le {α β : Type} {f : α → List β} {k : Nat} :
    ∀ l : List α, (∀ a ∈ l, (f a).length ≤ k) → (l.flatMap f).length ≤ l.length * k := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro h
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem length_clauseAt_le (c : Cell) (cl : Clause) : (clauseAt c cl).length ≤ 2 := by
  match cl with
  | [] => exact Nat.le_refl _
  | [_] => exact Nat.le_succ _
  | [_, _] => exact Nat.le_succ _
  | _ :: _ :: _ :: _ => exact Nat.zero_le _

theorem length_frameClauses_le (cells : List Cell) (frame : Cell → Side → Nat) (c : Cell) :
    (frameClauses cells frame c).length ≤ 8 := by
  unfold frameClauses
  refine Nat.le_trans (length_flatMap_le (k := 2) allSides (fun d _ => ?_)) (by decide)
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.le_succ _
    · split
      · exact Nat.le_succ _
      · exact Nat.le_refl _

/-- The formula of an instance has at most `2 |φ| + 8` clauses for every cell. -/
theorem length_tilingFormula_le (φ : CNF) (cells : List Cell) (frame : Cell → Side → Nat) :
    (tilingFormula φ cells frame).length ≤ cells.length * (2 * φ.length + 8) := by
  unfold tilingFormula
  refine length_flatMap_le cells (fun c _ => ?_)
  rw [List.length_append]
  have h1 := length_flatMap_le (f := clauseAt c) (k := 2) φ (fun cl _ => length_clauseAt_le c cl)
  have h2 := length_frameClauses_le cells frame c
  omega

/-! ## The decision procedure -/

/-- The decision procedure for a set of tiles that is the set of satisfying assignments of the
formula `φ` in 2-CNF: decide the satisfiability of the formula of the instance. -/
def twoCNFDecide (φ : CNF) (cells : List Cell) (frame : Cell → Side → Nat) : Bool :=
  TwoSat.solvable (tilingFormula φ cells frame)

/-- **The 2-CNF algorithm decides the tiling problem.** If the tiles of `T` are the satisfying
assignments of the formula `φ` in 2-CNF, the procedure returns `true` exactly if the framed
set of the cells of the list has a tiling by `T`. -/
theorem twoCNFDecide_iff {T : List WangTile} {φ : CNF} (hφ : φ.IsTwo) (hT : IsSolutionSet T φ)
    (cells : List Cell) (frame : Cell → Side → Nat) :
    twoCNFDecide φ cells frame = true ↔
      ∃ tile, IsWangTiling T (fun c => c ∈ cells) frame tile := by
  unfold twoCNFDecide
  rw [TwoSat.solvable_iff, satisfiable_tilingFormula_iff hφ hT]

/-- A set of tiles that is the set of satisfying assignments of some formula in 2-CNF is the
set of satisfying assignments of its 2-CNF hull. -/
theorem isSolutionSet_twoCNFHull {T : List WangTile} (h : IsTwoCNFSet T) :
    IsSolutionSet T (twoCNFHull T) := by
  have hcheck := (isTwoCNFSet_iff T).mp h
  unfold twoCNFCheck at hcheck
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hcheck
  obtain ⟨hbin, hall⟩ := hcheck
  intro t
  constructor
  · intro ht
    exact ⟨of_decide_eq_true (hbin t ht), twoCNFHull_eval_of_mem ht⟩
  · rintro ⟨htb, hev⟩
    have hk := hall (code t) (List.mem_range.mpr (code_lt htb))
    rw [binTile_code htb, hev] at hk
    simpa using hk

/-- The decision procedure for a set of tiles that is the set of satisfying assignments of a
formula in 2-CNF, with the 2-CNF hull of the set as the formula. -/
def twoCNFSetDecide (T : List WangTile) (cells : List Cell) (frame : Cell → Side → Nat) : Bool :=
  twoCNFDecide (twoCNFHull T) cells frame

/-- If `T` is the set of satisfying assignments of a formula in 2-CNF, the procedure returns
`true` exactly if the framed set of the cells of the list has a tiling by `T`. -/
theorem twoCNFSetDecide_iff {T : List WangTile} (h : IsTwoCNFSet T) (cells : List Cell)
    (frame : Cell → Side → Nat) :
    twoCNFSetDecide T cells frame = true ↔
      ∃ tile, IsWangTiling T (fun c => c ∈ cells) frame tile :=
  twoCNFDecide_iff (twoCNFHull_isTwo T) (isSolutionSet_twoCNFHull h) cells frame

end Tiling.Wang4
