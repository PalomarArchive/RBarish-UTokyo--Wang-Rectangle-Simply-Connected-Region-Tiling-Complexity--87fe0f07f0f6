module

public import Tiling.Wang4.TwoCNFP
import Lean.Elab.Tactic.Omega

/-!
# The palette `0000`, `0001`, `0110`, `1100`: a formula in 2-CNF in the horizontal edges

The tiles of the palette `{0, 1, 6, 12}` are the binary words `nesw` with `e = n + s` and
`w + e ≤ 1` (`mem_palette_0_1_6_12`). In a tiling the color of the east side of a cell is
`n ∨ s`, and the color of the west side is the color of the east side of the western neighbor
or of the frame, so that a tiling is determined by the colors of the horizontal edges. These
colors come from a tiling exactly if they satisfy a formula in 2-CNF (`horizFormula`): for every
cell `c` with western neighbor `u`,

* `¬nc ∨ ¬sc`, and `¬a ∨ ¬a'` for `a ∈ {nc, sc}` and `a' ∈ {nu, su}`;
* `¬nc` and `¬sc` if the west side of `c` is a frame edge of color `1`;
* `nc ∨ sc`, or `¬nc` and `¬sc`, if the east side of `c` is a frame edge of color `1`, or `0`;
* the colors of the frame on the horizontal frame edges;
* a contradiction if a frame edge has a color other than `0` and `1`.

The formula is satisfiable exactly if the framed set has a tiling (`satisfiable_horizFormula_iff`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling

/-! ## The formula -/

/-- The variable of the horizontal edge on the north side of the cell `c`. -/
def hN (c : Cell) : Cell × Bool := (c, true)

/-- The variable of the horizontal edge on the south side of the cell `c`. -/
def hS (c : Cell) : Cell × Bool := (neighbor c .south, true)

/-- The clause of a single literal. -/
def unitCl (v : Cell × Bool) (b : Bool) : ELit × ELit := ((v, b), (v, b))

/-- A choice by the frame color: `A` for the color `1`, `B` for `0`, and `C` otherwise. -/
def frameIf {α : Type} (f : Nat) (A B C : α) : α := if f = 1 then A else if f = 0 then B else C

/-- The clauses of the cell `c`. -/
def horizClauses (cells : List Cell) (frame : Cell → Side → Nat) (c : Cell) :
    TwoSat.Formula (Cell × Bool) :=
  [((hN c, false), (hS c, false))] ++
  (if neighbor c .west ∈ cells then
    [((hN c, false), (hN (neighbor c .west), false)), ((hN c, false), (hS (neighbor c .west), false)),
      ((hS c, false), (hN (neighbor c .west), false)),
      ((hS c, false), (hS (neighbor c .west), false))] else []) ++
  (if neighbor c .west ∈ cells then [] else
    frameIf (frame c .west) [unitCl (hN c) false, unitCl (hS c) false] [] (falseClauses (hN c))) ++
  (if neighbor c .east ∈ cells then [] else
    frameIf (frame c .east) [((hN c, true), (hS c, true))]
      [unitCl (hN c) false, unitCl (hS c) false] (falseClauses (hN c))) ++
  (if neighbor c .north ∈ cells then [] else
    frameIf (frame c .north) [unitCl (hN c) true] [unitCl (hN c) false] (falseClauses (hN c))) ++
  (if neighbor c .south ∈ cells then [] else
    frameIf (frame c .south) [unitCl (hS c) true] [unitCl (hS c) false] (falseClauses (hS c)))

/-- The formula in 2-CNF in the horizontal edges of a framed set of cells. -/
def horizFormula (cells : List Cell) (frame : Cell → Side → Nat) : TwoSat.Formula (Cell × Bool) :=
  cells.flatMap (horizClauses cells frame)

/-! ## Satisfying assignments and tilings -/

section Proofs

variable {cells : List Cell} {frame : Cell → Side → Nat} {v : Cell × Bool → Bool}

theorem sat_of_mem (hv : TwoSat.Sat v (horizFormula cells frame)) {c : Cell} (hc : c ∈ cells)
    {X : ELit × ELit} (hX : X ∈ horizClauses cells frame c) :
    TwoSat.holds v X.1 = true ∨ TwoSat.holds v X.2 = true :=
  hv X (List.mem_flatMap.mpr ⟨c, hc, hX⟩)

theorem holds_pos (v : Cell × Bool → Bool) (x : Cell × Bool) :
    TwoSat.holds v (x, true) = true ↔ v x = true := by
  unfold TwoSat.holds; cases v x <;> simp

theorem holds_neg (v : Cell × Bool → Bool) (x : Cell × Bool) :
    TwoSat.holds v (x, false) = true ↔ v x = false := by
  unfold TwoSat.holds; cases v x <;> simp

theorem unit_sat {v : Cell × Bool → Bool} {x : Cell × Bool} {b : Bool}
    (h : TwoSat.holds v (unitCl x b).1 = true ∨ TwoSat.holds v (unitCl x b).2 = true) :
    v x = b := by
  unfold unitCl at h
  simp only at h
  have h' : TwoSat.holds v (x, b) = true := by rcases h with h | h <;> exact h
  unfold TwoSat.holds at h'
  cases b <;> cases hb : v x <;> simp_all

theorem falseClauses_unsat {v : Cell × Bool → Bool} {x : Cell × Bool}
    (h : ∀ X ∈ falseClauses x, TwoSat.holds v X.1 = true ∨ TwoSat.holds v X.2 = true) : False := by
  have h1 := unit_sat (h (unitCl x true) (List.mem_cons_self ..))
  have h0 := unit_sat (h (unitCl x false) (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
  rw [h1] at h0
  exact absurd h0 (by decide)

/-- The color of a truth value. -/
theorem bit_bool (b : Bool) : bit b = if b then 1 else 0 := rfl

/-- The tile of a cell under an assignment to the horizontal edges. -/
def horizTile (cells : List Cell) (frame : Cell → Side → Nat) (v : Cell × Bool → Bool)
    (c : Cell) : WangTile :=
  ⟨bit (v (hN c)), bit (v (hN c)) + bit (v (hS c)), bit (v (hS c)),
    if neighbor c .west ∈ cells then
      bit (v (hN (neighbor c .west))) + bit (v (hS (neighbor c .west)))
    else frame c .west⟩

theorem not_both (hv : TwoSat.Sat v (horizFormula cells frame)) {c : Cell} (hc : c ∈ cells) :
    bit (v (hN c)) + bit (v (hS c)) ≤ 1 := by
  have h := sat_of_mem hv hc (X := ((hN c, false), (hS c, false))) (by simp [horizClauses])
  simp only [holds_neg] at h
  rcases h with h | h <;> rw [h] <;> cases v _ <;> decide

theorem frameIf_mem {α : Type} {f : Nat} {A B C : List α} {X : α} (h : X ∈ frameIf f A B C) :
    (f = 1 ∧ X ∈ A) ∨ (f ≠ 1 ∧ f = 0 ∧ X ∈ B) ∨ (f ≠ 1 ∧ f ≠ 0 ∧ X ∈ C) := by
  unfold frameIf at h
  by_cases h1 : f = 1
  · rw [ite_eq_left h1] at h; exact Or.inl ⟨h1, h⟩
  · rw [ite_eq_right h1] at h
    by_cases h0 : f = 0
    · rw [ite_eq_left h0] at h; exact Or.inr (Or.inl ⟨h1, h0, h⟩)
    · rw [ite_eq_right h0] at h; exact Or.inr (Or.inr ⟨h1, h0, h⟩)

/-- All clauses of a list of `frameIf` hold. -/
theorem frameIf_holds {f : Nat} {A B C : List (ELit × ELit)}
    (h : ∀ X ∈ frameIf f A B C, TwoSat.holds v X.1 = true ∨ TwoSat.holds v X.2 = true) :
    (f = 1 → ∀ X ∈ A, TwoSat.holds v X.1 = true ∨ TwoSat.holds v X.2 = true) ∧
    (f = 0 → ∀ X ∈ B, TwoSat.holds v X.1 = true ∨ TwoSat.holds v X.2 = true) ∧
    (f ≠ 1 → f ≠ 0 → ∀ X ∈ C, TwoSat.holds v X.1 = true ∨ TwoSat.holds v X.2 = true) := by
  unfold frameIf at h
  refine ⟨fun h1 => ?_, fun h0 => ?_, fun h1 h0 => ?_⟩
  · rw [ite_eq_left h1] at h; exact h
  · rw [ite_eq_right (by omega), ite_eq_left h0] at h; exact h
  · rw [ite_eq_right h1, ite_eq_right h0] at h; exact h

theorem neighbor_south_north (c : Cell) : neighbor (neighbor c .north) .south = c :=
  neighbor_neighbor_opposite c .north

theorem neighbor_north_south (c : Cell) : neighbor (neighbor c .south) .north = c :=
  neighbor_neighbor_opposite c .south

theorem neighbor_west_east (c : Cell) : neighbor (neighbor c .east) .west = c :=
  neighbor_neighbor_opposite c .east

theorem neighbor_east_west (c : Cell) : neighbor (neighbor c .west) .east = c :=
  neighbor_neighbor_opposite c .west

theorem bit_or_of_false {v : Cell × Bool → Bool} {x y : Cell × Bool}
    (h : v x = false ∨ v y = false) : bit (v x) = 0 ∨ bit (v y) = 0 := by
  rcases h with h | h
  · left; rw [h]; rfl
  · right; rw [h]; rfl

theorem horizTile_west (v : Cell × Bool → Bool) (c : Cell) :
    (horizTile cells frame v c).west =
      if neighbor c .west ∈ cells then
        bit (v (hN (neighbor c .west))) + bit (v (hS (neighbor c .west)))
      else frame c .west := rfl

/-- **From a satisfying assignment to a tiling.** -/
theorem tiling_of_sat (hv : TwoSat.Sat v (horizFormula cells frame)) :
    IsWangTiling (paletteTiles [0, 1, 6, 12]) (fun c => c ∈ cells) frame
      (horizTile cells frame v) := by
  intro c hc
  have hall : ∀ X ∈ horizClauses cells frame c,
      TwoSat.holds v X.1 = true ∨ TwoSat.holds v X.2 = true := fun X hX => sat_of_mem hv hc hX
  have part : ∀ (L : List (ELit × ELit)), (∀ X ∈ L, X ∈ horizClauses cells frame c) →
      ∀ X ∈ L, TwoSat.holds v X.1 = true ∨ TwoSat.holds v X.2 = true :=
    fun L hL X hX => hall X (hL X hX)
  unfold horizClauses at part
  have hne := not_both hv hc
  have bN := bit_le (v (hN c))
  have bS := bit_le (v (hS c))
  -- the west side
  have hwest : (horizTile cells frame v c).west ≤ 1 ∧
      (horizTile cells frame v c).west + (bit (v (hN c)) + bit (v (hS c))) ≤ 1 := by
    rw [horizTile_west]
    by_cases hw : neighbor c .west ∈ cells
    · rw [ite_eq_left hw]
      have hw1 := not_both hv hw
      have cl := part _ (fun X hX => by
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by rw [ite_eq_left hw]; exact hX))))))
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        holds_neg] at cl
      obtain ⟨c1, c2, c3, c4⟩ := cl
      have d1 := bit_or_of_false c1
      have d2 := bit_or_of_false c2
      have d3 := bit_or_of_false c3
      have d4 := bit_or_of_false c4
      have bNw := bit_le (v (hN (neighbor c .west)))
      have bSw := bit_le (v (hS (neighbor c .west)))
      exact ⟨hw1, by omega⟩
    · rw [ite_eq_right hw]
      have cl := frameIf_holds (part _ (fun X hX => by
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr (by rw [ite_eq_right hw]; exact hX))))))
      by_cases f1 : frame c .west = 1
      · have u := cl.1 f1
        have uN := unit_sat (u _ (List.mem_cons_self ..))
        have uS := unit_sat (u _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
        rw [f1, uN, uS]
        decide
      · by_cases f0 : frame c .west = 0
        · rw [f0]; omega
        · exact (falseClauses_unsat (cl.2.2 f1 f0)).elim
  refine ⟨(mem_palette_0_1_6_12 _).mpr ⟨⟨bN, by show bit (v (hN c)) + bit (v (hS c)) ≤ 1; omega, bS, hwest.1⟩, rfl, hwest.2⟩,
    fun s => ⟨fun hn => ?_, fun hn => ?_⟩⟩
  · -- neighbors in the set
    cases s with
    | north =>
      show bit (v (hN c)) = bit (v (hS (neighbor c .north)))
      unfold hS hN
      rw [neighbor_south_north]
    | south =>
      show bit (v (hS c)) = bit (v (hN (neighbor c .south)))
      rfl
    | east =>
      show bit (v (hN c)) + bit (v (hS c)) = (horizTile cells frame v (neighbor c .east)).west
      rw [horizTile_west, neighbor_west_east, ite_eq_left hc]
    | west =>
      show (horizTile cells frame v c).west =
        bit (v (hN (neighbor c .west))) + bit (v (hS (neighbor c .west)))
      rw [horizTile_west, ite_eq_left hn]
  · -- boundary edges
    cases s with
    | north =>
      have cl := frameIf_holds (part _ (fun X hX => by
        simp only [List.mem_append]
        exact Or.inl (Or.inr (by rw [ite_eq_right hn]; exact hX))))
      show bit (v (hN c)) = frame c .north
      by_cases f1 : frame c .north = 1
      · rw [unit_sat (cl.1 f1 _ (List.mem_singleton.mpr rfl)), f1]; rfl
      · by_cases f0 : frame c .north = 0
        · rw [unit_sat (cl.2.1 f0 _ (List.mem_singleton.mpr rfl)), f0]; rfl
        · exact (falseClauses_unsat (cl.2.2 f1 f0)).elim
    | south =>
      have cl := frameIf_holds (part _ (fun X hX => by
        simp only [List.mem_append]
        exact Or.inr (by rw [ite_eq_right hn]; exact hX)))
      show bit (v (hS c)) = frame c .south
      by_cases f1 : frame c .south = 1
      · rw [unit_sat (cl.1 f1 _ (List.mem_singleton.mpr rfl)), f1]; rfl
      · by_cases f0 : frame c .south = 0
        · rw [unit_sat (cl.2.1 f0 _ (List.mem_singleton.mpr rfl)), f0]; rfl
        · exact (falseClauses_unsat (cl.2.2 f1 f0)).elim
    | east =>
      have cl := frameIf_holds (part _ (fun X hX => by
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr (by rw [ite_eq_right hn]; exact hX)))))
      show bit (v (hN c)) + bit (v (hS c)) = frame c .east
      by_cases f1 : frame c .east = 1
      · have u := cl.1 f1 _ (List.mem_singleton.mpr rfl)
        simp only [holds_pos] at u
        rw [f1]
        rcases u with u | u
        · have : bit (v (hN c)) = 1 := by rw [u]; rfl
          omega
        · have : bit (v (hS c)) = 1 := by rw [u]; rfl
          omega
      · by_cases f0 : frame c .east = 0
        · have u := cl.2.1 f0
          rw [unit_sat (u _ (List.mem_cons_self ..)),
            unit_sat (u _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))), f0]
          rfl
        · exact (falseClauses_unsat (cl.2.2 f1 f0)).elim
    | west =>
      show (horizTile cells frame v c).west = frame c .west
      rw [horizTile_west, ite_eq_right hn]

/-- The assignment to the horizontal edges of a placement of tiles. -/
def horizAssign (cells : List Cell) (tile : Cell → WangTile) (x : Cell × Bool) : Bool :=
  if x.1 ∈ cells then (tile x.1).north == 1 else (tile (neighbor x.1 .north)).south == 1

theorem horizAssign_hN {tile : Cell → WangTile} {c : Cell} (hc : c ∈ cells) :
    horizAssign cells tile (hN c) = ((tile c).north == 1) := by
  unfold horizAssign hN
  rw [ite_eq_left hc]

theorem horizAssign_hS {T : List WangTile} {tile : Cell → WangTile}
    (ht : IsWangTiling T (fun c => c ∈ cells) frame tile) {c : Cell} (hc : c ∈ cells) :
    horizAssign cells tile (hS c) = ((tile c).south == 1) := by
  unfold horizAssign hS
  dsimp only
  by_cases hn : neighbor c .south ∈ cells
  · rw [ite_eq_left hn]
    have e : (tile c).south = (tile (neighbor c .south)).north := ((ht c hc).2 .south).1 hn
    rw [e]
  · rw [ite_eq_right hn, neighbor_north_south]

/-- **From a tiling to a satisfying assignment.** -/
theorem sat_of_tiling {tile : Cell → WangTile}
    (ht : IsWangTiling (paletteTiles [0, 1, 6, 12]) (fun c => c ∈ cells) frame tile) :
    TwoSat.Sat (horizAssign cells tile) (horizFormula cells frame) := by
  intro X hX
  obtain ⟨c, hc, hX⟩ := List.mem_flatMap.mp hX
  obtain ⟨hmem, hsides⟩ := ht c hc
  obtain ⟨⟨bn, be, bs, bw⟩, he, hwe⟩ := (mem_palette_0_1_6_12 _).mp hmem
  have eN := horizAssign_hN (tile := tile) hc
  have eS := horizAssign_hS ht hc
  unfold horizClauses at hX
  simp only [List.mem_append] at hX
  rcases hX with (((((hX | hX) | hX) | hX) | hX) | hX)
  · rw [List.mem_singleton] at hX
    subst hX
    simp only [holds_neg, eN, eS, beq_eq_false_iff_ne]
    omega
  · by_cases hw : neighbor c .west ∈ cells
    · rw [ite_eq_left hw] at hX
      obtain ⟨hmw, -⟩ := ht _ hw
      obtain ⟨-, hew, -⟩ := (mem_palette_0_1_6_12 _).mp hmw
      have eNw := horizAssign_hN (tile := tile) hw
      have eSw := horizAssign_hS ht hw
      have hew' : (tile c).west = (tile (neighbor c .west)).east := (hsides .west).1 hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl | rfl <;>
        simp only [holds_neg, eN, eS, eNw, eSw, beq_eq_false_iff_ne] <;> omega
    · rw [ite_eq_right hw] at hX; simp at hX
  · by_cases hw : neighbor c .west ∈ cells
    · rw [ite_eq_left hw] at hX; simp at hX
    · rw [ite_eq_right hw] at hX
      have hfw : (tile c).west = frame c .west := (hsides .west).2 hw
      rcases frameIf_mem hX with ⟨f1, hX⟩ | ⟨-, -, hX⟩ | ⟨f1, f0, -⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
        rcases hX with rfl | rfl <;>
          simp only [unitCl, holds_neg, eN, eS, beq_eq_false_iff_ne, or_self] <;> omega
      · simp at hX
      · omega
  · by_cases he' : neighbor c .east ∈ cells
    · rw [ite_eq_left he'] at hX; simp at hX
    · rw [ite_eq_right he'] at hX
      have hfe : (tile c).east = frame c .east := (hsides .east).2 he'
      rcases frameIf_mem hX with ⟨f1, hX⟩ | ⟨-, f0, hX⟩ | ⟨f1, f0, -⟩
      · rw [List.mem_singleton] at hX
        subst hX
        simp only [holds_pos, eN, eS, beq_iff_eq]
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
        rcases hX with rfl | rfl <;>
          simp only [unitCl, holds_neg, eN, eS, beq_eq_false_iff_ne, or_self] <;> omega
      · omega
  · by_cases hn : neighbor c .north ∈ cells
    · rw [ite_eq_left hn] at hX; simp at hX
    · rw [ite_eq_right hn] at hX
      have hfn : (tile c).north = frame c .north := (hsides .north).2 hn
      rcases frameIf_mem hX with ⟨f1, hX⟩ | ⟨-, f0, hX⟩ | ⟨f1, f0, -⟩
      · rw [List.mem_singleton] at hX
        subst hX
        simp only [unitCl, holds_pos, eN, beq_iff_eq, or_self]
        omega
      · rw [List.mem_singleton] at hX
        subst hX
        simp only [unitCl, holds_neg, eN, beq_eq_false_iff_ne, or_self]
        omega
      · omega
  · by_cases hs : neighbor c .south ∈ cells
    · rw [ite_eq_left hs] at hX; simp at hX
    · rw [ite_eq_right hs] at hX
      have hfs : (tile c).south = frame c .south := (hsides .south).2 hs
      rcases frameIf_mem hX with ⟨f1, hX⟩ | ⟨-, f0, hX⟩ | ⟨f1, f0, -⟩
      · rw [List.mem_singleton] at hX
        subst hX
        simp only [unitCl, holds_pos, eS, beq_iff_eq, or_self]
        omega
      · rw [List.mem_singleton] at hX
        subst hX
        simp only [unitCl, holds_neg, eS, beq_eq_false_iff_ne, or_self]
        omega
      · omega

/-- **The formula in the horizontal edges is satisfiable exactly if the framed set has a tiling
by the palette `0000`, `0001`, `0110`, `1100`.** -/
theorem satisfiable_horizFormula_iff :
    TwoSat.Satisfiable (horizFormula cells frame) ↔
      ∃ tile, IsWangTiling (paletteTiles [0, 1, 6, 12]) (fun c => c ∈ cells) frame tile :=
  ⟨fun ⟨_, hv⟩ => ⟨_, tiling_of_sat hv⟩, fun ⟨_, ht⟩ => ⟨_, sat_of_tiling ht⟩⟩

end Proofs

end Tiling.Wang4
