module

public import Tiling.Wang4.Horiz
import Lean.Elab.Tactic.Omega

/-!
# The palette `0000`, `0001`, `0110`, `1101`: a formula in 2-CNF in the horizontal edges

The tiles of the palette `{0, 1, 6, 13}` are the binary words `nesw` with `e = n + s`,
`n ≤ w` and `w + s ≤ 1` (`mem_palette_0_1_6_13`). As for the palette `{0, 1, 6, 12}`, a tiling is
determined by the colors of the horizontal edges, and the conditions on these colors are, for a
cell `c` with western neighbor `u`: `¬nc ∨ ¬sc`, `¬sc ∨ ¬nu`, `¬sc ∨ ¬su`, and
`¬nc ∨ nu ∨ su`, together with the conditions of the frame. The last condition has three
literals, and it is replaced by a clause with two literals (`horizClauses13`):

* if the north side of `c` is a frame edge, `nc` is the color of the frame, and the condition
  is `nu ∨ su` if this color is `1`, and true otherwise;
* if the cell `c'` above `c` and the cell `u'` above `u` belong to the set, the condition is
  `¬nc ∨ su`: in a tiling, `nc = 1` gives the color `1` on the south side of `c'`, hence the
  color `0` on its west side, which is the east side of `u'`, so that `nu`, the color of the
  south side of `u'`, is `0`;
* if the north side of `u` is a frame edge, `nu` is the color of the frame, and the condition is
  `¬nc ∨ su` if this color is `0`, and true otherwise.

The resulting formula in 2-CNF is satisfiable exactly if the framed set has a tiling
(`satisfiable_horizFormula13_iff`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling

/-- The clauses of the cell `c` for the palette `{0, 1, 6, 13}`. -/
def horizClauses13 (cells : List Cell) (frame : Cell → Side → Nat) (c : Cell) :
    TwoSat.Formula (Cell × Bool) :=
  [((hN c, false), (hS c, false))] ++
  (if neighbor c .west ∈ cells then
    [((hS c, false), (hN (neighbor c .west), false)),
      ((hS c, false), (hS (neighbor c .west), false))] ++
    (if neighbor c .north ∈ cells then
      (if neighbor (neighbor c .west) .north ∈ cells then
        [((hN c, false), (hS (neighbor c .west), true))]
      else frameIf (frame (neighbor c .west) .north) []
        [((hN c, false), (hS (neighbor c .west), true))] [])
    else frameIf (frame c .north)
      [((hN (neighbor c .west), true), (hS (neighbor c .west), true))] [] [])
  else []) ++
  (if neighbor c .west ∈ cells then [] else
    frameIf (frame c .west) [unitCl (hS c) false] [unitCl (hN c) false] (falseClauses (hN c))) ++
  (if neighbor c .east ∈ cells then [] else
    frameIf (frame c .east) [((hN c, true), (hS c, true))]
      [unitCl (hN c) false, unitCl (hS c) false] (falseClauses (hN c))) ++
  (if neighbor c .north ∈ cells then [] else
    frameIf (frame c .north) [unitCl (hN c) true] [unitCl (hN c) false] (falseClauses (hN c))) ++
  (if neighbor c .south ∈ cells then [] else
    frameIf (frame c .south) [unitCl (hS c) true] [unitCl (hS c) false] (falseClauses (hS c)))

/-- The formula in 2-CNF in the horizontal edges for the palette `{0, 1, 6, 13}`. -/
def horizFormula13 (cells : List Cell) (frame : Cell → Side → Nat) :
    TwoSat.Formula (Cell × Bool) :=
  cells.flatMap (horizClauses13 cells frame)

section Proofs

variable {cells : List Cell} {frame : Cell → Side → Nat} {v : Cell × Bool → Bool}

theorem bit_true {b : Bool} (h : b = true) : bit b = 1 := by rw [h]; rfl

theorem bit_false {b : Bool} (h : b = false) : bit b = 0 := by rw [h]; rfl

theorem bit_of_holds_pos {x : Cell × Bool} (h : TwoSat.holds v (x, true) = true) :
    bit (v x) = 1 := bit_true ((holds_pos v x).mp h)

theorem bit_of_holds_neg {x : Cell × Bool} (h : TwoSat.holds v (x, false) = true) :
    bit (v x) = 0 := bit_false ((holds_neg v x).mp h)

/-- The value of an edge fixed by the unit clauses of a frame edge. -/
theorem frame_unit {x : Cell × Bool} {f : Nat}
    (h : ∀ X ∈ frameIf f [unitCl x true] [unitCl x false] (falseClauses x),
      TwoSat.holds v X.1 = true ∨ TwoSat.holds v X.2 = true) :
    bit (v x) = f := by
  have cl := frameIf_holds h
  by_cases f1 : f = 1
  · rw [unit_sat (cl.1 f1 _ (List.mem_singleton.mpr rfl)), f1]; rfl
  · by_cases f0 : f = 0
    · rw [unit_sat (cl.2.1 f0 _ (List.mem_singleton.mpr rfl)), f0]; rfl
    · exact (falseClauses_unsat (cl.2.2 f1 f0)).elim

/-- **From a satisfying assignment to a tiling.** -/
theorem tiling_of_sat13 (hv : TwoSat.Sat v (horizFormula13 cells frame)) :
    IsWangTiling (paletteTiles [0, 1, 6, 13]) (fun c => c ∈ cells) frame
      (horizTile cells frame v) := by
  have clauses : ∀ c ∈ cells, ∀ X ∈ horizClauses13 cells frame c,
      TwoSat.holds v X.1 = true ∨ TwoSat.holds v X.2 = true :=
    fun c hc X hX => hv X (List.mem_flatMap.mpr ⟨c, hc, hX⟩)
  -- the parts of the clauses of a cell
  have parts : ∀ c ∈ cells,
      (∀ X ∈ [((hN c, false), (hS c, false))],
        TwoSat.holds v X.1 = true ∨ TwoSat.holds v X.2 = true) ∧
      (∀ X ∈ (if neighbor c .west ∈ cells then
          [((hS c, false), (hN (neighbor c .west), false)),
            ((hS c, false), (hS (neighbor c .west), false))] ++
          (if neighbor c .north ∈ cells then
            (if neighbor (neighbor c .west) .north ∈ cells then
              [((hN c, false), (hS (neighbor c .west), true))]
            else frameIf (frame (neighbor c .west) .north) []
              [((hN c, false), (hS (neighbor c .west), true))] [])
          else frameIf (frame c .north)
            [((hN (neighbor c .west), true), (hS (neighbor c .west), true))] [] [])
        else []), TwoSat.holds v X.1 = true ∨ TwoSat.holds v X.2 = true) ∧
      (∀ X ∈ (if neighbor c .west ∈ cells then [] else
          frameIf (frame c .west) [unitCl (hS c) false] [unitCl (hN c) false]
            (falseClauses (hN c))), TwoSat.holds v X.1 = true ∨ TwoSat.holds v X.2 = true) ∧
      (∀ X ∈ (if neighbor c .east ∈ cells then [] else
          frameIf (frame c .east) [((hN c, true), (hS c, true))]
            [unitCl (hN c) false, unitCl (hS c) false] (falseClauses (hN c))),
        TwoSat.holds v X.1 = true ∨ TwoSat.holds v X.2 = true) ∧
      (∀ X ∈ (if neighbor c .north ∈ cells then [] else
          frameIf (frame c .north) [unitCl (hN c) true] [unitCl (hN c) false]
            (falseClauses (hN c))), TwoSat.holds v X.1 = true ∨ TwoSat.holds v X.2 = true) ∧
      (∀ X ∈ (if neighbor c .south ∈ cells then [] else
          frameIf (frame c .south) [unitCl (hS c) true] [unitCl (hS c) false]
            (falseClauses (hS c))), TwoSat.holds v X.1 = true ∨ TwoSat.holds v X.2 = true) := by
    intro c hc
    have h := clauses c hc
    unfold horizClauses13 at h
    refine ⟨fun X hX => h X ?_, fun X hX => h X ?_, fun X hX => h X ?_, fun X hX => h X ?_,
      fun X hX => h X ?_, fun X hX => h X ?_⟩ <;> simp only [List.mem_append] <;> simp only [hX] <;>
      simp only [true_or, or_true]
  have nb : ∀ c ∈ cells, bit (v (hN c)) + bit (v (hS c)) ≤ 1 := by
    intro c hc
    have h := (parts c hc).1 _ (List.mem_singleton.mpr rfl)
    simp only [holds_neg] at h
    have := bit_le (v (hN c))
    have := bit_le (v (hS c))
    rcases h with h | h
    · rw [bit_false h]; omega
    · rw [bit_false h]; omega
  intro c hc
  obtain ⟨-, P2, P3, P4, P5, P6⟩ := parts c hc
  have hne := nb c hc
  have bN := bit_le (v (hN c))
  have bS := bit_le (v (hS c))
  -- the west side: n ≤ w and w + s ≤ 1
  have hwest : (horizTile cells frame v c).west ≤ 1 ∧
      bit (v (hN c)) ≤ (horizTile cells frame v c).west ∧
      (horizTile cells frame v c).west + bit (v (hS c)) ≤ 1 := by
    rw [horizTile_west]
    by_cases hw : neighbor c .west ∈ cells
    · rw [ite_eq_left hw]
      rw [ite_eq_left hw] at P2
      have hw1 := nb _ hw
      have bNw := bit_le (v (hN (neighbor c .west)))
      have bSw := bit_le (v (hS (neighbor c .west)))
      have c1 := P2 _ (List.mem_append_left _ (List.mem_cons_self ..))
      have c2 := P2 _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
      simp only [holds_neg] at c1 c2
      have d1 := bit_or_of_false c1
      have d2 := bit_or_of_false c2
      have P2b : ∀ X ∈ (if neighbor c .north ∈ cells then
            (if neighbor (neighbor c .west) .north ∈ cells then
              [((hN c, false), (hS (neighbor c .west), true))]
            else frameIf (frame (neighbor c .west) .north) []
              [((hN c, false), (hS (neighbor c .west), true))] [])
          else frameIf (frame c .north)
            [((hN (neighbor c .west), true), (hS (neighbor c .west), true))] [] []),
          TwoSat.holds v X.1 = true ∨ TwoSat.holds v X.2 = true :=
        fun X hX => P2 X (List.mem_append_right _ hX)
      -- the condition n ≤ w
      have hle : bit (v (hN c)) ≤
          bit (v (hN (neighbor c .west))) + bit (v (hS (neighbor c .west))) := by
        by_cases hn : neighbor c .north ∈ cells
        · rw [ite_eq_left hn] at P2b
          by_cases hu : neighbor (neighbor c .west) .north ∈ cells
          · rw [ite_eq_left hu] at P2b
            have h := P2b _ (List.mem_singleton.mpr rfl)
            simp only [holds_neg, holds_pos] at h
            rcases h with h | h
            · rw [bit_false h]; omega
            · rw [bit_true h]; omega
          · rw [ite_eq_right hu] at P2b
            have hun := frame_unit (by
              have := (parts _ hw).2.2.2.2.1
              rw [ite_eq_right hu] at this
              exact this)
            have cl := frameIf_holds P2b
            by_cases f1 : frame (neighbor c .west) .north = 1
            · rw [hun, f1]; omega
            · by_cases f0 : frame (neighbor c .west) .north = 0
              · have h := cl.2.1 f0 _ (List.mem_singleton.mpr rfl)
                simp only [holds_neg, holds_pos] at h
                rcases h with h | h
                · rw [bit_false h]; omega
                · rw [bit_true h]; omega
              · rw [hun] at bNw
                omega
        · rw [ite_eq_right hn] at P2b
          have hcn := frame_unit (by rw [ite_eq_right hn] at P5; exact P5)
          have cl := frameIf_holds P2b
          by_cases f1 : frame c .north = 1
          · have h := cl.1 f1 _ (List.mem_singleton.mpr rfl)
            simp only [holds_pos] at h
            rcases h with h | h
            · rw [bit_true h]; omega
            · rw [bit_true h]; omega
          · rw [hcn]
            by_cases f0 : frame c .north = 0
            · rw [f0]; omega
            · rw [hcn] at bN; omega
      exact ⟨hw1, hle, by omega⟩
    · rw [ite_eq_right hw]
      rw [ite_eq_right hw] at P3
      have cl := frameIf_holds P3
      by_cases f1 : frame c .west = 1
      · have uS := unit_sat (cl.1 f1 _ (List.mem_singleton.mpr rfl))
        rw [f1, bit_false uS]
        omega
      · by_cases f0 : frame c .west = 0
        · have uN := unit_sat (cl.2.1 f0 _ (List.mem_singleton.mpr rfl))
          rw [f0, bit_false uN]
          omega
        · exact (falseClauses_unsat (cl.2.2 f1 f0)).elim
  refine ⟨(mem_palette_0_1_6_13 _).mpr ⟨⟨bN, by show bit (v (hN c)) + bit (v (hS c)) ≤ 1; omega,
    bS, hwest.1⟩, rfl, hwest.2.1, hwest.2.2⟩, fun s => ⟨fun hn => ?_, fun hn => ?_⟩⟩
  · cases s with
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
  · cases s with
    | north =>
      show bit (v (hN c)) = frame c .north
      exact frame_unit (by rw [ite_eq_right hn] at P5; exact P5)
    | south =>
      show bit (v (hS c)) = frame c .south
      exact frame_unit (by rw [ite_eq_right hn] at P6; exact P6)
    | east =>
      rw [ite_eq_right hn] at P4
      have cl := frameIf_holds P4
      show bit (v (hN c)) + bit (v (hS c)) = frame c .east
      by_cases f1 : frame c .east = 1
      · have u := cl.1 f1 _ (List.mem_singleton.mpr rfl)
        simp only [holds_pos] at u
        rw [f1]
        rcases u with u | u
        · rw [bit_true u] at hne ⊢; omega
        · rw [bit_true u] at hne ⊢; omega
      · by_cases f0 : frame c .east = 0
        · have u := cl.2.1 f0
          rw [unit_sat (u _ (List.mem_cons_self ..)),
            unit_sat (u _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))), f0]
          rfl
        · exact (falseClauses_unsat (cl.2.2 f1 f0)).elim
    | west =>
      show (horizTile cells frame v c).west = frame c .west
      rw [horizTile_west, ite_eq_right hn]

/-- **From a tiling to a satisfying assignment.** -/
theorem sat_of_tiling13 {tile : Cell → WangTile}
    (ht : IsWangTiling (paletteTiles [0, 1, 6, 13]) (fun c => c ∈ cells) frame tile) :
    TwoSat.Sat (horizAssign cells tile) (horizFormula13 cells frame) := by
  intro X hX
  obtain ⟨c, hc, hX⟩ := List.mem_flatMap.mp hX
  obtain ⟨hmem, hsides⟩ := ht c hc
  obtain ⟨⟨bn, be, bs, bw⟩, he, hnw, hws⟩ := (mem_palette_0_1_6_13 _).mp hmem
  have eN := horizAssign_hN (tile := tile) hc
  have eS := horizAssign_hS ht hc
  unfold horizClauses13 at hX
  simp only [List.mem_append] at hX
  rcases hX with (((((hX | hX) | hX) | hX) | hX) | hX)
  · rw [List.mem_singleton] at hX
    subst hX
    simp only [holds_neg, eN, eS, beq_eq_false_iff_ne]
    omega
  · by_cases hw : neighbor c .west ∈ cells
    · rw [ite_eq_left hw, List.mem_append] at hX
      obtain ⟨hmw, hsw⟩ := ht _ hw
      obtain ⟨⟨bnw, bew, bsw, bww⟩, hew, -, -⟩ := (mem_palette_0_1_6_13 _).mp hmw
      have eNw := horizAssign_hN (tile := tile) hw
      have eSw := horizAssign_hS ht hw
      have hwe : (tile c).west = (tile (neighbor c .west)).east := (hsides .west).1 hw
      rcases hX with hX | hX
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
        rcases hX with rfl | rfl <;>
          simp only [holds_neg, eS, eNw, eSw, beq_eq_false_iff_ne] <;> omega
      · by_cases hn : neighbor c .north ∈ cells
        · rw [ite_eq_left hn] at hX
          by_cases hu : neighbor (neighbor c .west) .north ∈ cells
          · rw [ite_eq_left hu, List.mem_singleton] at hX
            subst hX
            -- the cells above `c` and above its western neighbor
            obtain ⟨hmc', -⟩ := ht _ hn
            obtain ⟨-, -, -, hwsc'⟩ := (mem_palette_0_1_6_13 _).mp hmc'
            obtain ⟨hmu', -⟩ := ht _ hu
            obtain ⟨⟨-, -, -, -⟩, heu', -, -⟩ := (mem_palette_0_1_6_13 _).mp hmu'
            have hcn : (tile c).north = (tile (neighbor c .north)).south := (hsides .north).1 hn
            have hun : (tile (neighbor c .west)).north =
                (tile (neighbor (neighbor c .west) .north)).south := (hsw .north).1 hu
            have hgeo : neighbor (neighbor c .north) .west = neighbor (neighbor c .west) .north := by
              obtain ⟨x, y⟩ := c
              rfl
            have hc'w : (tile (neighbor c .north)).west =
                (tile (neighbor (neighbor c .west) .north)).east := by
              have := ((ht _ hn).2 .west).1 (by rw [hgeo]; exact hu)
              rw [hgeo] at this
              exact this
            simp only [holds_neg, holds_pos, eN, eSw, beq_eq_false_iff_ne, beq_iff_eq]
            omega
          · rw [ite_eq_right hu] at hX
            rcases frameIf_mem hX with ⟨-, hX⟩ | ⟨-, f0, hX⟩ | ⟨-, -, hX⟩
            · simp at hX
            · rw [List.mem_singleton] at hX
              subst hX
              have hfu : (tile (neighbor c .west)).north = frame (neighbor c .west) .north :=
                (hsw .north).2 hu
              simp only [holds_neg, holds_pos, eN, eSw, beq_eq_false_iff_ne, beq_iff_eq]
              omega
            · simp at hX
        · rw [ite_eq_right hn] at hX
          rcases frameIf_mem hX with ⟨f1, hX⟩ | ⟨-, -, hX⟩ | ⟨-, -, hX⟩
          · rw [List.mem_singleton] at hX
            subst hX
            have hfn : (tile c).north = frame c .north := (hsides .north).2 hn
            simp only [holds_pos, eNw, eSw, beq_iff_eq]
            omega
          · simp at hX
          · simp at hX
    · rw [ite_eq_right hw] at hX; simp at hX
  · by_cases hw : neighbor c .west ∈ cells
    · rw [ite_eq_left hw] at hX; simp at hX
    · rw [ite_eq_right hw] at hX
      have hfw : (tile c).west = frame c .west := (hsides .west).2 hw
      rcases frameIf_mem hX with ⟨f1, hX⟩ | ⟨-, f0, hX⟩ | ⟨f1, f0, -⟩
      · rw [List.mem_singleton] at hX
        subst hX
        simp only [unitCl, holds_neg, eS, beq_eq_false_iff_ne, or_self]
        omega
      · rw [List.mem_singleton] at hX
        subst hX
        simp only [unitCl, holds_neg, eN, beq_eq_false_iff_ne, or_self]
        omega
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
by the palette `0000`, `0001`, `0110`, `1101`.** -/
theorem satisfiable_horizFormula13_iff :
    TwoSat.Satisfiable (horizFormula13 cells frame) ↔
      ∃ tile, IsWangTiling (paletteTiles [0, 1, 6, 13]) (fun c => c ∈ cells) frame tile :=
  ⟨fun ⟨_, hv⟩ => ⟨_, tiling_of_sat13 hv⟩, fun ⟨_, ht⟩ => ⟨_, sat_of_tiling13 ht⟩⟩

end Proofs

end Tiling.Wang4
