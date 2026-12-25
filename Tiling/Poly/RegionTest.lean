module

public import Tiling.Poly.RegionFix
import Lean.Elab.Tactic.Omega

/-!
# The region test is in P

A binary word `u` of length `n` describes a region if and only if its set has a cell and any two
cells of the box `[0, n]²` of the same kind, both in the set or both outside it, are joined
inside the box by cells of their kind (`isRegion_iff_reach`): the set lies strictly inside the
box, so that its complement in the grid is connected exactly if its complement in the box is.

Both conditions are decided in polynomial time. The first is one formula with bounded
existential quantifiers. For the second, the closure of the relation "reached through cells of
the same kind" is an inflationary fixed point, and one more formula tests whether a pair of
cells of the same kind is absent from it. Hence the language of the words that describe a
region is in P (`regionTest_inP`).
-/

@[expose] public section

namespace Tiling.Poly

open Complexity Complexity.StackTableauEmitter

/-! ## Paths of cells of one kind -/

/-- The cells of the box `[0, |u|]²` of the kind of the cell `c`. -/
def KindSet (u : Word) (c : Cell) (e : Cell) : Prop :=
  InBox u.length e ∧ (wordCells u e ↔ wordCells u c)

/-- A cell that is reached from a cell is joined to it by cells of its kind in the box. -/
theorem joined_of_reach (u : Word) {a b c d : Nat}
    (h : Reach u.length (cellBit u) a b c d) :
    Joined (KindSet u ((a : Int), (b : Int))) ((a : Int), (b : Int)) ((c : Int), (d : Int)) := by
  induction h with
  | refl => exact .refl _
  | @step c d c' d' path adj hc hd same ih =>
    refine .step ih ?_ ⟨?_, ?_⟩
    · unfold NAdj at adj
      unfold Adjacent
      dsimp only
      omega
    · unfold InBox
      dsimp only
      omega
    · rw [wordCells_natCast, wordCells_natCast, same, path.kind]

/-- A cell that is joined to a cell by cells of its kind in the box is reached from it. -/
theorem reach_of_joined (u : Word) {a b : Nat} {e : Cell}
    (h : Joined (KindSet u ((a : Int), (b : Int))) ((a : Int), (b : Int)) e) :
    ∃ c d : Nat, e = ((c : Int), (d : Int)) ∧ Reach u.length (cellBit u) a b c d := by
  induction h with
  | refl => exact ⟨a, b, rfl, .refl⟩
  | @step e e' path adj mem ih =>
    obtain ⟨c, d, rfl, hr⟩ := ih
    obtain ⟨ex, ey⟩ := e'
    obtain ⟨hbox, hkind⟩ := mem
    unfold InBox at hbox
    dsimp only at hbox
    obtain ⟨c', rfl⟩ : ∃ x : Nat, ex = (x : Int) := ⟨ex.toNat, by omega⟩
    obtain ⟨d', rfl⟩ : ∃ y : Nat, ey = (y : Int) := ⟨ey.toNat, by omega⟩
    refine ⟨c', d', rfl, .step hr ?_ (by omega) (by omega) ?_⟩
    · unfold Adjacent at adj
      dsimp only at adj
      unfold NAdj
      omega
    · rw [hr.kind]
      rw [wordCells_natCast, wordCells_natCast] at hkind
      exact Bool.eq_iff_iff.mpr hkind

/-- The same, for two cells with natural coordinates. -/
theorem reach_of_joined' (u : Word) {a b c d : Nat}
    (h : Joined (KindSet u ((a : Int), (b : Int))) ((a : Int), (b : Int))
      ((c : Int), (d : Int))) : Reach u.length (cellBit u) a b c d := by
  obtain ⟨c', d', heq, hr⟩ := reach_of_joined u h
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  dsimp only at h1 h2
  obtain rfl : c = c' := by omega
  obtain rfl : d = d' := by omega
  exact hr

/-- A cell with integer coordinates that are not negative has natural coordinates. -/
theorem exists_natCast_cell (c : Cell) (h1 : 0 ≤ c.1) (h2 : 0 ≤ c.2) :
    ∃ x y : Nat, c = ((x : Int), (y : Int)) := by
  obtain ⟨cx, cy⟩ := c
  dsimp only at h1 h2
  exact ⟨cx.toNat, cy.toNat, by
    rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]⟩

/-! ## Regions and the closure -/

/-- **Regions by reachability in a box.** A word describes a region exactly if its set has a
cell and any two cells of the box `[0, |u|]²` of the same kind are reached from each other
through cells of their kind. -/
theorem isRegion_iff_reach (u : Word) :
    IsRegion (wordCells u) ↔ (∃ x y, cellBit u x y = true) ∧
      ∀ a b c d, a ≤ u.length → b ≤ u.length → c ≤ u.length → d ≤ u.length →
        cellBit u a b = cellBit u c d → Reach u.length (cellBit u) a b c d := by
  have hin := wordCells_bound u
  have h00 : ¬ wordCells u (((0 : Nat) : Int), ((0 : Nat) : Int)) := by
    intro hs
    have := hin _ hs
    dsimp only at this
    omega
  constructor
  · rintro ⟨⟨c0, hc0⟩, _, hconn, hcompl⟩
    constructor
    · have hb := hin c0 hc0
      obtain ⟨x, y, rfl⟩ := exists_natCast_cell c0 (by omega) (by omega)
      exact ⟨x, y, (wordCells_natCast u x y).mp hc0⟩
    · intro a b c d ha hb hc hd hk
      apply reach_of_joined'
      cases hkind : cellBit u a b with
      | true =>
        have hSa : wordCells u ((a : Int), (b : Int)) := (wordCells_natCast u a b).mpr hkind
        have hSc : wordCells u ((c : Int), (d : Int)) :=
          (wordCells_natCast u c d).mpr (hk ▸ hkind)
        apply (hconn _ _ hSa hSc).mono
        intro e he
        have hb := hin e he
        exact ⟨⟨by omega, by omega, by omega, by omega⟩, fun _ => hSa, fun _ => he⟩
      | false =>
        have hSa : ¬ wordCells u ((a : Int), (b : Int)) := by
          rw [wordCells_natCast, hkind]; simp
        have hSc : ¬ wordCells u ((c : Int), (d : Int)) := by
          rw [wordCells_natCast, ← hk, hkind]; simp
        have hb0 : InBox u.length (((0 : Nat) : Int), ((0 : Nat) : Int)) := by
          unfold InBox; dsimp only; omega
        have h1 := joined_corner_of_connected (wordCells u) u.length hin hcompl
          ((a : Int), (b : Int)) (by unfold InBox; dsimp only; omega) hSa
        have h2 := joined_corner_of_connected (wordCells u) u.length hin hcompl
          ((c : Int), (d : Int)) (by unfold InBox; dsimp only; omega) hSc
        apply ((h1.symm ⟨hb0, h00⟩).trans h2).mono
        intro e he
        exact ⟨he.1, fun hs => absurd hs he.2, fun hs => absurd hs hSa⟩
  · rintro ⟨⟨x, y, hxy⟩, hall⟩
    refine ⟨⟨((x : Int), (y : Int)), (wordCells_natCast u x y).mpr hxy⟩,
      ⟨boxCells u.length, fun c hc => (mem_boxCells u.length c).mpr ?_⟩, ?_, ?_⟩
    · have hb := hin c hc
      exact ⟨by omega, by omega, by omega, by omega⟩
    · intro c d hc hd
      have hbc := hin c hc
      have hbd := hin d hd
      obtain ⟨a, b, rfl⟩ := exists_natCast_cell c (by omega) (by omega)
      obtain ⟨c', d', rfl⟩ := exists_natCast_cell d (by omega) (by omega)
      dsimp only at hbc hbd
      have hr := hall a b c' d' (by omega) (by omega) (by omega) (by omega)
        (by rw [(wordCells_natCast u a b).mp hc, (wordCells_natCast u c' d').mp hd])
      apply (joined_of_reach u hr).mono
      intro e he
      exact he.2.mpr hc
    · apply connected_compl_of_box (wordCells u) u.length hin
      intro c hc hcS
      have hc' := hc
      unfold InBox at hc'
      obtain ⟨x', y', rfl⟩ := exists_natCast_cell c hc'.1 hc'.2.2.1
      dsimp only at hc'
      have hk0 : cellBit u 0 0 = false := by simp [cellBit]
      have hk : cellBit u x' y' = false := by
        cases h : cellBit u x' y' with
        | false => rfl
        | true => exact absurd ((wordCells_natCast u x' y').mpr h) hcS
      have hr := hall 0 0 x' y' (Nat.zero_le _) (Nat.zero_le _) (by omega) (by omega)
        (by rw [hk0, hk])
      apply (joined_of_reach u hr).mono
      intro e he
      exact ⟨he.1, fun hs => h00 (he.2.mp hs)⟩

/-! ## Membership in P -/

/-- The words whose set has a cell form a language in P. -/
theorem inP_someCell : InP (fun u => ∃ x y, cellBit u x y = true) := by
  apply inP_of_formula someCellF
  intro u
  rw [eval_someCellF]
  constructor
  · rintro ⟨x, y, h⟩
    unfold cellBit at h
    rw [decide_eq_true_iff] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hlt : 2 * pair x y < u.length := (List.getElem?_eq_some_iff.mp h3).1
    have := pair_ge x y
    exact ⟨x, by omega, y, by omega, h1, h2, h3⟩
  · rintro ⟨x, _, y, _, h1, h2, h3⟩
    refine ⟨x, y, ?_⟩
    unfold cellBit
    rw [decide_eq_true_iff]
    exact ⟨h1, h2, h3⟩

/-- The words with two cells of the box of the same kind that are not reached from each other
form a language in P. -/
theorem inP_unreached : InP (fun u => ∃ a b c d, a ≤ u.length ∧ b ≤ u.length ∧ c ≤ u.length ∧
    d ≤ u.length ∧ cellBit u a b = cellBit u c d ∧ ¬ Reach u.length (cellBit u) a b c d) := by
  have h1 : InP (fun w : Word => missF.eval w (extend 0 (fun _ => w.length))) :=
    inP_of_formula missF (fun _ => Iff.rfl)
  exact InP.congr (InP.comp h1 polyTime_reachFix) (fun u => reachFix_miss u 0)

/-- **The region test is in P**: there is a polynomial-time algorithm that decides whether a
binary word describes a region. -/
theorem regionTest_inP : InP (fun u => IsRegion (wordCells u)) := by
  apply InP.congr (InP.and inP_someCell (InP.compl inP_unreached))
  intro u
  rw [isRegion_iff_reach]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a b c d ha hb hc hd hk => ?_⟩
    apply Classical.byContradiction
    intro hno
    exact h2 ⟨a, b, c, d, ha, hb, hc, hd, hk, hno⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro ⟨a, b, c, d, ha, hb, hc, hd, hk, hno⟩
    exact hno (h2 a b c d ha hb hc hd hk)

end Tiling.Poly
