module

public import Tiling.Rect.Three
public import Tiling.Wang.Hard
public import Tiling.Grid.Box
public import Tiling.Poly.Closure
public import Tiling.LeastDefs
import Lean.Elab.Tactic.Omega

/-!
# The thresholds are least possible

A number `k` is least possible for a family of tiling problems if some set of `k` tiles gives an
NP-complete problem, while every set of fewer tiles gives a problem that is in P and not
NP-complete (for colors, the number of colors that a set of Wang tiles uses replaces the number of
tiles). Three is least possible for rectangles, five for Wang tiles and two for the colors of
Wang tiles, each if and only if `P ≠ NP`.

This file contains the two small instances that the proof uses (one cell, and
one cell with a frame of color `0`), and the logical part of the argument, stated for any
results on the problems in P and NP that are supplied as hypotheses:

* if `P ≠ NP`, a problem in P is not NP-complete, because a reduction to a problem in P puts a
  language in P;
* if `P = NP`, every language in NP that has a yes-instance and a no-instance is NP-complete,
  because every language in NP is then decided in polynomial time and reduces to it by sending
  its members to the yes-instance and all other words to the no-instance.
-/

@[expose] public section

namespace Tiling

open Complexity

/-- Equality of Wang tiles is decidable. -/
instance : DecidableEq WangTile := fun a b =>
  if h : a.north = b.north ∧ a.east = b.east ∧ a.south = b.south ∧ a.west = b.west then
    isTrue (by cases a; cases b; simp_all)
  else isFalse (by intro e; subst e; exact h ⟨rfl, rfl, rfl, rfl⟩)

/-! ## One cell -/

/-- The word that describes the single cell `(1, 1)`: the bit at position `10 = 2 · pair 1 1`. -/
def unitCellWord : List Bool := List.ofFn (fun i : Fin 11 => decide (i.val = 10))

theorem pair_eq_five {x y : Nat} (hx : 1 ≤ x) (hy : 1 ≤ y) : pair x y = 5 ↔ x = 1 ∧ y = 1 := by
  unfold pair
  constructor
  · intro h
    have hs : x + y ≤ 2 := by
      false_or_by_contra
      have h3 : 3 * 3 ≤ (x + y) * (x + y) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have : x + y = 2 := by omega
    rw [this] at h
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

theorem wordCells_unitCellWord (c : Cell) : wordCells unitCellWord c ↔ c = (1, 1) := by
  unfold wordCells unitCellWord
  rw [List.getElem?_ofFn]
  constructor
  · rintro ⟨h1, h2, h⟩
    split at h
    · simp only [Option.some.injEq, decide_eq_true_eq] at h
      have hp : pair c.1.toNat c.2.toNat = 5 := by omega
      have := (pair_eq_five (by omega) (by omega)).mp hp
      ext <;> omega
    · simp at h
  · rintro rfl
    refine ⟨by decide, by decide, ?_⟩
    rfl

theorem isRegion_unitCell : IsRegion (fun c => c = ((1 : Int), (1 : Int))) := by
  apply isRegion_of_ranks (fun c => c = ((1 : Int), (1 : Int))) 2
    (by intro c hc; rw [hc]; decide) (1, 1) rfl (fun _ => 0) (fun c => c.1.toNat + c.2.toNat)
  · intro c hc hne
    exact absurd hc hne
  · intro c hbox hc h0
    unfold InBox at hbox
    obtain ⟨x, y⟩ := c
    simp only at hbox
    have hc' : ¬ (x = 1 ∧ y = 1) := fun ⟨e1, e2⟩ => hc (by rw [e1, e2])
    have h0' : ¬ (x = 0 ∧ y = 0) := fun ⟨e1, e2⟩ => h0 (by rw [e1, e2])
    by_cases hx : x = 0
    · refine ⟨(x, y - 1), ⟨by omega, by omega, by omega, by omega⟩, ?_, ?_, ?_⟩
      · intro h; simp only [Prod.mk.injEq] at h; omega
      · unfold Adjacent; omega
      · simp only; omega
    · by_cases hy : y = 0 ∨ (y = 2 ∧ x = 1)
      · refine ⟨(x - 1, y), ⟨by omega, by omega, by omega, by omega⟩, ?_, ?_, ?_⟩
        · intro h; simp only [Prod.mk.injEq] at h; omega
        · unfold Adjacent; omega
        · simp only; omega
      · refine ⟨(x, y - 1), ⟨by omega, by omega, by omega, by omega⟩, ?_, ?_, ?_⟩
        · intro h; simp only [Prod.mk.injEq] at h; omega
        · unfold Adjacent; omega
        · simp only; omega

/-- The word of the single cell is a yes-instance for the unit square. -/
theorem rectTiling_unitCellWord : RectTiling [(1, 1)] unitCellWord := by
  have hS : wordCells unitCellWord = fun c => c = ((1 : Int), (1 : Int)) :=
    funext fun c => propext (wordCells_unitCellWord c)
  refine ⟨hS ▸ isRegion_unitCell, [(1, 1, ((1 : Int), (1 : Int)))], ?_, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    simp
  · simp
  · intro c
    rw [wordCells_unitCellWord]
    simp only [List.mem_singleton, InRect, exists_eq_left]
    constructor
    · rintro rfl; omega
    · intro h; ext <;> simp only at h ⊢ <;> omega

theorem not_isRegion_nil : ¬ IsRegion (wordCells []) := by
  rintro ⟨⟨c, hc⟩, _⟩
  simp [wordCells] at hc

/-- The empty word is a no-instance for every set of rectangles. -/
theorem not_rectTiling_nil (sizes : List (Nat × Nat)) : ¬ RectTiling sizes [] :=
  fun h => not_isRegion_nil h.1

/-- The empty word is a no-instance for every set of Wang tiles. -/
theorem not_wangTiling_nil (T : List WangTile) : ¬ WangTiling T [] :=
  fun h => not_isRegion_nil h.1

/-! ## One cell with a frame -/

/-- The positions of the marks of color `0` on the four sides of the cell `(1, 1)`. -/
def unitFramePositions : List Nat := [10, 61, 109, 253, 589]

/-- The word that describes the single cell `(1, 1)` with the color `0` on all four sides. -/
def unitFrameWord : List Bool := List.ofFn (fun i : Fin 590 => decide (i.val ∈ unitFramePositions))

theorem unitFrameWord_getElem (p : Nat) :
    unitFrameWord[p]? = some true ↔ p ∈ unitFramePositions := by
  unfold unitFrameWord
  rw [List.getElem?_ofFn]
  constructor
  · intro h
    split at h
    · simpa using h
    · simp at h
  · intro h
    have hp : p < 590 := by
      simp only [unitFramePositions, List.mem_cons, List.mem_nil_iff, or_false] at h
      omega
    simp [hp, h]

theorem wordCells_unitFrameWord (c : Cell) : wordCells unitFrameWord c ↔ c = (1, 1) := by
  unfold wordCells
  rw [unitFrameWord_getElem]
  simp only [unitFramePositions, List.mem_cons, List.mem_nil_iff, or_false]
  constructor
  · rintro ⟨h1, h2, h⟩
    have hp : pair c.1.toNat c.2.toNat = 5 := by omega
    have := (pair_eq_five (by omega) (by omega)).mp hp
    ext <;> omega
  · rintro rfl
    exact ⟨by decide, by decide, by decide⟩

theorem wordMarks_unitFrameWord (d : Side) (k : Nat) :
    wordMarks unitFrameWord ((1 : Int), (1 : Int)) d k ↔ k = 0 := by
  unfold wordMarks
  rw [unitFrameWord_getElem]
  have hp11 : pair (1 : Int).toNat (1 : Int).toNat = 5 := rfl
  rw [hp11]
  constructor
  · intro h
    by_cases hk : k < 4
    · revert h
      revert hk
      revert k
      cases d <;> decide
    · exfalso
      have hq : 16 ≤ pair d.index k := by
        unfold pair
        have : 4 * 4 ≤ (d.index + k) * (d.index + k) := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hbig : 589 < 2 * pair 5 (pair d.index k) + 1 := by
        unfold pair at hq ⊢
        have : 21 * 21 ≤ (5 + ((d.index + k) * (d.index + k) + d.index)) *
            (5 + ((d.index + k) * (d.index + k) + d.index)) := Nat.mul_le_mul (by omega) (by omega)
        omega
      simp only [unitFramePositions, List.mem_cons, List.mem_nil_iff, or_false] at h
      omega
  · rintro rfl
    cases d <;> decide

/-- The word of the single cell with the frame of color `0` is a yes-instance for the tile
`0000`. -/
theorem wangTiling_unitFrameWord : WangTiling [⟨0, 0, 0, 0⟩] unitFrameWord := by
  have hS : wordCells unitFrameWord = fun c => c = ((1 : Int), (1 : Int)) :=
    funext fun c => propext (wordCells_unitFrameWord c)
  have hnb : ∀ d : Side, neighbor ((1 : Int), (1 : Int)) d ≠ ((1 : Int), (1 : Int)) := by
    intro d h
    cases d <;> simp [neighbor] at h
  refine ⟨hS ▸ isRegion_unitCell, fun _ _ => 0, ?_, fun _ => ⟨0, 0, 0, 0⟩, ?_⟩
  · intro c d hc _ k
    rw [hS] at hc
    subst hc
    exact wordMarks_unitFrameWord d k
  · intro c hc
    rw [hS] at hc
    subst hc
    refine ⟨List.mem_singleton_self _, fun d => ⟨?_, fun _ => by cases d <;> rfl⟩⟩
    intro h
    rw [hS] at h
    exact absurd h (hnb d)

/-! ## The logical part -/

section logic

/-- If `P ≠ NP`, no problem in P is NP-complete. -/
theorem not_npComplete_of_inP (hP : ¬ PEqualsNP) {L : Language} (hL : InP L) :
    ¬ NPComplete L := by
  intro hc
  exact hP fun A hA => Poly.InP.of_polyRed hL (hc.2 A hA)

/-- If `P = NP`, every language in NP with a yes-instance and a no-instance is NP-complete. -/
theorem npComplete_of_pEqualsNP (h : PEqualsNP) {L : Language} (hL : InNP L) {y n : Word}
    (hy : L y) (hn : ¬ L n) : NPComplete L :=
  ⟨hL, fun A hA => Poly.polyRed_of_inP (h A hA) hy hn⟩

theorem usesColors_two_fiveTiles : UsesColors fiveTiles 2 := by
  refine ⟨[0, 1], by decide, rfl, ?_⟩
  intro c
  constructor
  · intro hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨⟨0, 0, 0, 0⟩, List.mem_cons_self, .north, rfl⟩
    · exact ⟨⟨1, 1, 1, 0⟩, by simp [fiveTiles], .north, rfl⟩
  · rintro ⟨t, ht, d, rfl⟩
    have := fiveTiles_two_colors_each_side.1 t ht d
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    omega

theorem usesColors_one_tile : UsesColors [⟨0, 0, 0, 0⟩] 1 := by
  refine ⟨[0], by decide, rfl, ?_⟩
  intro c
  constructor
  · intro hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact ⟨⟨0, 0, 0, 0⟩, List.mem_singleton_self _, .north, rfl⟩
  · rintro ⟨t, ht, d, rfl⟩
    simp only [List.mem_singleton] at ht
    subst ht
    cases d <;> simp [WangTile.color]

/-- A set of Wang tiles that uses fewer than two colors shows one color on the north side. -/
theorem constant_north_of_usesColors {T : List WangTile} {j : Nat} (h : UsesColors T j)
    (hj : j < 2) : ∃ k, ∀ t ∈ T, t.color .north = k := by
  obtain ⟨cs, _, hlen, hcs⟩ := h
  match cs, hlen with
  | [], _ =>
    refine ⟨0, fun t ht => ?_⟩
    have := (hcs (t.color .north)).mpr ⟨t, ht, .north, rfl⟩
    simp at this
  | [c], _ =>
    refine ⟨c, fun t ht => ?_⟩
    have := (hcs (t.color .north)).mpr ⟨t, ht, .north, rfl⟩
    simpa using this
  | _ :: _ :: _, h2 => simp at h2; omega

/-- **The thresholds are least possible**, from the results on the problems in P and NP: three
for rectangles, five for Wang tiles and two for colors are least possible exactly if `P ≠ NP`,
and if `P ≠ NP`, every set of Wang tiles with an NP-hard problem shows at least two colors on
each of its four sides. -/
theorem leastPossible_of
    (hRect3 : NPComplete (RectTiling threeRectangles))
    (hRect2 : ∀ sizes : List (Nat × Nat), sizes.length ≤ 2 → InP (RectTiling sizes))
    (hWang4 : ∀ T : List WangTile, T.length ≤ 4 → InP (WangTiling T))
    (hSide : ∀ (T : List WangTile) (d : Side) (k : Nat), (∀ t ∈ T, t.color d = k) →
      InP (WangTiling T)) :
    ((¬ PEqualsNP ↔ LeastRectangles 3) ∧ (¬ PEqualsNP ↔ LeastWangTiles 5) ∧
      (¬ PEqualsNP ↔ LeastColors 2)) ∧
    (¬ PEqualsNP → ∀ T : List WangTile, NPHard (WangTiling T) →
      ∀ d : Side, ∃ t ∈ T, ∃ t' ∈ T, t.color d ≠ t'.color d) := by
  have hunitRect : PEqualsNP → NPComplete (RectTiling [(1, 1)]) := fun h =>
    npComplete_of_pEqualsNP h (rectTiling_inNP _) rectTiling_unitCellWord
      (not_rectTiling_nil _)
  have hunitWang : PEqualsNP → NPComplete (WangTiling [⟨0, 0, 0, 0⟩]) := fun h =>
    npComplete_of_pEqualsNP h (wangTiling_inNP _) wangTiling_unitFrameWord
      (not_wangTiling_nil _)
  refine ⟨⟨⟨fun hP => ⟨⟨threeRectangles, by decide, rfl, by decide, hRect3⟩, fun sizes hs =>
      ⟨hRect2 sizes (by omega), not_npComplete_of_inP hP (hRect2 sizes (by omega))⟩⟩,
    fun hL hP => (hL.2 [(1, 1)] (by decide)).2 (hunitRect hP)⟩,
    ⟨fun hP => ⟨⟨fiveTiles, by decide, rfl, fiveTiles_np_complete⟩, fun T hT =>
      ⟨hWang4 T (by omega), not_npComplete_of_inP hP (hWang4 T (by omega))⟩⟩,
    fun hL hP => (hL.2 [⟨0, 0, 0, 0⟩] (by decide)).2 (hunitWang hP)⟩,
    ⟨fun hP => ⟨⟨fiveTiles, usesColors_two_fiveTiles, fiveTiles_np_complete⟩, fun T j hj hj2 =>
      have hT : InP (WangTiling T) := by
        obtain ⟨k, hk⟩ := constant_north_of_usesColors hj hj2
        exact hSide T .north k hk
      ⟨hT, not_npComplete_of_inP hP hT⟩⟩,
    fun hL hP => (hL.2 [⟨0, 0, 0, 0⟩] 1 usesColors_one_tile (by decide)).2 (hunitWang hP)⟩⟩, ?_⟩
  intro hP T hT d
  false_or_by_contra
  rename_i hne
  have hconstd : ∃ k, ∀ t ∈ T, t.color d = k := by
    cases T with
    | nil => exact ⟨0, fun t ht => by simp at ht⟩
    | cons t₀ T =>
      refine ⟨t₀.color d, fun t ht => ?_⟩
      false_or_by_contra
      rename_i hne'
      exact hne ⟨t, ht, t₀, List.mem_cons_self, hne'⟩
  obtain ⟨k, hk⟩ := hconstd
  exact hP fun A hA => Poly.InP.of_polyRed (hSide T d k hk) (hT A hA)

end logic

end Tiling
