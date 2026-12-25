module

public import Tiling.Topo.Parity
import Lean.Elab.Tactic.Omega

/-!
# The corner lemma

Two disjoint sets of cells cannot both hold together across the same corner: if one set joins
the two cells of one diagonal at a corner, the other set cannot join the two cells of the other
diagonal (`not_crossing_diagonals`). The proof closes the path of the first set through one cell
of the other diagonal and compares the parities of the two ends of the path of the second set.

For a region `R`, the region and its complement are disjoint connected sets. Hence the four
cells at a corner are never in a diagonal position (`region_no_diagonal`,
`region_no_antidiagonal`): if two cells of `R` share only a corner, one of the two other cells
at this corner belongs to `R` (`region_corner`), and the same holds for the complement of `R`
(`region_corner_compl`).
-/

@[expose] public section

namespace Tiling.Topo

open Tiling

/-- The number of steps of a list between two cells, split at the first step. -/
theorem crossings_cons_cons (a b : Int × Int) (l : List (Int × Int)) (u v : Int × Int) :
    crossings (a :: b :: l) u v =
      crossings (b :: l) u v + (if across u v (a, b) then 1 else 0) := by
  unfold crossings
  rw [steps_cons_cons, List.countP_cons]

/-- **Crossing diagonals.** Let `A` and `B` be disjoint sets of cells. If `A` joins the cell
`(x + 1, y + 1)` to the cell `(x, y)`, then `B` does not join the cell `(x + 1, y)` to the cell
`(x, y + 1)`. -/
theorem not_crossing_diagonals (A B : Cell → Prop) (hAB : ∀ c, A c → ¬ B c) (x y : Int)
    (ha₂ : A (x + 1, y + 1)) (hA : Joined A (x + 1, y + 1) (x, y))
    (hb₁ : B (x + 1, y)) (hB : Joined B (x + 1, y) (x, y + 1)) : False := by
  obtain ⟨π, hlast, hwalk, hmem⟩ := Joined.exists_walk hA
  have ha₁ : A (x, y) := Joined.mem_of_mem hA A (fun _ h => h) ha₂
  -- the closed walk `(x, y) → (x + 1, y) → (x + 1, y + 1) → ⋯ → (x, y)`
  have hW : IsClosed ((x, y) :: (x + 1, y) :: (x + 1, y + 1) :: π) := by
    unfold IsClosed
    rw [List.getLast?_cons_cons, List.getLast?_cons_cons, hlast]
    rfl
  have hw : IsWalk ((x, y) :: (x + 1, y) :: (x + 1, y + 1) :: π) := by
    apply IsWalk.cons (by unfold Adjacent; omega)
    apply IsWalk.cons (by unfold Adjacent; omega)
    exact hwalk
  have hb₁π : (x + 1, y) ∉ ((x + 1, y + 1) :: π) := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · simp only [Prod.mk.injEq] at h; omega
    · exact hAB _ (hmem _ h) hb₁
  -- cells of `B` other than `(x + 1, y)` are off the walk
  have hT : ∀ c, (B c ∧ c ≠ (x + 1, y)) →
      c ∉ ((x, y) :: (x + 1, y) :: (x + 1, y + 1) :: π) := by
    rintro c ⟨hc, hne⟩ h
    simp only [List.mem_cons] at h
    rcases h with h | h | h | h
    · exact hAB _ ha₁ (h ▸ hc)
    · exact hne h
    · exact hAB _ ha₂ (h ▸ hc)
    · exact hAB _ (hmem _ h) hc
  have hb₂ne : ((x, y + 1) : Cell) ≠ (x + 1, y) := by
    simp only [ne_eq, Prod.mk.injEq]; omega
  obtain ⟨e, hadj, he, hpath⟩ := Joined.last_visit hB hb₂ne
  have heW := hT e ⟨he, (Adjacent.ne hadj).symm⟩
  have hb₂W := hT (x, y + 1) ⟨Joined.mem_of_mem hB B (fun _ h => h) hb₁, hb₂ne⟩
  have hpar := cellPar_joined hW hw hT hpath heW
  -- the parity of `e` is the count at the point `(x + 2, y)`
  have he' : ray ((x, y) :: (x + 1, y) :: (x + 1, y + 1) :: π) (x + 2, y) % 2 =
      cellPar ((x, y) :: (x + 1, y) :: (x + 1, y + 1) :: π) e := by
    obtain ⟨ex, ey⟩ := e
    unfold Adjacent at hadj
    dsimp only at hadj
    rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · -- `e = (x + 1, y + 1)`, a cell of `A`
      exfalso
      have : ((ex, ey) : Cell) = (x + 1, y + 1) := pair_eq (by omega) (by omega)
      rw [this] at he; exact hAB _ ha₂ he
    · -- `e = (x + 1, y - 1)`
      have h3 := (corners_of_not_mem hW hw heW).2.2
      dsimp only at h3
      have : ((ex + 1, ey + 1) : Int × Int) = (x + 2, y) := pair_eq (by omega) (by omega)
      rw [this] at h3; exact h3
    · -- `e = (x + 2, y)`
      have : ((ex, ey) : Int × Int) = (x + 2, y) := pair_eq (by omega) (by omega)
      unfold cellPar; rw [this]
    · -- `e = (x, y)`, a cell of `A`
      exfalso
      have : ((ex, ey) : Cell) = (x, y) := pair_eq (by omega) (by omega)
      rw [this] at he; exact hAB _ ha₁ he
  -- the parity of `(x, y + 1)` is the count at the point `(x + 1, y + 1)`
  have hb₂' := (corners_of_not_mem hW hw hb₂W).1
  dsimp only at hb₂'
  -- the counts at the corners around the point `(x + 1, y + 1)`
  have e1 := ray_east ((x, y) :: (x + 1, y) :: (x + 1, y + 1) :: π) (x + 1) (y + 1)
  have e2 := ray_south hW hw (x + 2) y
  have c1 : crossings ((x, y) :: (x + 1, y) :: (x + 1, y + 1) :: π) (x + 1, y + 1 - 1)
      (x + 1, y + 1) = 1 := by
    have e : ((x + 1, y + 1 - 1) : Int × Int) = (x + 1, y) := pair_eq rfl (by omega)
    rw [e, crossings_cons_cons, crossings_cons_cons, crossings_eq_zero_left hb₁π]
    have h1 : across (x + 1, y) (x + 1, y + 1) ((x + 1, y), (x + 1, y + 1)) = true := by
      unfold across; exact decide_eq_true (Or.inl ⟨rfl, rfl⟩)
    have h2 : across (x + 1, y) (x + 1, y + 1) ((x, y), (x + 1, y)) = false := by
      unfold across; apply decide_eq_false; simp only [Prod.mk.injEq]; omega
    rw [h1, h2]; rfl
  have c2 : crossings ((x, y) :: (x + 1, y) :: (x + 1, y + 1) :: π) (x + 2 - 1, y)
      (x + 2, y) = 0 := by
    have e : ((x + 2 - 1, y) : Int × Int) = (x + 1, y) := pair_eq (by omega) rfl
    rw [e, crossings_cons_cons, crossings_cons_cons, crossings_eq_zero_left hb₁π]
    have h1 : across (x + 1, y) (x + 2, y) ((x + 1, y), (x + 1, y + 1)) = false := by
      unfold across; apply decide_eq_false; simp only [Prod.mk.injEq]; omega
    have h2 : across (x + 1, y) (x + 2, y) ((x, y), (x + 1, y)) = false := by
      unfold across; apply decide_eq_false; simp only [Prod.mk.injEq]; omega
    rw [h1, h2]; rfl
  have e3 : (x + 1 + 1, y + 1) = ((x + 2, y + 1) : Int × Int) := pair_eq (by omega) rfl
  rw [c1, e3] at e1
  rw [c2] at e2
  unfold cellPar at hpar he' hb₂'
  omega

/-- **The corner lemma.** In a region, it is never the case that the cells `(x, y)` and
`(x + 1, y + 1)` belong to the region while the two other cells `(x + 1, y)` and `(x, y + 1)` at
their common corner do not. -/
theorem region_no_diagonal {R : Cell → Prop} (hR : IsRegion R) (x y : Int) :
    ¬ (R (x, y) ∧ R (x + 1, y + 1) ∧ ¬ R (x + 1, y) ∧ ¬ R (x, y + 1)) := by
  rintro ⟨h1, h2, h3, h4⟩
  obtain ⟨_, _, hconn, hcompl⟩ := hR
  exact not_crossing_diagonals R (fun c => ¬ R c) (fun c hc h => h hc) x y h2
    (hconn _ _ h2 h1) h3 (hcompl _ _ h3 h4)

/-- **The corner lemma**, for the other diagonal. In a region, it is never the case that the
cells `(x + 1, y)` and `(x, y + 1)` belong to the region while the two other cells `(x, y)` and
`(x + 1, y + 1)` at their common corner do not. -/
theorem region_no_antidiagonal {R : Cell → Prop} (hR : IsRegion R) (x y : Int) :
    ¬ (R (x + 1, y) ∧ R (x, y + 1) ∧ ¬ R (x, y) ∧ ¬ R (x + 1, y + 1)) := by
  rintro ⟨h1, h2, h3, h4⟩
  obtain ⟨_, _, hconn, hcompl⟩ := hR
  exact not_crossing_diagonals (fun c => ¬ R c) R (fun c hc h => hc h) x y h4
    (hcompl _ _ h4 h3) h1 (hconn _ _ h1 h2)

/-- **The corner lemma for regions.** If two cells of a region share only a corner, then one
of the two other cells at this corner belongs to the region. -/
theorem region_corner {R : Cell → Prop} (hR : IsRegion R) {c d : Cell}
    (h1 : c.1 = d.1 + 1 ∨ d.1 = c.1 + 1) (h2 : c.2 = d.2 + 1 ∨ d.2 = c.2 + 1)
    (hc : R c) (hd : R d) : R (c.1, d.2) ∨ R (d.1, c.2) := by
  obtain ⟨cx, cy⟩ := c
  obtain ⟨dx, dy⟩ := d
  dsimp only at h1 h2 hc hd ⊢
  apply Classical.byContradiction
  intro hn
  have hn1 : ¬ R (cx, dy) := fun h => hn (Or.inl h)
  have hn2 : ¬ R (dx, cy) := fun h => hn (Or.inr h)
  rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;> subst e1 <;> subst e2
  · exact region_no_diagonal hR dx dy ⟨hd, hc, hn1, hn2⟩
  · exact region_no_antidiagonal hR dx cy ⟨hc, hd, hn2, hn1⟩
  · exact region_no_antidiagonal hR cx dy ⟨hd, hc, hn1, hn2⟩
  · exact region_no_diagonal hR cx cy ⟨hc, hd, hn2, hn1⟩

/-- **The corner lemma for complements of regions.** If two cells outside a region share only
a corner, then one of the two other cells at this corner lies outside the region. -/
theorem region_corner_compl {R : Cell → Prop} (hR : IsRegion R) {c d : Cell}
    (h1 : c.1 = d.1 + 1 ∨ d.1 = c.1 + 1) (h2 : c.2 = d.2 + 1 ∨ d.2 = c.2 + 1)
    (hc : ¬ R c) (hd : ¬ R d) : ¬ R (c.1, d.2) ∨ ¬ R (d.1, c.2) := by
  obtain ⟨cx, cy⟩ := c
  obtain ⟨dx, dy⟩ := d
  dsimp only at h1 h2 hc hd ⊢
  apply Classical.byContradiction
  intro hn
  have hn1 : R (cx, dy) := Classical.byContradiction (fun h => hn (Or.inl h))
  have hn2 : R (dx, cy) := Classical.byContradiction (fun h => hn (Or.inr h))
  rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;> subst e1 <;> subst e2
  · exact region_no_antidiagonal hR dx dy ⟨hn1, hn2, hd, hc⟩
  · exact region_no_diagonal hR dx cy ⟨hn2, hn1, hc, hd⟩
  · exact region_no_diagonal hR cx dy ⟨hn1, hn2, hd, hc⟩
  · exact region_no_antidiagonal hR cx cy ⟨hn2, hn1, hc, hd⟩

end Tiling.Topo
