module

public import Tiling.Topo.Rows
import Lean.Elab.Tactic.Omega

/-!
# Rows separate a region

Let `r` be a row of a region `R`. Two cells of `R` that lie directly above or below cells of `r`
and are joined by a path in `R` that avoids `r` lie in the same line, and all cells between
them belong to `R` (`same_row_of_joined`). Hence two distinct rows that overlap `r` are not
joined in `R` without `r` (`rows_separated`): every row separates its neighbors from each other.

The proof closes the path through the row `r` to a closed walk in `R` and counts the steps of
this walk that cross a segment of the upper or the lower side of `r` whose two ends are corners
of cells outside `R`. By the Jordan property this number is even (`vcross_even`). On the other
hand, the only steps that can cross a side of `r` are the step that enters the row and the step
that leaves it (`row_crossings`).
-/

@[expose] public section

namespace Tiling.Topo

open Tiling

/-- The point `p` is a corner of the cell `c`. -/
def IsCorner (p : Point) (c : Cell) : Prop :=
  (p.1 = c.1 ∨ p.1 = c.1 + 1) ∧ (p.2 = c.2 ∨ p.2 = c.2 + 1)

section jordan

variable {W : List (Int × Int)} (hW : IsClosed W) (hw : IsWalk W) (S : Cell → Prop)
  (hWS : ∀ c ∈ W, S c) (hfin : ∃ cells : List Cell, ∀ c, S c → c ∈ cells)
  (hcompl : Connected (fun c => ¬ S c))
include hW hw hWS hfin hcompl

/-- The Jordan property at a corner: for a closed walk in a finite set `S` with connected
complement, the count at every corner of a cell outside `S` is even. -/
theorem ray_even_of_corner {c : Cell} (hc : ¬ S c) {p : Point} (hp : IsCorner p c) :
    ray W p % 2 = 0 := by
  have h := ray_corners_eq_zero hW hw S hWS hfin hcompl hc
  obtain ⟨px, py⟩ := p
  obtain ⟨cx, cy⟩ := c
  unfold IsCorner at hp
  dsimp only at hp h
  rcases hp with ⟨h1 | h1, h2 | h2⟩ <;> subst h1 <;> subst h2
  · exact h.1
  · exact h.2.2.1
  · exact h.2.1
  · exact h.2.2.2

/-- **Even crossings.** A closed walk in a finite set `S` with connected complement crosses a
horizontal segment whose two ends are corners of cells outside `S` an even number of times. -/
theorem vcross_even {Y X₀ X₁ : Int} (h : X₀ ≤ X₁) {c₀ c₁ : Cell} (hc₀ : ¬ S c₀) (hc₁ : ¬ S c₁)
    (hp₀ : IsCorner (X₀, Y) c₀) (hp₁ : IsCorner (X₁, Y) c₁) :
    (steps W).countP (vcross Y X₀ X₁) % 2 = 0 := by
  have e := ray_range W Y X₀ X₁ h
  have e0 := ray_even_of_corner hW hw S hWS hfin hcompl hc₀ hp₀
  have e1 := ray_even_of_corner hW hw S hWS hfin hcompl hc₁ hp₁
  omega

end jordan

/-- **Crossings of the sides of a row.** Let `r` be a row of a finite set `R` with connected
complement, and let `a` and `b` be cells of `R` directly above or below cells of `r` that are
joined in `R` without `r`. For a segment of the upper or the lower side of `r` whose two ends
are corners of cells outside `R`, the step from `a` into the row crosses the segment if and only
if the step from `b` into the row does. -/
theorem row_crossings {R : Cell → Prop} (hfin : ∃ cells : List Cell, ∀ c, R c → c ∈ cells)
    (hcompl : Connected (fun c => ¬ R c)) {r : Row} (hr : IsRowOf R r) {a b : Cell}
    (ha1 : r.x0 ≤ a.1) (ha2 : a.1 ≤ r.x1) (hb1 : r.x0 ≤ b.1) (hb2 : b.1 ≤ r.x1)
    (hay : a.2 + 1 = r.y ∨ a.2 = r.y + 1) (hby : b.2 + 1 = r.y ∨ b.2 = r.y + 1)
    (hRa : R a) (hj : Joined (fun c => R c ∧ ¬ r.Mem c) a b)
    {Y X₀ X₁ : Int} (hY : Y = r.y ∨ Y = r.y + 1) (h0 : r.x0 ≤ X₀) (h01 : X₀ ≤ X₁)
    (h1 : X₁ ≤ r.x1 + 1) {c₀ c₁ : Cell} (hc₀ : ¬ R c₀) (hc₁ : ¬ R c₁)
    (hp₀ : IsCorner (X₀, Y) c₀) (hp₁ : IsCorner (X₁, Y) c₁) :
    (X₀ ≤ a.1 ∧ a.1 < X₁ ∧ (a.2 < Y ↔ Y ≤ r.y)) ↔
      (X₀ ≤ b.1 ∧ b.1 < X₁ ∧ (b.2 < Y ↔ Y ≤ r.y)) := by
  obtain ⟨π, hπlast, hπwalk, hπmem⟩ := Joined.exists_walk hj
  have hbr : r.Mem (b.1, r.y) := ⟨rfl, hb1, hb2⟩
  have har : r.Mem (a.1, r.y) := ⟨rfl, ha1, ha2⟩
  obtain ⟨l, hllast, hlwalk, hlmem⟩ := Joined.exists_walk (Row.joined r hbr har)
  have haR : R a ∧ ¬ r.Mem a := ⟨hRa, fun h => by unfold Row.Mem at h; omega⟩
  have hπR : ∀ c ∈ a :: π, R c ∧ ¬ r.Mem c := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact haR
    · exact hπmem c hc
  have hlr : ∀ c ∈ (b.1, r.y) :: l, r.Mem c := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hbr
    · exact hlmem c hc
  -- the closed walk: from `a` to `b`, into the row, along the row, and back to `a`
  have hclosed : IsClosed ((a :: π) ++ (((b.1, r.y) :: l) ++ [a])) := by
    unfold IsClosed
    rw [List.getLast?_append, List.getLast?_append]
    rfl
  have hadj_b : Adjacent b (b.1, r.y) := by unfold Adjacent; dsimp only; omega
  have hadj_a : Adjacent (a.1, r.y) a := by unfold Adjacent; dsimp only; omega
  have hwalk : IsWalk ((a :: π) ++ (((b.1, r.y) :: l) ++ [a])) := by
    apply IsWalk.join hπlast hπwalk
    rw [← List.cons_append]
    apply IsWalk.join (x := b) (by rfl) (IsWalk.singleton b)
    apply IsWalk.cons hadj_b
    apply IsWalk.join hllast hlwalk
    exact IsWalk.cons hadj_a (IsWalk.singleton a)
  have hmem : ∀ c ∈ (a :: π) ++ (((b.1, r.y) :: l) ++ [a]), R c := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact (hπR c hc).1
    · rcases List.mem_append.mp hc with hc | hc
      · exact hr.mem (hlr c hc)
      · rw [List.mem_singleton] at hc; rw [hc]; exact hRa
  have hsteps : steps ((a :: π) ++ (((b.1, r.y) :: l) ++ [a])) =
      steps (a :: π) ++ ((b, (b.1, r.y)) :: (steps ((b.1, r.y) :: l) ++ [((a.1, r.y), a)])) := by
    rw [steps_join hπlast, List.cons_append, steps_cons_cons, ← List.cons_append,
      steps_join hllast]
    rfl
  have heven := vcross_even hclosed hwalk R hmem hfin hcompl h01 hc₀ hc₁ hp₀ hp₁
  have z1 : (steps (a :: π)).countP (vcross Y X₀ X₁) = 0 := by
    apply countP_eq_zero'
    intro s hs
    have hm := mem_of_mem_steps hs
    have n1 := (hπR _ hm.1).2
    have n2 := (hπR _ hm.2).2
    unfold vcross
    apply decide_eq_false
    unfold Row.Mem at n1 n2
    omega
  have z2 : (steps ((b.1, r.y) :: l)).countP (vcross Y X₀ X₁) = 0 := by
    apply countP_eq_zero'
    intro s hs
    have hm := mem_of_mem_steps hs
    have n1 := hlr _ hm.1
    have n2 := hlr _ hm.2
    unfold vcross
    apply decide_eq_false
    unfold Row.Mem at n1 n2
    omega
  rw [hsteps, List.countP_append, List.countP_cons, List.countP_append, List.countP_cons,
    List.countP_nil, z1, z2] at heven
  have hb' : vcross Y X₀ X₁ (b, (b.1, r.y)) = true ↔
      (X₀ ≤ b.1 ∧ b.1 < X₁ ∧ (b.2 < Y ↔ Y ≤ r.y)) := by
    unfold vcross
    rw [decide_eq_true_iff]
    dsimp only
    constructor
    · intro h; refine ⟨by omega, by omega, ?_⟩; constructor <;> intro <;> omega
    · rintro ⟨h2, h3, h4⟩; refine ⟨rfl, h2, h3, ?_⟩
      by_cases h5 : Y ≤ r.y
      · have := h4.mpr h5; omega
      · have : ¬ b.2 < Y := fun h => h5 (h4.mp h); omega
  have ha' : vcross Y X₀ X₁ ((a.1, r.y), a) = true ↔
      (X₀ ≤ a.1 ∧ a.1 < X₁ ∧ (a.2 < Y ↔ Y ≤ r.y)) := by
    unfold vcross
    rw [decide_eq_true_iff]
    dsimp only
    constructor
    · intro h; refine ⟨by omega, by omega, ?_⟩; constructor <;> intro <;> omega
    · rintro ⟨h2, h3, h4⟩; refine ⟨rfl, h2, h3, ?_⟩
      by_cases h5 : Y ≤ r.y
      · have := h4.mpr h5; omega
      · have : ¬ a.2 < Y := fun h => h5 (h4.mp h); omega
  rw [← ha', ← hb']
  cases h3 : vcross Y X₀ X₁ ((a.1, r.y), a) <;> cases h4 : vcross Y X₀ X₁ (b, (b.1, r.y)) <;>
    simp [h3, h4] at heven ⊢

/-- **Cells joined around a row lie in one row.** Let `r` be a row of a region `R`, and let `a`
and `b` be cells of `R` directly above or below cells of `r`. If `a` and `b` are joined in `R`
without `r`, they lie in the same line and all cells between them belong to `R`. -/
theorem same_row_of_joined {R : Cell → Prop} (hR : IsRegion R) {r : Row} (hr : IsRowOf R r)
    {a b : Cell} (ha1 : r.x0 ≤ a.1) (ha2 : a.1 ≤ r.x1) (hb1 : r.x0 ≤ b.1) (hb2 : b.1 ≤ r.x1)
    (hay : a.2 + 1 = r.y ∨ a.2 = r.y + 1) (hby : b.2 + 1 = r.y ∨ b.2 = r.y + 1)
    (hRa : R a) (hj : Joined (fun c => R c ∧ ¬ r.Mem c) a b) :
    a.2 = b.2 ∧ ∀ x, min a.1 b.1 ≤ x → x ≤ max a.1 b.1 → R (x, a.2) := by
  obtain ⟨_, hfin, _, hcompl⟩ := hR
  have hr0 := hr.1
  have hw : ¬ R (r.x0 - 1, r.y) := hr.2.2.1
  have he : ¬ R (r.x1 + 1, r.y) := hr.2.2.2
  have hRb : R b := Joined.mem_of_mem hj (fun c => R c) (fun c h => h.1) hRa
  have hy : a.2 = b.2 := by
    have := row_crossings hfin hcompl hr ha1 ha2 hb1 hb2 hay hby hRa hj (Y := r.y + 1)
      (X₀ := r.x0) (X₁ := r.x1 + 1) (Or.inr rfl) (Int.le_refl _) (by omega) (Int.le_refl _) hw he
      (by unfold IsCorner; dsimp only; omega) (by unfold IsCorner; dsimp only; omega)
    omega
  refine ⟨hy, fun x hx1 hx2 => ?_⟩
  apply Classical.byContradiction
  intro hx
  have hxa : x ≠ a.1 := by rintro rfl; exact hx hRa
  have hxb : x ≠ b.1 := by rintro rfl; rw [hy] at hx; exact hx hRb
  have := row_crossings hfin hcompl hr ha1 ha2 hb1 hb2 hay hby hRa hj (Y := max r.y a.2)
    (X₀ := r.x0) (X₁ := x) (by omega) (Int.le_refl _) (by omega) (by omega) hw hx
    (by unfold IsCorner; dsimp only; omega) (by unfold IsCorner; dsimp only; omega)
  omega

/-- **Rows separate.** Two distinct rows of a region `R` that overlap a row `r` are not joined
in `R` without `r`. -/
theorem rows_separated {R : Cell → Prop} (hR : IsRegion R) {r s t : Row} (hr : IsRowOf R r)
    (hs : IsRowOf R s) (ht : IsRowOf R t) (hrs : Overlap r s) (hrt : Overlap r t) (hst : s ≠ t)
    {a b : Cell} (ha : s.Mem a) (hb : t.Mem b) : ¬ Joined (fun c => R c ∧ ¬ r.Mem c) a b := by
  intro hj
  have hs0 := hs.1
  have ht0 := ht.1
  have hr0 := hr.1
  obtain ⟨hsy, hs1, hs2⟩ := hrs
  obtain ⟨hty, ht1, ht2⟩ := hrt
  -- cells of `s` and of `t` next to `r`
  have ha' : s.Mem (max r.x0 s.x0, s.y) := ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
  have hb' : t.Mem (max r.x0 t.x0, t.y) := ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
  have hsr : ∀ c, s.Mem c → R c ∧ ¬ r.Mem c := fun c hc =>
    ⟨hs.mem hc, fun h => by unfold Row.Mem at hc h; omega⟩
  have htr : ∀ c, t.Mem c → R c ∧ ¬ r.Mem c := fun c hc =>
    ⟨ht.mem hc, fun h => by unfold Row.Mem at hc h; omega⟩
  have j1 : Joined (fun c => R c ∧ ¬ r.Mem c) (max r.x0 s.x0, s.y) a :=
    (Row.joined s ha' ha).mono hsr
  have j2 : Joined (fun c => R c ∧ ¬ r.Mem c) b (max r.x0 t.x0, t.y) :=
    (Row.joined t hb hb').mono htr
  obtain ⟨hy, hrow⟩ := same_row_of_joined hR hr (a := (max r.x0 s.x0, s.y))
    (b := (max r.x0 t.x0, t.y)) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (hs.mem ha') ((j1.trans hj).trans j2)
  dsimp only at hy hrow
  -- `s` and `t` lie in the same line and are distinct: a cell outside `R` lies between them
  rcases hs.sep ht hst hy with h | h
  · exact hs.not_mem_right (c := (s.x1 + 1, s.y)) rfl rfl (hrow (s.x1 + 1) (by omega) (by omega))
  · refine ht.not_mem_right (c := (t.x1 + 1, t.y)) rfl rfl ?_
    rw [← hy]
    exact hrow (t.x1 + 1) (by omega) (by omega)

end Tiling.Topo
