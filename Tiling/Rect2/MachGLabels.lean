module

public import Tiling.Rect2.MachGMis
public import Tiling.Rect2.GenLabel
import Lean.Elab.Tactic.Omega

/-!
# Labels read along a walk

Two facts that connect the windows of a machine with labelings:

* an element of `FP p q` is determined by its codes (`FP.eq_of_codeAt`), so two labels are equal
  exactly when their code lists are equal;
* along a boundary walk from `o`, the labels computed by the walk agree with every labeling of a
  tiling that has the value `1` at `o` (`blab_eq_lam`); in particular all visits of a boundary
  point carry the same label (`blab_visits_eq`), and the labels at chosen visits are boundary
  labels in the sense of `BLabels` (`walkLab`, `bLabels_walkLab`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-! ## Elements are determined by their codes -/

theorem sylCode_inj {p q : Nat} {x x' : Bool × Nat} (hx : 0 < x.2 ∧ x.2 < per p q x.1)
    (hx' : 0 < x'.2 ∧ x'.2 < per p q x'.1) (h : sylCode p x = sylCode p x') : x = x' := by
  obtain ⟨b, e⟩ := x
  obtain ⟨b', e'⟩ := x'
  unfold sylCode at h
  cases b <;> cases b' <;> simp only [per] at hx hx' <;> simp at h <;>
    first | (exact Prod.ext rfl (by dsimp only; omega)) | omega

/-- **An element is determined by its codes.** -/
theorem FP.eq_of_codeAt {p q : Nat} {g g' : FP p q} (h : ∀ j, codeAt g j = codeAt g' j) :
    g = g' := by
  apply FP.ext'
  have hrev : g.word.reverse = g'.word.reverse := by
    apply List.ext_getElem?
    intro j
    have hj := h j
    unfold codeAt at hj
    cases e1 : g.word.reverse[j]? with
    | none =>
      cases e2 : g'.word.reverse[j]? with
      | none => rfl
      | some y => rw [e1, e2] at hj; cases hj
    | some x =>
      cases e2 : g'.word.reverse[j]? with
      | none => rw [e1, e2] at hj; cases hj
      | some y =>
        rw [e1, e2] at hj
        simp only [Option.map_some, Option.some.injEq] at hj
        have hx := red_mem g.red x (List.mem_reverse.mp (List.mem_of_getElem? e1))
        have hy := red_mem g'.red y (List.mem_reverse.mp (List.mem_of_getElem? e2))
        rw [sylCode_inj hx hy hj]
  exact List.reverse_inj.mp hrev

/-! ## Walk labels and labelings -/

/-- **The labels of a walk are the values of every labeling** with the value `1` at the start
point, at the points of the walk. -/
theorem blab_eq_lam {a b : Nat} {sizes : List (Nat × Nat)} {D : Cell → Prop}
    {placed : List (Nat × Nat × Cell)} {lam : Cell → FP a b} (hl : IsLabeling D placed lam)
    (hT : IsRectTiling sizes D placed) {o : Cell} (ho : Topo.BoundaryPoint D o)
    (h1 : lam o = FP.one) : ∀ t, blab a b D o t = lam (bwalk D o t)
  | 0 => h1.symm
  | t + 1 => by
    show bmove _ _ _ = _
    rw [blab_eq_lam hl hT ho h1 t, ← hl.bEdge hT (bwalk_bEdge ho t).2]

/-- All visits of a point by a walk carry the same label, if the set has a tiling whose labeling
exists. -/
theorem blab_visits_eq {a b : Nat} {sizes : List (Nat × Nat)} {D : Cell → Prop}
    {placed : List (Nat × Nat × Cell)} {lam : Cell → FP a b} (hl : IsLabeling D placed lam)
    (hT : IsRectTiling sizes D placed) {o : Cell} (ho : Topo.BoundaryPoint D o)
    (h1 : lam o = FP.one) {t t' : Nat} (h : bwalk D o t = bwalk D o t') :
    blab a b D o t = blab a b D o t' := by
  rw [blab_eq_lam hl hT ho h1, blab_eq_lam hl hT ho h1, h]

/-- The label of a chosen visit of the point `p` before the time `N` (and `1` if there is
none). -/
noncomputable def walkLab (a b : Nat) (D : Cell → Prop) (o : Cell) (N : Nat) (p : Cell) :
    FP a b := by
  classical
  exact if h : ∃ t, t < N ∧ bwalk D o t = p then blab a b D o (Classical.choose h) else FP.one

theorem walkLab_spec {a b : Nat} {D : Cell → Prop} {o : Cell} {N : Nat} {p : Cell}
    (h : ∃ t, t < N ∧ bwalk D o t = p) :
    ∃ t, t < N ∧ bwalk D o t = p ∧ walkLab a b D o N p = blab a b D o t := by
  classical
  refine ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2, ?_⟩
  unfold walkLab
  simp [h]

/-- **The labels of the chosen visits are boundary labels** of a region, if the walk visits
every boundary point before the time `N`. -/
theorem bLabels_walkLab {a b : Nat} {D : Cell → Prop} (hR : IsRegion D) {o : Cell}
    (ho : Topo.BoundaryPoint D o) {N : Nat}
    (hN : ∀ γ : List Cell, γ.Nodup → (∀ p ∈ γ, Topo.BoundaryPoint D p) → γ.length ≤ N) :
    BLabels D o (walkLab a b D o N) := by
  apply blabels_of_visits ho
  intro x y hp
  obtain ⟨t, ht, e⟩ := bwalk_visits hR ho hN (x, y) (isBoundaryPoint_iff.mp hp)
  obtain ⟨t', _, e', h'⟩ := walkLab_spec (a := a) (b := b) ⟨t, ht, e⟩
  exact ⟨t', e', h'.symm⟩

end Tiling.Rect2
