module

public import Tiling.Rect2.MachGFrame
public import Tiling.Rect2.ProcFrame
import Lean.Elab.Tactic.Omega

/-!
# The chosen edge is a highest exterior edge

The boundary walk of a region runs along every boundary edge before the time `N`, if `N` bounds
the number of boundary points (`bwalk_edges`). The height of the edge run along at a time is the
height of the node of the label at either end of the edge (`walkEdgeHt_succ`). Hence, for labels
that agree with the walk labels at the visits, the height of an edge of greatest height among the
times below `N` bounds the heights of all exterior edges (`walk_maxExt`), and it is the height of
the east or north edge at the chosen point (`walkEdgeHt_east`, `walkEdgeHt_west`,
`walkEdgeHt_north`, `walkEdgeHt_south`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-- **The walk runs along every boundary edge of a region** before the time `N`, if `N` bounds
the length of every list of distinct boundary points. -/
theorem bwalk_edges {C : Cell → Prop} (hR : IsRegion C) {o : Cell} (ho : Topo.BoundaryPoint C o)
    {N : Nat} (hN : ∀ γ : List Cell, γ.Nodup → (∀ p ∈ γ, Topo.BoundaryPoint C p) → γ.length ≤ N)
    {p q : Cell} (h : Topo.BEdge C p q) : ∃ i, i < N ∧ bwalk C o i = p ∧ bwalk C o (i + 1) = q := by
  obtain ⟨γ, hhead, hnd, hmem, hsteps⟩ := Topo.exists_boundary_cycle hR ho
  have key : ∀ i (hi : i < (γ ++ [o]).length), bwalk C o i = (γ ++ [o])[i] := by
    intro i
    induction i with
    | zero =>
      intro hi
      cases γ with
      | nil => rfl
      | cons a l =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead; rfl
    | succ i ih =>
      intro hi
      have hedge : Topo.BEdge C (γ ++ [o])[i] (γ ++ [o])[i + 1] := by
        apply (hsteps _ _).mpr
        rw [Topo.mem_steps_iff]
        exact ⟨i, hi, rfl⟩
      show cnext C (bwalk C o i) = _
      rw [ih (by omega)]
      exact cnext_eq hR hedge
  obtain ⟨i, hi, e⟩ := (Topo.mem_steps_iff _ _).mp ((hsteps p q).mp h)
  have hlen := hN γ hnd (fun q hq => (hmem q).mp hq)
  simp only [List.length_append, List.length_cons, List.length_nil] at hi
  refine ⟨i, by omega, ?_, ?_⟩
  · rw [key i (by simp; omega)]; exact (congrArg Prod.fst e).symm
  · rw [key (i + 1) (by simp; omega)]; exact (congrArg Prod.snd e).symm

/-- The height of the edge run along at a time is the height of the node of the label at the
end of the edge. -/
theorem walkEdgeHt_succ {m s : Nat} {ρ : Bool} {C : Cell → Prop} {o : Cell}
    (ho : Topo.BoundaryPoint C o) (i : Nat) :
    walkEdgeHt m s ρ C o i =
      height ρ (nodeOf (stepKind (bwalk C o i) (bwalk C o (i + 1))) (blab m s C o (i + 1))) := by
  have hd := dirP_stepDir ho i
  unfold walkEdgeHt
  rw [stepKind_of_dirP hd]
  show _ = height ρ (nodeOf _ (bmove (bwalk C o i) (bwalk C o (i + 1)) (blab m s C o i)))
  rw [bmove_dir hd, nodeOf_act]

variable {m s : Nat} {ρ : Bool} {C : Cell → Prop} {o : Cell} {β : Cell → FP m s}

theorem walkEdgeHt_east {i : Nat} {x y : Int} (e : bwalk C o i = (x, y))
    (e' : bwalk C o (i + 1) = (x + 1, y)) (hβ : β (x, y) = blab m s C o i) :
    walkEdgeHt m s ρ C o i = htE ρ β x y := by
  unfold walkEdgeHt htE
  rw [e, e', hβ, show stepKind (x, y) (x + 1, y) = true from decide_eq_true rfl]

theorem walkEdgeHt_west (ho : Topo.BoundaryPoint C o) {i : Nat} {x y : Int}
    (e : bwalk C o i = (x + 1, y)) (e' : bwalk C o (i + 1) = (x, y))
    (hβ : β (x, y) = blab m s C o (i + 1)) :
    walkEdgeHt m s ρ C o i = htE ρ β x y := by
  rw [walkEdgeHt_succ ho, e, e', ← hβ,
    show stepKind (x + 1, y) (x, y) = true from decide_eq_true rfl]
  rfl

theorem walkEdgeHt_north {i : Nat} {x y : Int} (e : bwalk C o i = (x, y))
    (e' : bwalk C o (i + 1) = (x, y + 1)) (hβ : β (x, y) = blab m s C o i) :
    walkEdgeHt m s ρ C o i = htN ρ β x y := by
  unfold walkEdgeHt htN
  rw [e, e', hβ, show stepKind (x, y) (x, y + 1) = false from decide_eq_false (by omega)]

theorem walkEdgeHt_south (ho : Topo.BoundaryPoint C o) {i : Nat} {x y : Int}
    (e : bwalk C o i = (x, y + 1)) (e' : bwalk C o (i + 1) = (x, y))
    (hβ : β (x, y) = blab m s C o (i + 1)) :
    walkEdgeHt m s ρ C o i = htN ρ β x y := by
  rw [walkEdgeHt_succ ho, e, e', ← hβ,
    show stepKind (x, y + 1) (x, y) = false from decide_eq_false (by omega)]
  rfl

/-- **An edge of greatest height among the times below `N` is a highest exterior edge**, for
labels that agree with the walk labels at the visits up to the time `N`. -/
theorem walk_maxExt (hR : IsRegion C) (ho : Topo.BoundaryPoint C o) {N : Nat}
    (hN : ∀ γ : List Cell, γ.Nodup → (∀ p ∈ γ, Topo.BoundaryPoint C p) → γ.length ≤ N)
    (hβ : ∀ i, i ≤ N → β (bwalk C o i) = blab m s C o i) {t : Nat}
    (ht : IsMaxT m s ρ C o N t) : MaxExt ρ C β (walkEdgeHt m s ρ C o t) := by
  refine ⟨fun x y he => ?_, fun x y he => ?_⟩
  · rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨i, hi, e, e'⟩ := bwalk_edges hR ho hN (p := (x, y)) (q := (x + 1, y))
        (Or.inl ⟨rfl, h1, h2⟩)
      have hb := hβ i (by omega)
      rw [e] at hb
      rw [← walkEdgeHt_east e e' hb]
      exact ht.2 i hi
    · have hE : Topo.BEdge C (x + 1, y) (x, y) := by
        refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))
        · show (x, y) = (x + 1 - 1, y); rw [show x + 1 - 1 = x by omega]
        · show C (x + 1 - 1, y - 1); rw [show x + 1 - 1 = x by omega]; exact h2
        · show ¬ C (x + 1 - 1, y); rw [show x + 1 - 1 = x by omega]; exact h1
      obtain ⟨i, hi, e, e'⟩ := bwalk_edges hR ho hN hE
      have hb := hβ (i + 1) (by omega)
      rw [e'] at hb
      rw [← walkEdgeHt_west ho e e' hb]
      exact ht.2 i hi
  · rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hE : Topo.BEdge C (x, y + 1) (x, y) := by
        refine Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_⟩))
        · show (x, y) = (x, y + 1 - 1); rw [show y + 1 - 1 = y by omega]
        · show C (x, y + 1 - 1); rw [show y + 1 - 1 = y by omega]; exact h1
        · show ¬ C (x - 1, y + 1 - 1); rw [show y + 1 - 1 = y by omega]; exact h2
      obtain ⟨i, hi, e, e'⟩ := bwalk_edges hR ho hN hE
      have hb := hβ (i + 1) (by omega)
      rw [e'] at hb
      rw [← walkEdgeHt_south ho e e' hb]
      exact ht.2 i hi
    · obtain ⟨i, hi, e, e'⟩ := bwalk_edges hR ho hN (p := (x, y)) (q := (x, y + 1))
        (Or.inr (Or.inl ⟨rfl, h2, h1⟩))
      have hb := hβ i (by omega)
      rw [e] at hb
      rw [← walkEdgeHt_north e e' hb]
      exact ht.2 i hi

end Tiling.Rect2
