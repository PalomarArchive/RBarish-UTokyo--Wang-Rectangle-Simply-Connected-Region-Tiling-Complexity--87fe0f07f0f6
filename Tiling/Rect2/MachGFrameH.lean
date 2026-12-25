module

public import Tiling.Rect2.MachGFrameI
import Lean.Elab.Tactic.Omega

/-!
# The hypotheses of the analysis of a copy, for the copy of the frame

For a round on a region (the component `C`, the walk from the least cell `c₀`, the chosen time
`t` with the point `(xs, ys)`), the relations of the first ten windows satisfy, in the frame of
the round:

* `VisH`: the points of the horizontal exterior edges of the virtual cells are visited by both
  walks, since they are images of boundary points of the region (`frame_visH`);
* `FoundH`, for maps `T₁`, `T₂` of the labels that act on codes as the frame does and labels
  `β₁`, `β₂` of the boundary points that agree with the walks (`frame_foundH`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

variable {m n r s : Nat} {C : Cell → Prop} {c₀ : Cell} {L t xs ys : Nat}

/-- The bounds of the virtual points of a virtual edge. -/
theorem virtual_bounds (hbd : ∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) {fd : Nat}
    (hd : fd < 4) {x y : Nat}
    (h : C (psiC fd L ((x : Int), (y : Int))) ∨ C (psiC fd L ((x : Int), (y : Int) - 1))) :
    x ≤ L ∧ y ≤ L := by
  rcases h with h | h
  · have := psiC_bounds hd (hbd _ h)
    dsimp only at this
    omega
  · have := psiC_bounds hd (hbd _ h)
    dsimp only at this
    omega

/-- **The points of the horizontal exterior edges of the virtual cells are visited by both
walks.** -/
theorem frame_visH (hbd : ∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) (hR : IsRegion C)
    (ho : Topo.BoundaryPoint C c₀)
    (hN : ∀ γ : List Cell, γ.Nodup → (∀ p ∈ γ, Topo.BoundaryPoint C p) → γ.length ≤ L)
    (exy : bwalk C c₀ t = ((xs : Int), (ys : Int))) (hL : 4 ≤ L) :
    VisH (FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L) L := by
  have hd : frameD C c₀ t < 4 := stepDir_lt _ _
  have hoB : Topo.BoundaryPoint C ((xs : Int), (ys : Int)) := by
    rw [← exy]; exact (bwalk_bEdge ho t).1
  intro x y hy h
  rw [frof_r6_0_iff hbd, frof_r6_0_iff hbd,
    show (((y - 1 : Nat) : Int)) = (y : Int) - 1 by omega] at h
  have hb : x ≤ L ∧ y ≤ L := virtual_bounds hbd hd (by
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1)
  have hP := bpoint_of_virtual (C := C) hd h
  have key : ∀ (q : Cell) (i : Nat), Topo.BoundaryPoint C q → bwalk C q i = psiP (frameD C c₀ t) L
      ((x : Int), (y : Int)) → ∃ x' y' : Nat, bwalk C q i = ((x' : Int), (y' : Int)) ∧
        PtMap (frameD C c₀ t) L x' y' x y := by
    intro q i hq e
    obtain ⟨x', y', e', _⟩ := bwalk_coords_of hbd hq i
    exact ⟨x', y', e', (ptMap_psiP hd).mpr (e.symm.trans e')⟩
  obtain ⟨i₁, hi₁, e₁⟩ := bwalk_visits hR ho hN _ hP
  obtain ⟨i₂, hi₂, e₂⟩ := bwalk_visits hR hoB hN _ hP
  exact ⟨⟨i₁, by omega, frof_r6_1.mpr ⟨by omega, by omega, hb.1, hb.2, key c₀ i₁ ho e₁⟩⟩,
    ⟨i₂, by omega, frof_r6_2.mpr ⟨by omega, by omega, hb.1, hb.2, key _ i₂ hoB e₂⟩⟩⟩

/-- **The meaning of the windows of the labels in the frame of a round.** -/
theorem frame_foundH (hbd : ∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L)
    (hR : IsRegion C) (ho : Topo.BoundaryPoint C c₀)
    (hN : ∀ γ : List Cell, γ.Nodup → (∀ p ∈ γ, Topo.BoundaryPoint C p) → γ.length ≤ L)
    (ht : IsChosenT m s true C c₀ L t) (exy : bwalk C c₀ t = ((xs : Int), (ys : Int)))
    (hL : 4 ≤ L) (hbig : 2 * (m + n + r + s) ≤ L) {mm nn rr ss : Nat}
    (T₁ : FP m s → FP mm ss) (T₂ : FP r n → FP rr nn)
    (hc₁ : ∀ g j, codeAt (T₁ g) j = (codeAt g j).map (cmap m s (frameD C c₀ t)))
    (hc₂ : ∀ g j, codeAt (T₂ g) j = (codeAt g j).map (cmap r n (frameD C c₀ t)))
    (hl₁ : ∀ g, (T₁ g).len = g.len) (hl₂ : ∀ g, (T₂ g).len = g.len)
    {β₁ : Cell → FP m s} {β₂ : Cell → FP r n} {g₀ : FP r n}
    (hβ₁ : ∀ i, blab m s C c₀ i = β₁ (bwalk C c₀ i))
    (hβ₂ : ∀ i, blab r n C ((xs : Int), (ys : Int)) i =
      FP.mul g₀ (β₂ (bwalk C ((xs : Int), (ys : Int)) i)))
    {xt X e₀ : Nat}
    (H : CopyH mm nn rr ss (FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L)
      (vcodes (blab r n C ((xs : Int), (ys : Int))) (frameD C c₀ t))
      (ptY (frameD C c₀ t) L xs ys) L xt X e₀)
    (hin : (FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L).r6 0 xt
      (ptY (frameD C c₀ t) L xs ys - 1) 0)
    (hout : ¬ (FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L).r6 0 xt
      (ptY (frameD C c₀ t) L xs ys) 0)
    (hyt : 1 ≤ ptY (frameD C c₀ t) L xs ys)
    (hnorm : T₂ (FP.mul g₀ (β₂ (psiP (frameD C c₀ t) L
      ((xt : Int), (ptY (frameD C c₀ t) L xs ys : Int))))) = FP.one.hz ((xt : Int) - X)) :
    FoundH mm nn rr ss (FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L)
      (vcodes (blab r n C ((xs : Int), (ys : Int))) (frameD C c₀ t))
      (ptY (frameD C c₀ t) L xs ys) L xt X (timeE C c₀ t) (fun i => T₁ (blab m s C c₀ i))
      (fun i => T₂ (blab r n C ((xs : Int), (ys : Int)) i))
      (fun c => T₁ (β₁ (psiP (frameD C c₀ t) L c)))
      (fun c => T₂ (FP.mul g₀ (β₂ (psiP (frameD C c₀ t) L c)))) := by
  have hd : frameD C c₀ t < 4 := stepDir_lt _ _
  have htL : t < L := ht.1.1
  have htE : timeE C c₀ t ≤ L := by have := timeE_le C c₀ t; omega
  have hv₁ : ∀ i, vcodes (blab m s C c₀) (frameD C c₀ t) i = codeAt (T₁ (blab m s C c₀ i)) :=
    fun i => funext fun j => by unfold vcodes; rw [hc₁]
  have hv₂ : ∀ i, vcodes (blab r n C ((xs : Int), (ys : Int))) (frameD C c₀ t) i =
      codeAt (T₂ (blab r n C ((xs : Int), (ys : Int)) i)) :=
    fun i => funext fun j => by unfold vcodes; rw [hc₂]
  have hV := frame_visH (m := m) (n := n) (r := r) (s := s) hbd hR ho hN exy hL
  refine ⟨fun i j c => ?_, fun i j => ?_, fun i ℓ => ?_, fun i ℓ => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i j c h => ?_, fun i i' j => ?_, fun i i' j => ?_, fun i x y h => ?_,
    fun i x y h => ?_, fun a => ?_, htE, ?_, fun x y h1 hy h2 => ?_, hin, hout, hyt, hnorm⟩
  · -- codes of the first walk
    rw [frof_r6_3, hv₁]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  · -- codes of the second walk
    rw [hv₂]
  · -- lengths of the first walk
    rw [frof_r2_1, hl₁]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  · -- lengths of the second walk
    rw [frof_r5_1, hl₂]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  · rw [hl₁]
    have := len_blab_le (m := m) (s := s) C c₀ i
    omega
  · rw [hl₂]
    have := len_blab_le (m := r) (s := n) C ((xs : Int), (ys : Int)) i
    omega
  · -- bounds of the codes of the first walk
    rw [← hv₁] at h
    have := vcodes_le _ _ _ _ c h
    omega
  · -- comparisons of the second walk
    show Bnd L (fun a b c d => a = 0 ∧
      MisC (vcodes (blab r n C ((xs : Int), (ys : Int))) (frameD C c₀ t) b)
        (vcodes (blab r n C ((xs : Int), (ys : Int))) (frameD C c₀ t) c) d) 0 i i' j ↔ _
    unfold Bnd
    exact ⟨fun ⟨_, h1, h2, h3, _, h⟩ => ⟨h1, h2, h3, h⟩,
      fun ⟨h1, h2, h3, h⟩ => ⟨by omega, h1, h2, h3, rfl, h⟩⟩
  · -- comparisons of the first walk
    show Bnd L (fun a b c d => a = 0 ∧ MisC (vcodes (blab m s C c₀) (frameD C c₀ t) b)
      (vcodes (blab m s C c₀) (frameD C c₀ t) c) d) 0 i i' j ↔ _
    unfold Bnd
    dsimp only
    rw [hv₁, hv₁]
    exact ⟨fun ⟨_, h1, h2, h3, _, h⟩ => ⟨h1, h2, h3, h⟩,
      fun ⟨h1, h2, h3, h⟩ => ⟨by omega, h1, h2, h3, rfl, h⟩⟩
  · -- visits of the first walk
    obtain ⟨_, h1, h2, h3, x', y', e, hpm⟩ := frof_r6_1.mp h
    refine ⟨h1, h2, h3, ?_⟩
    rw [(ptMap_psiP hd).mp hpm, ← e, hβ₁]
  · -- visits of the second walk
    obtain ⟨_, h1, h2, h3, x', y', e, hpm⟩ := frof_r6_2.mp h
    refine ⟨h1, h2, h3, ?_⟩
    rw [(ptMap_psiP hd).mp hpm, ← e, hβ₂]
  · -- the time of the left end of the chosen edge
    rw [frof_r9_0]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  · -- the first walk at the left end of the chosen edge
    obtain ⟨_, h2, h3, h4, x, y, e, hpm⟩ := frof_r9_1.mp ((H.k1 _ _).mpr ⟨rfl, rfl⟩)
    exact frof_r6_1.mpr ⟨by omega, h2, h3, h4, x, y, e, hpm⟩
  · -- lower edges
    exact (hV x y hy (Or.inl ⟨h1, h2⟩)).2

end Tiling.Rect2
