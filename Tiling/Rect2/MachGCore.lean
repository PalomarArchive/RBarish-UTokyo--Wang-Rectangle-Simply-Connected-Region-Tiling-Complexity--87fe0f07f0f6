module

public import Tiling.Rect2.MachGFrameH
import Lean.Elab.Tactic.Omega

/-!
# Glue for the frames of a round

* Steps and rejections in normal position depend only on the values of their data
  (`nStep_congr`, `nReject_congr`).
* The cells removed by a round are the cells of the component at the removed virtual cells of
  the copy of the frame (`remSet_remX`), and the round rejects exactly if the copy of the frame
  rejects (`roundRej_iff`).
* In a region with a tiling, the labels of the walks are the chosen labels of the boundary
  points, the second ones after a left multiplication for the walk from another boundary point
  (`tiled_labels`).
* The chosen point and the start abscissa of the second walk in the frame (`copy_points`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Congruence -/

theorem nStep_congr {m n r s : Nat} {D D' : Cell → Prop} {β₁ β₁' : Cell → FP m s}
    {β₂ β₂' : Cell → FP r n} {xt xt' yt yt' : Int} {X X' : Cell → Prop}
    (hD : ∀ c, D c ↔ D' c) (h₁ : ∀ c, β₁ c = β₁' c) (h₂ : ∀ c, β₂ c = β₂' c) (hx : xt = xt')
    (hy : yt = yt') (hX : ∀ c, X c ↔ X' c) (h : NStep m n r s D β₁ β₂ xt yt X) :
    NStep m n r s D' β₁' β₂' xt' yt' X' := by
  have e1 : D = D' := funext fun c => propext (hD c)
  have e2 : β₁ = β₁' := funext h₁
  have e3 : β₂ = β₂' := funext h₂
  have e4 : X = X' := funext fun c => propext (hX c)
  subst e1 e2 e3 e4 hx hy
  exact h

theorem nReject_congr {m n r s : Nat} {D D' : Cell → Prop} {β₁ β₁' : Cell → FP m s}
    {β₂ β₂' : Cell → FP r n} {xt xt' yt yt' : Int}
    (hD : ∀ c, D c ↔ D' c) (h₁ : ∀ c, β₁ c = β₁' c) (h₂ : ∀ c, β₂ c = β₂' c) (hx : xt = xt')
    (hy : yt = yt') (h : NReject m n r s D β₁ β₂ xt yt) : NReject m n r s D' β₁' β₂' xt' yt' := by
  have e1 : D = D' := funext fun c => propext (hD c)
  have e2 : β₁ = β₁' := funext h₁
  have e3 : β₂ = β₂' := funext h₂
  subst e1 e2 e3 hx hy
  exact h

/-! ## Moves along the walk -/

theorem bmove_west {a b : Nat} {p q : Cell} (h : q = (p.1 - 1, p.2)) (g : FP a b) :
    bmove p q g = g.hz (-1) := by
  unfold bmove
  rw [ite_eq_right (fun e => by
      rw [h] at e; have := congrArg Prod.fst e; dsimp only at this; omega),
    ite_eq_right (fun e => by rw [h] at e; have := congrArg Prod.fst e; dsimp only at this; omega),
    ite_eq_left h]

theorem bmove_south {a b : Nat} {p q : Cell} (h : q = (p.1, p.2 - 1)) (g : FP a b) :
    bmove p q g = g.vz (-1) := by
  unfold bmove
  rw [ite_eq_right (fun e => by
      rw [h] at e; have := congrArg Prod.fst e; dsimp only at this; omega),
    ite_eq_right (fun e => by rw [h] at e; have := congrArg Prod.snd e; dsimp only at this; omega),
    ite_eq_right (fun e => by rw [h] at e; have := congrArg Prod.fst e; dsimp only at this; omega)]

variable {m n r s : Nat} {C : Cell → Prop} {c₀ : Cell} {L t xs ys : Nat}

/-! ## The removed cells and the rejection through the frame -/

/-- **The removed cells of a round through the copy of the frame.** -/
theorem remSet_remX (hbd : ∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) (hL : 4 ≤ L)
    {mm nn rr ss : Nat}
    (hpar : ((frameD C c₀ t = 0 ∨ frameD C c₀ t = 2) ∧ mm = m ∧ nn = n ∧ rr = r ∧ ss = s) ∨
      ((frameD C c₀ t = 1 ∨ frameD C c₀ t = 3) ∧ mm = s ∧ nn = r ∧ rr = n ∧ ss = m))
    (hsub : ∀ c, RemSet mm nn rr ss (FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L)
        (vcodes (blab r n C ((xs : Int), (ys : Int))) (frameD C c₀ t))
        (ptY (frameD C c₀ t) L xs ys) L c →
      VCset (FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L) c) (c : Cell) :
    RemSet mm nn rr ss (FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L)
        (vcodes (blab r n C ((xs : Int), (ys : Int))) (frameD C c₀ t))
        (ptY (frameD C c₀ t) L xs ys) L c ↔
      RemX m n r s C c₀ t xs ys L (psiC (frameD C c₀ t) L c) := by
  have hd : frameD C c₀ t < 4 := stepDir_lt _ _
  unfold RemSet RemX
  apply frame_set_iff hd (P := fun x y => RoundT m n r s C c₀ t xs ys L 0 x y 0)
  · intro x y
    rw [roundT_iff hL]
    rcases hpar with ⟨h02, rfl, rfl, rfl, rfl⟩ | ⟨h13, rfl, rfl, rfl, rfl⟩
    · constructor
      · rintro ⟨x', y', hx, hy, hm, ⟨_, h⟩ | ⟨h13, _⟩⟩
        · exact ⟨x', y', hx, hy, hm, h⟩
        · omega
      · rintro ⟨x', y', hx, hy, hm, h⟩
        exact ⟨x', y', hx, hy, hm, Or.inl ⟨h02, h⟩⟩
    · constructor
      · rintro ⟨x', y', hx, hy, hm, ⟨h02, _⟩ | ⟨_, h⟩⟩
        · omega
        · exact ⟨x', y', hx, hy, hm, h⟩
      · rintro ⟨x', y', hx, hy, hm, h⟩
        exact ⟨x', y', hx, hy, hm, Or.inr ⟨h13, h⟩⟩
  · intro x' y' hq
    obtain ⟨x, y, e, h⟩ := hsub _ ⟨x', y', rfl, hq⟩
    obtain ⟨rfl, rfl⟩ := natCell_inj e
    obtain ⟨hx, hy, x₀, y₀, hC, hm⟩ := frof_r6_0.mp h
    have := hbd _ hC
    dsimp only at this
    exact ⟨hx, hy, x₀, y₀, by omega, by omega, hm⟩

/-- **The rejection of a round through the copy of the frame.** -/
theorem roundRej_iff (hL : 4 ≤ L) {mm nn rr ss : Nat}
    (hpar : ((frameD C c₀ t = 0 ∨ frameD C c₀ t = 2) ∧ mm = m ∧ nn = n ∧ rr = r ∧ ss = s) ∨
      ((frameD C c₀ t = 1 ∨ frameD C c₀ t = 3) ∧ mm = s ∧ nn = r ∧ rr = n ∧ ss = m)) :
    RoundT m n r s C c₀ t xs ys L 1 0 0 0 ↔
      RemT mm nn rr ss (FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L)
        (vcodes (blab r n C ((xs : Int), (ys : Int))) (frameD C c₀ t))
        (ptY (frameD C c₀ t) L xs ys) L 1 0 0 0 := by
  rw [roundT_rej_iff hL]
  rcases hpar with ⟨h02, rfl, rfl, rfl, rfl⟩ | ⟨h13, rfl, rfl, rfl, rfl⟩
  · constructor
    · rintro (⟨_, h⟩ | ⟨h13, _⟩)
      · exact h
      · omega
    · exact fun h => Or.inl ⟨h02, h⟩
  · constructor
    · rintro (⟨h02, _⟩ | ⟨_, h⟩)
      · omega
      · exact h
    · exact fun h => Or.inr ⟨h13, h⟩

/-! ## Labels of a region with a tiling -/

/-- **The labels of the walks in a region with a tiling.** -/
theorem tiled_labels (hR : IsRegion C) (htile : Tileable (genSizes m n r s) C)
    (ho : Topo.BoundaryPoint C c₀)
    (hNB : ∀ γ : List Cell, γ.Nodup → (∀ p ∈ γ, Topo.BoundaryPoint C p) → γ.length ≤ L)
    {o : Cell} (hoB : Topo.BoundaryPoint C o) :
    (∀ i, blab m s C c₀ i = walkLab m s C c₀ L (bwalk C c₀ i)) ∧
    (∀ i, blab r n C c₀ i = walkLab r n C c₀ L (bwalk C c₀ i)) ∧
    (∀ i, blab r n C o i = FP.mul (FP.inv (walkLab r n C c₀ L o))
      (walkLab r n C c₀ L (bwalk C o i))) := by
  obtain ⟨placed, hT⟩ := htile
  obtain ⟨lam₁, hl₁, h₁⟩ := exists_labeling (a := m) (b := s) hR hT (fun z hz => by
      simp only [genSizes, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Or.inl (Nat.dvd_refl _)
      · exact Or.inr (Nat.dvd_refl _)) c₀ FP.one
  obtain ⟨lam₂, hl₂, h₂⟩ := exists_labeling (a := r) (b := n) hR hT (fun z hz => by
      simp only [genSizes, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Or.inr (Nat.dvd_refl _)
      · exact Or.inl (Nat.dvd_refl _)) c₀ FP.one
  have v₁ := walkLab_visit hR hl₁ hT ho h₁ hNB
  have v₂ := walkLab_visit hR hl₂ hT ho h₂ hNB
  refine ⟨fun i => (v₁ i).symm, fun i => (v₂ i).symm, fun i => ?_⟩
  have hb : ∀ p, Topo.BoundaryPoint C p → walkLab r n C c₀ L p = lam₂ p := by
    intro p hp
    obtain ⟨j, _, e⟩ := bwalk_visits hR ho hNB p hp
    rw [← e, v₂, blab_eq_lam hl₂ hT ho h₂]
  have hl₀ := isLabeling_mul hl₂ (FP.inv (lam₂ o))
  rw [blab_eq_lam hl₀ hT hoB (FP.inv_mul _), hb o hoB, hb _ (bwalk_bEdge hoB i).1]

/-! ## The chosen point in the frame -/

/-- The chosen point is the image of the point of the first walk at `timeE`, and the start
abscissa is the virtual abscissa of the start point of the second walk. -/
theorem copy_points {mm nn rr ss xt X e₀ yt : Nat} {vk : Nat → Nat → Option Nat}
    (H : CopyH mm nn rr ss (FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L) vk yt L xt X e₀) :
    (∃ x y : Nat, bwalk C c₀ (timeE C c₀ t) = ((x : Int), (y : Int)) ∧
      PtMap (frameD C c₀ t) L x y xt yt) ∧ ∃ y, PtMap (frameD C c₀ t) L xs ys X y := by
  obtain ⟨_, _, _, _, x, y, e, hpm⟩ := frof_r9_1.mp ((H.k1 _ _).mpr ⟨rfl, rfl⟩)
  obtain ⟨_, _, y', _, x', y'', e', hpm'⟩ := frof_r9_2.mp ((H.k2 _).mpr rfl)
  have e0 : bwalk C ((xs : Int), (ys : Int)) 0 = ((xs : Int), (ys : Int)) := rfl
  rw [e0] at e'
  obtain ⟨h1, h2⟩ := natCell_inj e'
  subst h1 h2
  exact ⟨⟨x, y, e, hpm⟩, y', hpm'⟩

end Tiling.Rect2
