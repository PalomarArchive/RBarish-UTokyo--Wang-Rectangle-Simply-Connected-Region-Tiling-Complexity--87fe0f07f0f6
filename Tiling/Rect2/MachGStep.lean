module

public import Tiling.Rect2.MachGCodes
public import Tiling.Rect2.MachGSound
import Lean.Elab.Tactic.Omega

/-!
# The round of a component as a step of the general procedure

The edge run along by the walk at the chosen time is a bottom, right, top or left edge of the
component in the frames `0`, `1`, `2`, `3` (`chosen_step`). With the walk labels of a region with
a tiling as boundary labels (`walkLab_visit`) and the chosen edge as a highest exterior edge
(`walk_maxExt`), a step (a rejection) of the procedure in the normal position of the frame of
the chosen edge is a step (a rejection) of the general procedure on the component
(`genStep_of_frames`, `genReject_of_frames`).

The completeness on one component (`CompComplete`) thus follows from the core fact on the
frames (`FrameCore`): the cells removed by the round, and its rejection, are a step, and a
rejection, of the procedure in the normal position of the frame (`compComplete_of_frameCore`,
`genInP_of_frameCore`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-- The edge of the walk at the chosen time in each frame. -/
theorem chosen_step {C : Cell → Prop} {c₀ : Cell} (ho : Topo.BoundaryPoint C c₀) (t : Nat) :
    (frameD C c₀ t = 0 ∧ bwalk C c₀ (t + 1) = ((bwalk C c₀ t).1 + 1, (bwalk C c₀ t).2) ∧
      C ((bwalk C c₀ t).1, (bwalk C c₀ t).2) ∧ ¬ C ((bwalk C c₀ t).1, (bwalk C c₀ t).2 - 1)) ∨
    (frameD C c₀ t = 1 ∧ bwalk C c₀ (t + 1) = ((bwalk C c₀ t).1, (bwalk C c₀ t).2 + 1) ∧
      C ((bwalk C c₀ t).1 - 1, (bwalk C c₀ t).2) ∧ ¬ C ((bwalk C c₀ t).1, (bwalk C c₀ t).2)) ∨
    (frameD C c₀ t = 2 ∧ bwalk C c₀ t = ((bwalk C c₀ (t + 1)).1 + 1, (bwalk C c₀ (t + 1)).2) ∧
      C ((bwalk C c₀ (t + 1)).1, (bwalk C c₀ (t + 1)).2 - 1) ∧
      ¬ C ((bwalk C c₀ (t + 1)).1, (bwalk C c₀ (t + 1)).2)) ∨
    (frameD C c₀ t = 3 ∧ bwalk C c₀ t = ((bwalk C c₀ (t + 1)).1, (bwalk C c₀ (t + 1)).2 + 1) ∧
      C ((bwalk C c₀ (t + 1)).1, (bwalk C c₀ (t + 1)).2) ∧
      ¬ C ((bwalk C c₀ (t + 1)).1 - 1, (bwalk C c₀ (t + 1)).2)) := by
  have hE := (bwalk_bEdge ho t).2
  unfold frameD
  generalize bwalk C c₀ t = p at hE ⊢
  generalize bwalk C c₀ (t + 1) = q at hE ⊢
  obtain ⟨px, py⟩ := p
  rcases hE with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · exact Or.inl ⟨stepDir_eq (Or.inl ⟨rfl, rfl⟩), rfl, h1, h2⟩
  · exact Or.inr (Or.inl ⟨stepDir_eq (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl, h1, h2⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨stepDir_eq (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
      Prod.ext (by dsimp only; omega) rfl, h1, h2⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨stepDir_eq (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))),
      Prod.ext rfl (by dsimp only; omega), h1, h2⟩))

/-- In a region with a tiling, the chosen labels of the walk are its labels at all visits. -/
theorem walkLab_visit {a b : Nat} {sizes : List (Nat × Nat)} {C : Cell → Prop} (hR : IsRegion C)
    {placed : List (Nat × Nat × Cell)} {lam : Cell → FP a b} (hl : IsLabeling C placed lam)
    (hT : IsRectTiling sizes C placed) {o : Cell} (ho : Topo.BoundaryPoint C o)
    (h1 : lam o = FP.one) {N : Nat}
    (hN : ∀ γ : List Cell, γ.Nodup → (∀ p ∈ γ, Topo.BoundaryPoint C p) → γ.length ≤ N)
    (i : Nat) : walkLab a b C o N (bwalk C o i) = blab a b C o i := by
  obtain ⟨t, ht, e⟩ := bwalk_visits hR ho hN _ (bwalk_bEdge ho i).1
  obtain ⟨t', _, e', h'⟩ := walkLab_spec (a := a) (b := b) ⟨t, ht, e⟩
  rw [h']
  exact blab_visits_eq hl hT ho h1 e'

/-- **A step in the normal position of the frame** of the chosen edge. -/
def FrameStep (m n r s fd : Nat) (C X : Cell → Prop) (β₁ : Cell → FP m s) (β₂ : Cell → FP r n)
    (p q : Cell) : Prop :=
  (fd = 0 → NStep m n r s (rfD C) (rfL β₁) (rfL β₂) p.1 (-p.2) (rfD X)) ∧
  (fd = 1 → NStep s r n m (trD C) (trL β₁) (trL β₂) p.2 p.1 (trD X)) ∧
  (fd = 2 → NStep m n r s C β₁ β₂ q.1 q.2 X) ∧
  (fd = 3 → NStep s r n m (rfD (trD C)) (rfL (trL β₁)) (rfL (trL β₂)) q.2 (-q.1) (rfD (trD X)))

/-- **A rejection in the normal position of the frame** of the chosen edge. -/
def FrameRej (m n r s fd : Nat) (C : Cell → Prop) (β₁ : Cell → FP m s) (β₂ : Cell → FP r n)
    (p q : Cell) : Prop :=
  (fd = 0 → NReject m n r s (rfD C) (rfL β₁) (rfL β₂) p.1 (-p.2)) ∧
  (fd = 1 → NReject s r n m (trD C) (trL β₁) (trL β₂) p.2 p.1) ∧
  (fd = 2 → NReject m n r s C β₁ β₂ q.1 q.2) ∧
  (fd = 3 → NReject s r n m (rfD (trD C)) (rfL (trL β₁)) (rfL (trL β₂)) q.2 (-q.1))

section frames

variable {m n r s : Nat} {C : Cell → Prop} (hR : IsRegion C) {c₀ : Cell}
  (ho : Topo.BoundaryPoint C c₀) {L : Nat}
  (hN : ∀ γ : List Cell, γ.Nodup → (∀ p ∈ γ, Topo.BoundaryPoint C p) → γ.length ≤ L)
  {β₁ : Cell → FP m s} {β₂ : Cell → FP r n} (hb₁ : BLabels C c₀ β₁) (hb₂ : BLabels C c₀ β₂)
  (hβ : ∀ i, β₁ (bwalk C c₀ i) = blab m s C c₀ i) {t : Nat} (ht : IsChosenT m s true C c₀ L t)
include hR ho hN hb₁ hb₂ hβ ht

set_option linter.unusedSectionVars false in
/-- The chosen edge with its height in each frame. -/
theorem chosen_frames (P : Int → Int → Prop)
    (h0 : frameD C c₀ t = 0 → C ((bwalk C c₀ t).1, (bwalk C c₀ t).2) →
      ¬ C ((bwalk C c₀ t).1, (bwalk C c₀ t).2 - 1) →
      MaxExt true C β₁ (htE true β₁ (bwalk C c₀ t).1 (bwalk C c₀ t).2) → P 0 0)
    (h1 : frameD C c₀ t = 1 → C ((bwalk C c₀ t).1 - 1, (bwalk C c₀ t).2) →
      ¬ C ((bwalk C c₀ t).1, (bwalk C c₀ t).2) →
      MaxExt true C β₁ (htN true β₁ (bwalk C c₀ t).1 (bwalk C c₀ t).2) → P 0 0)
    (h2 : frameD C c₀ t = 2 → C ((bwalk C c₀ (t + 1)).1, (bwalk C c₀ (t + 1)).2 - 1) →
      ¬ C ((bwalk C c₀ (t + 1)).1, (bwalk C c₀ (t + 1)).2) →
      MaxExt true C β₁ (htE true β₁ (bwalk C c₀ (t + 1)).1 (bwalk C c₀ (t + 1)).2) → P 0 0)
    (h3 : frameD C c₀ t = 3 → C ((bwalk C c₀ (t + 1)).1, (bwalk C c₀ (t + 1)).2) →
      ¬ C ((bwalk C c₀ (t + 1)).1 - 1, (bwalk C c₀ (t + 1)).2) →
      MaxExt true C β₁ (htN true β₁ (bwalk C c₀ (t + 1)).1 (bwalk C c₀ (t + 1)).2) → P 0 0) :
    P 0 0 := by
  have hM := walk_maxExt hR ho hN (fun i _ => hβ i) ht.1
  rcases chosen_step ho t with ⟨hd, e, c1, c2⟩ | ⟨hd, e, c1, c2⟩ | ⟨hd, e, c1, c2⟩ |
      ⟨hd, e, c1, c2⟩
  · rw [walkEdgeHt_east rfl e (hβ t)] at hM
    exact h0 hd c1 c2 hM
  · rw [walkEdgeHt_north rfl e (hβ t)] at hM
    exact h1 hd c1 c2 hM
  · rw [walkEdgeHt_west ho e rfl (hβ (t + 1))] at hM
    exact h2 hd c1 c2 hM
  · rw [walkEdgeHt_south ho e rfl (hβ (t + 1))] at hM
    exact h3 hd c1 c2 hM

/-- **A step in the frame is a step of the general procedure.** -/
theorem genStep_of_frames {X : Cell → Prop}
    (h : FrameStep m n r s (frameD C c₀ t) C X β₁ β₂ (bwalk C c₀ t) (bwalk C c₀ (t + 1))) :
    GenStep m n r s C X := by
  have hob : IsBoundaryPoint C c₀.1 c₀.2 := isBoundaryPoint_iff.mpr ho
  obtain ⟨h0, h1, h2, h3⟩ := h
  apply chosen_frames hR ho hN hb₁ hb₂ hβ ht (fun _ _ => GenStep m n r s C X)
  · intro hd c1 c2 hM
    exact ⟨c₀, β₁, β₂, _, _, hob, hb₁, hb₂, Or.inr (Or.inl ⟨c1, c2, hM, h0 hd⟩)⟩
  · intro hd c1 c2 hM
    exact ⟨c₀, β₁, β₂, _, _, hob, hb₁, hb₂, Or.inr (Or.inr (Or.inl ⟨c1, c2, hM, h1 hd⟩))⟩
  · intro hd c1 c2 hM
    exact ⟨c₀, β₁, β₂, _, _, hob, hb₁, hb₂, Or.inl ⟨c1, c2, hM, h2 hd⟩⟩
  · intro hd c1 c2 hM
    exact ⟨c₀, β₁, β₂, _, _, hob, hb₁, hb₂, Or.inr (Or.inr (Or.inr ⟨c1, c2, hM, h3 hd⟩))⟩

/-- **A rejection in the frame is a rejection of the general procedure.** -/
theorem genReject_of_frames
    (h : FrameRej m n r s (frameD C c₀ t) C β₁ β₂ (bwalk C c₀ t) (bwalk C c₀ (t + 1))) :
    GenReject m n r s C := by
  have hob : IsBoundaryPoint C c₀.1 c₀.2 := isBoundaryPoint_iff.mpr ho
  obtain ⟨h0, h1, h2, h3⟩ := h
  apply chosen_frames hR ho hN hb₁ hb₂ hβ ht (fun _ _ => GenReject m n r s C)
  · intro hd c1 c2 hM
    exact ⟨c₀, β₁, β₂, _, _, hob, hb₁, hb₂, Or.inr (Or.inl ⟨c1, c2, hM, h0 hd⟩)⟩
  · intro hd c1 c2 hM
    exact ⟨c₀, β₁, β₂, _, _, hob, hb₁, hb₂, Or.inr (Or.inr (Or.inl ⟨c1, c2, hM, h1 hd⟩))⟩
  · intro hd c1 c2 hM
    exact ⟨c₀, β₁, β₂, _, _, hob, hb₁, hb₂, Or.inl ⟨c1, c2, hM, h2 hd⟩⟩
  · intro hd c1 c2 hM
    exact ⟨c₀, β₁, β₂, _, _, hob, hb₁, hb₂, Or.inr (Or.inr (Or.inr ⟨c1, c2, hM, h3 hd⟩))⟩

end frames

/-- The cells removed by the round, as cells. -/
def RemX (m n r s : Nat) (C : Cell → Prop) (c₀ : Cell) (t xs ys L : Nat) (c : Cell) : Prop :=
  ∃ x y : Nat, c = ((x : Int), (y : Int)) ∧ x ≤ L ∧ y ≤ L ∧
    RoundT m n r s C c₀ t xs ys L 0 x y 0

/-- **The core of the completeness**: for a region with a tiling and the data of a round, with
the walk labels from the least cell, the cells removed by the round are a step of the procedure
in the normal position of the frame, and a rejection of the round is a rejection there. -/
def FrameCore (m n r s : Nat) : Prop :=
  ∀ (C : Cell → Prop) (c₀ : Cell) (L t xs ys : Nat), IsRegion C →
    Tileable (genSizes m n r s) C → (∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) →
    IsLeastCell C c₀ → (∀ γ : List Cell, γ.Nodup → (∀ p ∈ γ, IsPoint C p.1 p.2) → γ.length ≤ L) →
    IsChosenT m s true C c₀ L t → bwalk C c₀ t = ((xs : Int), (ys : Int)) → 4 ≤ L →
    2 * (m + n + r + s) ≤ L →
    (¬ RoundT m n r s C c₀ t xs ys L 1 0 0 0 →
      FrameStep m n r s (frameD C c₀ t) C (RemX m n r s C c₀ t xs ys L)
        (walkLab m s C c₀ L) (walkLab r n C c₀ L) (bwalk C c₀ t) (bwalk C c₀ (t + 1))) ∧
    (RoundT m n r s C c₀ t xs ys L 1 0 0 0 →
      FrameRej m n r s (frameD C c₀ t) C (walkLab m s C c₀ L) (walkLab r n C c₀ L)
        (bwalk C c₀ t) (bwalk C c₀ (t + 1)))

/-- **Completeness on one component from the core fact on the frames.** -/
theorem compComplete_of_frameCore {m n r s : Nat} (hg : IsGenPair m n r s)
    (hfc : FrameCore m n r s) : CompComplete m n r s := by
  intro C c₀ L t xs ys hR htile hbd hc₀ hN ht exy hL hbig
  have ho : Topo.BoundaryPoint C c₀ :=
    isBoundaryPoint_iff.mp ⟨Or.inl hc₀.1, fun hin => hc₀.below hin.2.2.2⟩
  have hNB : ∀ γ : List Cell, γ.Nodup → (∀ p ∈ γ, Topo.BoundaryPoint C p) → γ.length ≤ L :=
    fun γ hγ hp => hN γ hγ (fun p hpγ => (isBoundaryPoint_iff.mpr (hp p hpγ)).1)
  obtain ⟨placed, hT⟩ := htile
  obtain ⟨lam, hl, h1⟩ := exists_labeling (a := m) (b := s) hR hT
    (fun z hz => by
      simp only [genSizes, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Or.inl (Nat.dvd_refl _)
      · exact Or.inr (Nat.dvd_refl _)) c₀ FP.one
  have hβ := walkLab_visit hR hl hT ho h1 hNB
  have hb₁ : BLabels C c₀ (walkLab m s C c₀ L) := bLabels_walkLab hR ho hNB
  have hb₂ : BLabels C c₀ (walkLab r n C c₀ L) := bLabels_walkLab hR ho hNB
  obtain ⟨hS, hJ⟩ := hfc C c₀ L t xs ys hR ⟨placed, hT⟩ hbd hc₀ hN ht exy hL hbig
  have hnr : ¬ RoundT m n r s C c₀ t xs ys L 1 0 0 0 := fun h =>
    GenReject.not_tileable hg hR (genReject_of_frames hR ho hNB hb₁ hb₂ hβ ht (hJ h))
      ⟨placed, hT⟩
  exact ⟨hnr, GenStep.complete hg hR ⟨placed, hT⟩
    (genStep_of_frames hR ho hNB hb₁ hb₂ hβ ht (hS hnr))⟩

/-- **The general case in polynomial time, from the core fact on the frames.** -/
theorem genInP_of_frameCore (h : ∀ m n r s, IsGenPair m n r s → FrameCore m n r s) : GenInP :=
  genInP_of_comp fun m n r s hg => compComplete_of_frameCore hg (h m n r s hg)

end Tiling.Rect2
