module

public import Tiling.Rect2.ProcRound
import Lean.Elab.Tactic.Omega

/-!
# One round of the procedure, as a function

`genRound m n r s C` performs one round on the set of the cells of the list `C`: it computes the
boundary points (`bptsL`), the labels of the boundary points in both groups from the first boundary
point (`betaL`), the exterior edges with their kinds (`extEdges`: an east edge with `C` below or
above it, a north edge with `C` to its west or east), an exterior edge of maximal height for the
root `⟨H⟩` (`argmaxBy`), and then the round in normal position (`nround`) in the frame given by the
kind of the edge (`frameRound`), with the removed set transported back.

* `genRound_remOK`: a removed set lies in `C`, has a tiling, is nonempty and connected, and has a
  cell next to a cell outside `C` (for every list);
* `genRound_some`, `genRound_none`: for a region, the round follows the relations `GenStep` and
  `GenReject`.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

variable {m n r s : Nat}

/-! ### Exterior edges -/

/-- The exterior edge of the kind `k` at the point `(x, y)`: `0` east edge with `C` below it, `1`
east edge with `C` above it, `2` north edge with `C` to its west, `3` north edge with `C` to its
east. -/
def EdgeOK (C : Cell → Prop) (k : Nat) (x y : Int) : Prop :=
  if k = 0 then C (x, y - 1) ∧ ¬ C (x, y)
  else if k = 1 then C (x, y) ∧ ¬ C (x, y - 1)
  else if k = 2 then C (x - 1, y) ∧ ¬ C (x, y)
  else C (x, y) ∧ ¬ C (x - 1, y)

/-- The kind of an exterior edge of a list is decidable. -/
instance (C : List Cell) (k : Nat) (x y : Int) : Decidable (EdgeOK (· ∈ C) k x y) := by
  unfold EdgeOK; infer_instance

/-- The exterior edges of the list `C` with their kinds. -/
def extEdges (C : List Cell) : List (Nat × Int × Int) :=
  C.flatMap (fun c => [(0, c.1, c.2 + 1), (1, c.1, c.2), (2, c.1 + 1, c.2), (3, c.1, c.2)].filter
    (fun e => decide (EdgeOK (· ∈ C) e.1 e.2.1 e.2.2)))

theorem edgeOK_of_mem {C : List Cell} {e : Nat × Int × Int} (h : e ∈ extEdges C) :
    EdgeOK (· ∈ C) e.1 e.2.1 e.2.2 := by
  obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp h
  exact of_decide_eq_true (List.mem_filter.mp hc).2

theorem mem_extEdges_E {C : List Cell} {x y : Int} (h : ExtE (· ∈ C) x y) :
    (0, x, y) ∈ extEdges C ∨ (1, x, y) ∈ extEdges C := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inr (List.mem_flatMap.mpr ⟨(x, y), h1, List.mem_filter.mpr ⟨by simp, ?_⟩⟩)
    exact decide_eq_true (by unfold EdgeOK; exact ⟨h1, h2⟩)
  · refine Or.inl (List.mem_flatMap.mpr ⟨(x, y - 1), h2, List.mem_filter.mpr ⟨?_, ?_⟩⟩)
    · exact List.mem_cons.mpr (Or.inl (Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))))
    · exact decide_eq_true (by unfold EdgeOK; exact ⟨h2, h1⟩)

theorem mem_extEdges_N {C : List Cell} {x y : Int} (h : ExtN (· ∈ C) x y) :
    (2, x, y) ∈ extEdges C ∨ (3, x, y) ∈ extEdges C := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inr (List.mem_flatMap.mpr ⟨(x, y), h1, List.mem_filter.mpr ⟨by simp, ?_⟩⟩)
    exact decide_eq_true (by unfold EdgeOK; exact ⟨h1, h2⟩)
  · refine Or.inl (List.mem_flatMap.mpr ⟨(x - 1, y), h2, List.mem_filter.mpr ⟨?_, ?_⟩⟩)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons.mpr
        (Or.inl (Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)))))
    · exact decide_eq_true (by unfold EdgeOK; exact ⟨h2, h1⟩)

/-- The height of an exterior edge with its kind, for the root `⟨H⟩`. -/
def edgeHt {m s : Nat} (β : Cell → FP m s) (e : Nat × Int × Int) : Nat :=
  if e.1 < 2 then htE true β e.2.1 e.2.2 else htN true β e.2.1 e.2.2

/-- An element of `d :: l` where `f` is largest. -/
def argmaxBy {α : Type} (f : α → Nat) : List α → α → α
  | [], d => d
  | p :: l, d => argmaxBy f l (if f d < f p then p else d)

theorem argmaxBy_spec {α : Type} (f : α → Nat) :
    ∀ (l : List α) (d : α), (∀ p, p ∈ d :: l → f p ≤ f (argmaxBy f l d)) ∧
      argmaxBy f l d ∈ d :: l := by
  intro l
  induction l with
  | nil => intro d; exact ⟨fun p hp => by rw [List.mem_singleton.mp hp]; exact Nat.le_refl _,
      List.mem_cons_self⟩
  | cons q l ih =>
    intro d
    obtain ⟨h1, h2⟩ := ih (if f d < f q then q else d)
    refine ⟨fun p hp => ?_, ?_⟩
    · unfold argmaxBy
      rcases List.mem_cons.mp hp with rfl | hp
      · by_cases hlt : f p < f q
        · have := h1 q (by rw [ite_eq_left hlt]; exact List.mem_cons_self); omega
        · exact h1 p (by rw [ite_eq_right hlt]; exact List.mem_cons_self)
      · rcases List.mem_cons.mp hp with rfl | hp
        · by_cases hlt : f d < f p
          · exact h1 p (by rw [ite_eq_left hlt]; exact List.mem_cons_self)
          · have := h1 d (by rw [ite_eq_right hlt]; exact List.mem_cons_self); omega
        · exact h1 p (List.mem_cons_of_mem _ hp)
    · unfold argmaxBy
      rcases List.mem_cons.mp h2 with h | h
      · rw [h]
        by_cases hlt : f d < f q
        · rw [ite_eq_left hlt]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [ite_eq_right hlt]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-- The edge of maximal height bounds all exterior edges. -/
theorem maxExt_of_argmax {C : List Cell} {β : Cell → FP m s} {e : Nat × Int × Int}
    (he : ∀ e', e' ∈ extEdges C → edgeHt β e' ≤ edgeHt β e) :
    MaxExt true (· ∈ C) β (edgeHt β e) := by
  refine ⟨fun x y h => ?_, fun x y h => ?_⟩
  · rcases mem_extEdges_E h with h' | h'
    · exact he _ h'
    · exact he _ h'
  · rcases mem_extEdges_N h with h' | h'
    · exact he _ h'
    · exact he _ h'

/-! ### The round in the frame of the chosen edge -/

/-- **The round in the frame of an exterior edge with its kind.** -/
def frameRound (m n r s : Nat) (C : List Cell) (β₁ : Cell → FP m s) (β₂ : Cell → FP r n)
    (e : Nat × Int × Int) : Option (Cell → Bool) :=
  if e.1 = 0 then nround m n r s C β₁ β₂ e.2.1 e.2.2
  else if e.1 = 1 then
    (nround m n r s (C.map rfC) (rfL β₁) (rfL β₂) e.2.1 (-e.2.2)).map (fun X c => X (rfC c))
  else if e.1 = 2 then
    (nround s r n m (C.map swapC) (trL β₁) (trL β₂) e.2.2 e.2.1).map (fun X c => X (swapC c))
  else
    (nround s r n m ((C.map swapC).map rfC) (rfL (trL β₁)) (rfL (trL β₂)) e.2.2 (-e.2.1)).map
      (fun X c => X (rfC (swapC c)))

/-- **One round on the list `C`**: the cells to remove, or `none` to reject. -/
def genRound (m n r s : Nat) (C : List Cell) : Option (Cell → Bool) :=
  match bptsL C, extEdges C with
  | o :: _, e₀ :: es =>
    frameRound m n r s C (betaL C o) (betaL C o)
      (argmaxBy (edgeHt (betaL (m := m) (s := s) C o)) es e₀)
  | _, _ => none

theorem mem_rf_swap (C : List Cell) :
    (· ∈ (C.map swapC).map rfC) = rfD (trD (· ∈ C)) := by
  rw [mem_map_rfC, mem_map_swapC']

theorem mem_map_rfC' (C : List Cell) (c : Cell) : c ∈ C.map rfC ↔ rfC c ∈ C := by
  constructor
  · intro h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
    rw [rfC_rfC]; exact hd
  · intro h
    exact List.mem_map.mpr ⟨_, h, rfC_rfC c⟩

theorem rfD_comp (X : Cell → Bool) : rfD (fun c => X (rfC c) = true) = (fun c => X c = true) := by
  funext c
  show (X (rfC (rfC c)) = true) = (X c = true)
  rw [rfC_rfC]

theorem trD_comp (X : Cell → Bool) : trD (fun c => X (swapC c) = true) = (fun c => X c = true) :=
  rfl

theorem rfD_trD_comp (X : Cell → Bool) :
    rfD (trD (fun c => X (rfC (swapC c)) = true)) = (fun c => X c = true) := by
  funext c
  show (X (rfC (rfC c)) = true) = (X c = true)
  rw [rfC_rfC]

/-- The four outcomes of a round in a frame that removes a set. -/
theorem frameRound_some (hg : IsGenPair m n r s) {C : List Cell} {β₁ : Cell → FP m s}
    {β₂ : Cell → FP r n} {e : Nat × Int × Int} (he : EdgeOK (· ∈ C) e.1 e.2.1 e.2.2)
    {X : Cell → Bool} (h : frameRound m n r s C β₁ β₂ e = some X) :
    (e.1 = 0 ∧ NStep m n r s (· ∈ C) β₁ β₂ e.2.1 e.2.2 (fun c => X c = true)) ∨
    (e.1 = 1 ∧ NStep m n r s (rfD (· ∈ C)) (rfL β₁) (rfL β₂) e.2.1 (-e.2.2)
      (rfD (fun c => X c = true))) ∨
    (e.1 = 2 ∧ NStep s r n m (trD (· ∈ C)) (trL β₁) (trL β₂) e.2.2 e.2.1
      (trD (fun c => X c = true))) ∨
    (e.1 ≠ 0 ∧ e.1 ≠ 1 ∧ e.1 ≠ 2 ∧ NStep s r n m (rfD (trD (· ∈ C))) (rfL (trL β₁))
      (rfL (trL β₂)) e.2.2 (-e.2.1) (rfD (trD (fun c => X c = true)))) := by
  obtain ⟨k, x, y⟩ := e
  dsimp only at he h ⊢
  unfold frameRound at h
  unfold EdgeOK at he
  dsimp only at h
  by_cases h0 : k = 0
  · rw [ite_eq_left h0] at h he
    exact Or.inl ⟨h0, nround_some hg he.2 h⟩
  rw [ite_eq_right h0] at h he
  by_cases h1 : k = 1
  · rw [ite_eq_left h1] at h he
    obtain ⟨X', hX', rfl⟩ := Option.map_eq_some_iff.mp h
    have hout : (x, -y) ∉ C.map rfC := by
      rw [mem_map_rfC']
      show (x, -(-y) - 1) ∉ C
      rw [show -(-y) - 1 = y - 1 by omega]; exact he.2
    have := nround_some hg hout hX'
    rw [mem_map_rfC] at this
    exact Or.inr (Or.inl ⟨h1, by rw [rfD_comp]; exact this⟩)
  rw [ite_eq_right h1] at h he
  by_cases h2 : k = 2
  · rw [ite_eq_left h2] at h he
    obtain ⟨X', hX', rfl⟩ := Option.map_eq_some_iff.mp h
    have hout : (y, x) ∉ C.map swapC := by
      rw [mem_map_swapC]; exact he.2
    have := nround_some (hg.trans) hout hX'
    rw [mem_map_swapC'] at this
    exact Or.inr (Or.inr (Or.inl ⟨h2, by rw [trD_comp]; exact this⟩))
  rw [ite_eq_right h2] at h he
  obtain ⟨X', hX', rfl⟩ := Option.map_eq_some_iff.mp h
  have hout : (y, -x) ∉ (C.map swapC).map rfC := by
    rw [mem_map_rfC', mem_map_swapC]
    show (-(-x) - 1, y) ∉ C
    rw [show -(-x) - 1 = x - 1 by omega]; exact he.2
  have := nround_some (hg.trans) hout hX'
  rw [mem_rf_swap] at this
  exact Or.inr (Or.inr (Or.inr ⟨h0, h1, h2, by rw [rfD_trD_comp]; exact this⟩))

/-- The four outcomes of a round in a frame that rejects. -/
theorem frameRound_none (hg : IsGenPair m n r s) {C : List Cell} {β₁ : Cell → FP m s}
    {β₂ : Cell → FP r n} {e : Nat × Int × Int} (he : EdgeOK (· ∈ C) e.1 e.2.1 e.2.2)
    (h : frameRound m n r s C β₁ β₂ e = none) :
    (e.1 = 0 ∧ NReject m n r s (· ∈ C) β₁ β₂ e.2.1 e.2.2) ∨
    (e.1 = 1 ∧ NReject m n r s (rfD (· ∈ C)) (rfL β₁) (rfL β₂) e.2.1 (-e.2.2)) ∨
    (e.1 = 2 ∧ NReject s r n m (trD (· ∈ C)) (trL β₁) (trL β₂) e.2.2 e.2.1) ∨
    (e.1 ≠ 0 ∧ e.1 ≠ 1 ∧ e.1 ≠ 2 ∧ NReject s r n m (rfD (trD (· ∈ C))) (rfL (trL β₁))
      (rfL (trL β₂)) e.2.2 (-e.2.1)) := by
  obtain ⟨k, x, y⟩ := e
  dsimp only at he h ⊢
  unfold frameRound at h
  unfold EdgeOK at he
  dsimp only at h
  by_cases h0 : k = 0
  · rw [ite_eq_left h0] at h he
    exact Or.inl ⟨h0, nround_none hg he.2 h⟩
  rw [ite_eq_right h0] at h he
  by_cases h1 : k = 1
  · rw [ite_eq_left h1] at h he
    have hX' := Option.map_eq_none_iff.mp h
    have hout : (x, -y) ∉ C.map rfC := by
      rw [mem_map_rfC']
      show (x, -(-y) - 1) ∉ C
      rw [show -(-y) - 1 = y - 1 by omega]; exact he.2
    have := nround_none hg hout hX'
    rw [mem_map_rfC] at this
    exact Or.inr (Or.inl ⟨h1, this⟩)
  rw [ite_eq_right h1] at h he
  by_cases h2 : k = 2
  · rw [ite_eq_left h2] at h he
    have hX' := Option.map_eq_none_iff.mp h
    have hout : (y, x) ∉ C.map swapC := by
      rw [mem_map_swapC]; exact he.2
    have := nround_none (hg.trans) hout hX'
    rw [mem_map_swapC'] at this
    exact Or.inr (Or.inr (Or.inl ⟨h2, this⟩))
  rw [ite_eq_right h2] at h he
  have hX' := Option.map_eq_none_iff.mp h
  have hout : (y, -x) ∉ (C.map swapC).map rfC := by
    rw [mem_map_rfC', mem_map_swapC]
    show (-(-x) - 1, y) ∉ C
    rw [show -(-x) - 1 = x - 1 by omega]; exact he.2
  have := nround_none (hg.trans) hout hX'
  rw [mem_rf_swap] at this
  exact Or.inr (Or.inr (Or.inr ⟨h0, h1, h2, this⟩))

end Tiling.Rect2
