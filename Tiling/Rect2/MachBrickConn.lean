module

public import Tiling.Rect2.BrickRegions
import Lean.Elab.Tactic.Omega

/-!
# Common factors: class sets of finite sets with a connected complement

The complement of every class set of the brick tiling of a finite set `D` is connected
whenever the complement of `D` is connected (`connected_compl_classSet_cc`); `D` need not be
connected.
The proof is the one for regions: a bounded component of the complement of a class set would
give a union of bricks whose neighbors lie in `D`, hence a part of `D` with two different tilings
by bricks.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

section classes

variable (a b : Nat) (ha : 0 < a) (hb : 0 < b) {D : Cell → Prop} (hfin : IsFinite D)
  (hcc : Connected (fun c => ¬ D c))
  {B : List (Nat × Nat × Cell)} (hB : IsRectTiling [(a, b)] D B) (i j : Int)
include ha hb hfin hcc hB

/-- A bounded component of the complement of a class set does not exist. -/
theorem no_bounded_component_cc (N : Nat) (Z₀ : Cell) (hZ₀ : ¬ classSet a b B i j Z₀)
    (hbd : ∀ W, Joined (fun Z => ¬ classSet a b B i j Z) Z₀ W → InSq N W) : False := by
  classical
  let Q := classSet a b B i j
  let C : Cell → Prop := fun W => Joined (fun Z => ¬ Q Z) Z₀ W
  let P : Cell → Prop := fun c => ∃ W, C W ∧ InRect a b (brickAt a b i j W) c
  -- cells adjacent to `P` from outside lie in a brick of the class set outside `C`
  have adj : ∀ p c, P p → ¬ P c → Adjacent p c →
      Q (brickOf a b i j c) ∧ ¬ C (brickOf a b i j c) := by
    intro p c hp hc hpc
    obtain ⟨W, hW, hpW⟩ := hp
    have hcW' := inRect_brickOf a b ha hb i j c
    have hnC : ¬ C (brickOf a b i j c) := fun h => hc ⟨_, h, hcW'⟩
    refine ⟨?_, hnC⟩
    rcases brick_adjacent a b hpW hcW' hpc with e | e
    · rw [← e] at hnC; exact absurd hW hnC
    · apply Classical.byContradiction
      intro hQ
      exact hnC (.step hW e hQ)
  have adjD : ∀ p c, P p → ¬ P c → Adjacent p c → D c := by
    intro p c hp hc hpc
    exact tiling_mem hB (adj p c hp hc hpc).1 (inRect_brickOf a b ha hb i j c)
  -- `P` lies in `D`
  have hPD : ∀ c, P c → D c := by
    intro c hc
    apply Classical.byContradiction
    intro hcD
    obtain ⟨cells, hcells⟩ := hfin
    let Y : Int := max (yMax cells) (j + b * (N : Int) + b) + 1
    have hf : ¬ D (0, Y) := by
      intro h
      have := le_yMax (hcells _ h)
      dsimp only at this
      omega
    have hfP : ¬ P (0, Y) := by
      rintro ⟨W, hW, hfW⟩
      have := hbd W hW
      unfold InSq at this
      unfold InRect brickAt at hfW
      dsimp only at hfW
      have : (b : Int) * W.2 ≤ b * N := Int.mul_le_mul_of_nonneg_left this.2.2.2 (by omega)
      omega
    obtain ⟨e₁, e₂, h1, h2, h3, h4⟩ := exists_exit (hcc c (0, Y) hcD hf) hc hfP
    exact h4 (adjD e₁ e₂ h1 h2 h3)
  -- a brick of `B` that meets `P` lies in `P`
  have hBP : ∀ u, u ∈ B → ∀ c c', Covers u c → Covers u c' → P c → P c' := by
    intro u hu c c' hc hc' hPc
    apply Classical.byContradiction
    intro hPc'
    obtain ⟨e₁, e₂, h1, h2, h3, h4⟩ := exists_exit (joined_rect _ _ _ c c' hc hc') hPc hPc'
    obtain ⟨hQ, hnC⟩ := adj e₁ e₂ h1 h2 h3
    have e := tiling_eq_of_covers hB hu hQ h4 (inRect_brickOf a b ha hb i j e₂)
    obtain ⟨W, hW, hcW⟩ := hPc
    have hcW'' : InRect a b (brickAt a b i j (brickOf a b i j e₂)) c := by
      have : Covers (a, b, brickAt a b i j (brickOf a b i j e₂)) c := by rw [← e]; exact hc
      exact this
    have := (brickOf_eq a b hcW).symm.trans (brickOf_eq a b hcW'')
    rw [this] at hW
    exact hnC hW
  -- the first tiling of `P`: bricks of `B`
  have t1 := tiling_filter hB (fun u => decide (∃ c, Covers u c ∧ P c))
  have t1' : IsRectTiling [(a, b)] P (B.filter (fun u => decide (∃ c, Covers u c ∧ P c))) := by
    refine tiling_congr t1 (fun c => ⟨?_, ?_⟩)
    · rintro ⟨u, hu, hP, hc⟩
      simp only [decide_eq_true_eq] at hP
      obtain ⟨c', hc', hPc'⟩ := hP
      exact hBP u hu c' c hc' hc hPc'
    · intro hc
      obtain ⟨u, hu, hcu⟩ := tiling_cover hB (hPD c hc)
      exact ⟨u, hu, by simp only [decide_eq_true_eq]; exact ⟨c, hcu, hc⟩, hcu⟩
  -- the second tiling of `P`: the bricks of the grid with indices in `C`
  let Ws : List Cell := dedup ((sqCells N).filter (fun W => decide (C W)))
  have hWs : ∀ W, W ∈ Ws ↔ C W := by
    intro W
    rw [mem_dedup, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨mem_sqCells N W (hbd W h), h⟩⟩
  have t2 : IsRectTiling [(a, b)] P (Ws.map (fun W => (a, b, brickAt a b i j W))) := by
    refine ⟨fun u hu => ?_, ?_, fun c => ⟨?_, ?_⟩⟩
    · obtain ⟨W, _, rfl⟩ := List.mem_map.mp hu
      exact List.mem_singleton.mpr rfl
    · refine List.pairwise_map.mpr ((nodup_dedup _).imp (fun {W W'} hne c hc => ?_))
      exact hne ((brickOf_eq a b hc.1).symm.trans (brickOf_eq a b hc.2))
    · rintro ⟨W, hW, hcW⟩
      exact ⟨_, List.mem_map.mpr ⟨W, (hWs W).mpr hW, rfl⟩, hcW⟩
    · rintro ⟨u, hu, hcu⟩
      obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hu
      exact ⟨W, (hWs W).mp hW, hcu⟩
  -- uniqueness
  obtain ⟨cells, hcells⟩ := hfin
  have huniq := tiling_one_unique a b ha hb P cells (fun c hc => hcells c (hPD c hc)) t2 t1'
  have hZ₀C : C Z₀ := .refl Z₀
  have := (huniq (a, b, brickAt a b i j Z₀)).mp
    (List.mem_map.mpr ⟨Z₀, (hWs Z₀).mpr hZ₀C, rfl⟩)
  exact hZ₀ (List.mem_filter.mp this).1

/-- **The complement of a class set is connected**, for every finite set with a connected
complement. -/
theorem connected_compl_classSet_cc : Connected (fun Z => ¬ classSet a b B i j Z) := by
  classical
  obtain ⟨qs, hqs⟩ := isFinite_classSet a b ha hb (B := B) i j
  let N := absBound qs
  have hsq : ∀ Z, classSet a b B i j Z → InSq N Z := fun Z hZ => inSq_absBound (hqs Z hZ)
  have hF : ¬ classSet a b B i j (0, (N : Int) + 1) := by
    intro h; have := hsq _ h; unfold InSq at this; dsimp only at this; omega
  apply connected_of_joined_root _ (0, (N : Int) + 1) hF
  intro Z hZ
  by_cases hout : ∃ W, Joined (fun Z => ¬ classSet a b B i j Z) Z W ∧ ¬ InSq N W
  · obtain ⟨W, hZW, hW⟩ := hout
    have hWF := (joined_far N W hW).mono (fun x hx hQ => hx (hsq x hQ))
    have hWQ : ¬ classSet a b B i j W := fun h => hW (hsq W h)
    exact (hZW.trans hWF).symm hZ
  · exact absurd (fun W hW => Classical.byContradiction fun h => hout ⟨W, hW, h⟩)
      (fun hbd => no_bounded_component_cc a b ha hb hfin hcc hB i j N Z hZ hbd)

end classes

end Tiling.Rect2
