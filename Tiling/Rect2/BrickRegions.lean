module

public import Tiling.Rect2.Bricks
import Lean.Elab.Tactic.Omega

/-!
# Common factors: the class sets split into regions

Let `B` be the tiling of a region `D` by bricks `a × b`. For every class `(i, j)` the
complement of the class set `Q = classSet a b B i j` is connected (`connected_compl_classSet`).
Hence every component of `Q` is a region (`isRegion_comp_classSet`), different components are
not adjacent, and `Q` has a tiling exactly if each of its components has one.

The proof follows a component `C` of the complement of `Q`. If `C` reaches the outside of a
square that contains `Q`, it is joined to a fixed cell far away. Otherwise `C` is finite; let
`P` be the union of the bricks of the grid of class `(i, j)` with indices in `C`. A cell
adjacent to `P` from outside lies in a brick of the grid whose index is adjacent to `C` and
therefore belongs to `Q`; so it lies in `D`. As the complement of `D` is connected and
unbounded, `P ⊆ D`. A brick of `B` that meets `P` lies in `P`, since otherwise it would share a
cell with a brick of class `(i, j)` outside `P`. So `P` is tiled by bricks of `B`, and also by the
bricks of the grid with indices in `C`; by the uniqueness of tilings by one rectangle these are
the same, and then `C` would meet `Q`.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-! ### Walks and exits -/

/-- A walk along a row between two cells. -/
theorem joined_row (S : Cell → Prop) (y x₁ x₂ : Int)
    (h : ∀ x, (x₁ ≤ x ∧ x ≤ x₂) ∨ (x₂ ≤ x ∧ x ≤ x₁) → S (x, y)) :
    Joined S (x₁, y) (x₂, y) := by
  by_cases hle : x₁ ≤ x₂
  · have := joined_east S x₁ y (x₂ - x₁).toNat (fun i h1 h2 => h _ (Or.inl ⟨by omega, by omega⟩))
    have e : (x₁ + ((x₂ - x₁).toNat : Int), y) = (x₂, y) := by congr 1; omega
    rw [e] at this
    exact this
  · have := joined_west S x₁ y (x₁ - x₂).toNat (fun i h1 h2 => h _ (Or.inr ⟨by omega, by omega⟩))
    have e : (x₁ - ((x₁ - x₂).toNat : Int), y) = (x₂, y) := by congr 1; omega
    rw [e] at this
    exact this

/-- A walk along a column between two cells. -/
theorem joined_col (S : Cell → Prop) (x y₁ y₂ : Int)
    (h : ∀ y, (y₁ ≤ y ∧ y ≤ y₂) ∨ (y₂ ≤ y ∧ y ≤ y₁) → S (x, y)) :
    Joined S (x, y₁) (x, y₂) := by
  by_cases hle : y₁ ≤ y₂
  · have := joined_south S x y₁ (y₂ - y₁).toNat (fun i h1 h2 => h _ (Or.inl ⟨by omega, by omega⟩))
    have e : (x, y₁ + ((y₂ - y₁).toNat : Int)) = (x, y₂) := by congr 1; omega
    rw [e] at this
    exact this
  · have := joined_north S x y₁ (y₁ - y₂).toNat (fun i h1 h2 => h _ (Or.inr ⟨by omega, by omega⟩))
    have e : (x, y₁ - ((y₁ - y₂).toNat : Int)) = (x, y₂) := by congr 1; omega
    rw [e] at this
    exact this

/-- The square `[-N, N]²`. -/
def InSq (N : Nat) (c : Cell) : Prop := -(N : Int) ≤ c.1 ∧ c.1 ≤ N ∧ -(N : Int) ≤ c.2 ∧ c.2 ≤ N

/-- Every cell outside the square `[-N, N]²` is joined to the cell `(0, N + 1)` outside the
square. -/
theorem joined_far (N : Nat) (c : Cell) (hc : ¬ InSq N c) :
    Joined (fun x => ¬ InSq N x) c (0, (N : Int) + 1) := by
  obtain ⟨x, y⟩ := c
  unfold InSq at hc
  dsimp only at hc
  have top : ∀ x', Joined (fun x => ¬ InSq N x) (x', (N : Int) + 1) (0, (N : Int) + 1) :=
    fun x' => joined_row _ _ _ _ (fun x'' _ => by unfold InSq; dsimp only; omega)
  by_cases hx : x < -(N : Int) ∨ (N : Int) < x
  · refine (joined_col _ x y ((N : Int) + 1) (fun y' _ => ?_)).trans (top x)
    unfold InSq; dsimp only; omega
  · by_cases hy : (N : Int) < y
    · refine (joined_col _ x y ((N : Int) + 1) (fun y' hy' => ?_)).trans (top x)
      unfold InSq; dsimp only; omega
    · -- below the square: to the column `N + 1`, then up
      have h1 : Joined (fun x => ¬ InSq N x) (x, y) ((N : Int) + 1, y) :=
        joined_row _ _ _ _ (fun x' _ => by unfold InSq; dsimp only; omega)
      have h2 : Joined (fun x => ¬ InSq N x) ((N : Int) + 1, y) ((N : Int) + 1, (N : Int) + 1) :=
        joined_col _ _ _ _ (fun y' _ => by unfold InSq; dsimp only; omega)
      exact (h1.trans h2).trans (top _)

/-- A path that starts in a set `P` and ends outside it leaves `P` through two adjacent cells,
the second of which is a cell of the path after its start. -/
theorem exists_exit {S P : Cell → Prop} {x y : Cell} (h : Joined S x y) (hx : P x)
    (hy : ¬ P y) : ∃ e₁ e₂, P e₁ ∧ ¬ P e₂ ∧ Adjacent e₁ e₂ ∧ S e₂ := by
  induction h with
  | refl => exact absurd hx hy
  | @step d e _ adj mem ih =>
    by_cases hd : P d
    · exact ⟨d, e, hd, hy, adj, mem⟩
    · exact ih hd

/-- The cells of the square `[-N, N]²`. -/
def sqCells (N : Nat) : List Cell :=
  (List.range (2 * N + 1)).flatMap
    (fun (k : Nat) => (List.range (2 * N + 1)).map
      (fun (l : Nat) => ((k : Int) - N, (l : Int) - N)))

theorem mem_sqCells (N : Nat) (c : Cell) (h : InSq N c) : c ∈ sqCells N := by
  unfold InSq at h
  unfold sqCells
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  refine ⟨(c.1 + N).toNat, by omega, (c.2 + N).toNat, by omega, ?_⟩
  ext <;> dsimp only <;> omega

/-- A bound for the absolute values of the coordinates of the cells of a list. -/
def absBound (l : List Cell) : Nat := lsum (fun c => c.1.natAbs + c.2.natAbs) l

theorem inSq_absBound {l : List Cell} {c : Cell} (h : c ∈ l) : InSq (absBound l) c := by
  have : c.1.natAbs + c.2.natAbs ≤ absBound l := by
    unfold absBound
    induction l with
    | nil => simp at h
    | cons d l ih =>
      simp only [lsum_cons]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h; omega
  unfold InSq
  omega

/-! ### The complement of a class set is connected -/

section classes

variable (a b : Nat) (ha : 0 < a) (hb : 0 < b) {D : Cell → Prop} (hD : IsRegion D)
  {B : List (Nat × Nat × Cell)} (hB : IsRectTiling [(a, b)] D B) (i j : Int)
include ha hb hD hB

omit hD hB in
theorem isFinite_classSet : IsFinite (classSet a b B i j) := by
  refine ⟨B.map (fun t => brickOf a b i j t.2.2), fun Z hZ => ?_⟩
  exact List.mem_map.mpr ⟨_, hZ, brickOf_brickAt a b ha hb i j Z⟩

/-- A bounded component of the complement of a class set does not exist. -/
theorem no_bounded_component (N : Nat) (Z₀ : Cell) (hZ₀ : ¬ classSet a b B i j Z₀)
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
    obtain ⟨cells, hcells⟩ := hD.2.1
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
    obtain ⟨e₁, e₂, h1, h2, h3, h4⟩ := exists_exit (hD.2.2.2 c (0, Y) hcD hf) hc hfP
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
  obtain ⟨cells, hcells⟩ := hD.2.1
  have huniq := tiling_one_unique a b ha hb P cells (fun c hc => hcells c (hPD c hc)) t2 t1'
  have hZ₀C : C Z₀ := .refl Z₀
  have := (huniq (a, b, brickAt a b i j Z₀)).mp
    (List.mem_map.mpr ⟨Z₀, (hWs Z₀).mpr hZ₀C, rfl⟩)
  exact hZ₀ (List.mem_filter.mp this).1

/-- **The complement of a class set is connected.** -/
theorem connected_compl_classSet : Connected (fun Z => ¬ classSet a b B i j Z) := by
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
      (fun hbd => no_bounded_component a b ha hb hD hB i j N Z hZ hbd)

/-- **Components of a class set are regions.** -/
theorem isRegion_comp_classSet {Z : Cell} (hZ : classSet a b B i j Z) :
    IsRegion (comp (classSet a b B i j) Z) :=
  isRegion_comp (isFinite_classSet a b ha hb (B := B) i j)
    (connected_compl_classSet a b ha hb hD hB i j) hZ

end classes

/-- **The reduction by bricks, with regions.** Let every rectangle of `sizes` have a width
divisible by `a` and a height divisible by `b`, and let `B` be the tiling of the region `D` by
bricks `a × b`. Then `D` has a tiling by `sizes` exactly if every component of every class set
has a tiling by the reduced sizes, and these components are regions. -/
theorem tileable_iff_class_components (a b : Nat) (ha : 0 < a) (hb : 0 < b)
    {sizes : List (Nat × Nat)} (hdiv : ∀ z, z ∈ sizes → a ∣ z.1 ∧ b ∣ z.2) {D : Cell → Prop}
    (hD : IsRegion D) {B : List (Nat × Nat × Cell)} (hB : IsRectTiling [(a, b)] D B) :
    (Tileable sizes D ↔
      ∀ i j : Nat, i < a → j < b → ∀ Z, classSet a b B i j Z →
        Tileable (reduceSizes a b sizes) (comp (classSet a b B i j) Z)) ∧
    (∀ (i j : Int) Z, classSet a b B i j Z → IsRegion (comp (classSet a b B i j) Z)) := by
  refine ⟨?_, fun i j Z hZ => isRegion_comp_classSet a b ha hb hD hB i j hZ⟩
  rw [tileable_iff_classes a b ha hb hdiv hD.2.1 hB]
  constructor
  · intro h i j hi hj Z _
    exact tileable_comp (h i j hi hj) Z
  · intro h i j hi hj
    exact (tileable_iff_comp (isFinite_classSet a b ha hb (B := B) i j)).mpr (h i j hi hj)

end Tiling.Rect2
