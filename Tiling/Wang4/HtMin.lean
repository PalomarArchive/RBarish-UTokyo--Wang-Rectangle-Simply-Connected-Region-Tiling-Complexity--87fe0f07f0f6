module

public import Tiling.Wang4.HtRowSys
public import Tiling.Wang4.HtSeq
public import Tiling.Grid.Rank
public import Tiling.Wang4.Instance
import Lean.Elab.Tactic.Omega

/-!
# The palette `{1, 2, 4, 9}`: tilings with the least number of monomers

In a tiling by `{1, 2, 4, 9}`, a *monomer* is a cell with south color `1` (the tile `0010`). A
cell below a monomer has north color `1`, so it is the tile `1001`.

Let every monomer have a cell below it (no south side of the set is a boundary edge of frame
color `1`), and take a tiling with the least number of monomers (`exists_min_of_exists`). Then
between two monomers `(Y, y)` and `(Y', y)` of a row there is a monomer or a cell with north
color `1` (`no_free_segment`). Otherwise the cells between them have the colors `1, 0, 1, …`
on their cuts, so `Y' - Y` is odd, and the cells `Y, …, Y'` can be covered by horizontal
dominoes (`0100` and `0001`) while the two cells below the monomers become `0001`: a tiling
with two monomers less.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling

/-- The number of monomers of a tiling among the cells of a list. -/
def monoCount (L : List Cell) (tile : Cell → WangTile) : Nat :=
  (L.filter fun c => decide ((tile c).south = 1)).length

/-- A property that holds for some element holds for an element with the least value of `f`. -/
theorem exists_min_of_exists {α : Type} (P : α → Prop) (f : α → Nat) (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → f a ≤ f b := by
  obtain ⟨a₀, ha₀⟩ := h
  obtain ⟨n, ⟨a, ha, hfa⟩, hmin⟩ := exists_least (fun n => ∃ a, P a ∧ f a = n) ⟨f a₀, a₀, ha₀, rfl⟩
  refine ⟨a, ha, fun b hb => Nat.le_of_not_lt fun hlt => hmin (f b) ?_ ⟨b, hb, rfl⟩⟩
  omega

section

variable {S : Cell → Prop} {frame : Cell → Side → Nat} {tile : Cell → WangTile}

theorem tile_facts (ht : IsWangTiling (paletteTiles [1, 2, 4, 9]) S frame tile) {c : Cell}
    (hc : S c) :
    (tile c).north ≤ 1 ∧ (tile c).east ≤ 1 ∧ (tile c).south ≤ 1 ∧ (tile c).west ≤ 1 ∧
      (tile c).east + (tile c).south + (tile c).west = 1 ∧ (tile c).north ≤ (tile c).west :=
  by
  obtain ⟨⟨b1, b2, b3, b4⟩, h1, h2⟩ := (mem_palette_1_2_4_9 _).mp (ht c hc).1
  exact ⟨b1, b2, b3, b4, h1, h2⟩

/-- The colors of two adjacent cells of a tiling agree. -/
theorem tiling_agree (ht : IsWangTiling (paletteTiles [1, 2, 4, 9]) S frame tile) {c : Cell}
    (hc : S c) (d : Side) (hn : S (neighbor c d)) :
    (tile c).color d = (tile (neighbor c d)).color d.opposite :=
  ((ht c hc).2 d).1 hn

/-- A boundary side of a tiling has the frame color. -/
theorem tiling_frame (ht : IsWangTiling (paletteTiles [1, 2, 4, 9]) S frame tile) {c : Cell}
    (hc : S c) (d : Side) (hn : ¬ S (neighbor c d)) : (tile c).color d = frame c d :=
  ((ht c hc).2 d).2 hn

/-- **No free segment between two monomers.** In a tiling with the least number of monomers,
in which every monomer has a cell below it, two monomers of a row have a monomer or a cell
with north color `1` strictly between them. -/
theorem no_free_segment {L : List Cell} (hL : ∀ c, S c → c ∈ L)
    (hnf : ∀ c, S c → ¬ S (c.1, c.2 + 1) → frame c .south ≠ 1)
    (ht : IsWangTiling (paletteTiles [1, 2, 4, 9]) S frame tile)
    (hmin : ∀ tile', IsWangTiling (paletteTiles [1, 2, 4, 9]) S frame tile' →
      monoCount L tile ≤ monoCount L tile')
    {y Y Y' : Int} (hlt : Y < Y') (hS : ∀ Z, Y ≤ Z → Z ≤ Y' → S (Z, y))
    (hY : (tile (Y, y)).south = 1) (hY' : (tile (Y', y)).south = 1)
    (hmid : ∀ Z, Y < Z → Z < Y' → (tile (Z, y)).south = 0 ∧ (tile (Z, y)).north = 0) :
    False := by
  have hSY := hS Y (Int.le_refl _) (Int.le_of_lt hlt)
  have hSY' := hS Y' (Int.le_of_lt hlt) (Int.le_refl _)
  have fY := tile_facts ht hSY
  have fY' := tile_facts ht hSY'
  -- the cells below the two monomers
  have below : ∀ Z, S (Z, y) → (tile (Z, y)).south = 1 →
      S (Z, y + 1) ∧ (tile (Z, y + 1)).north = 1 ∧ (tile (Z, y + 1)).east = 0 ∧
        (tile (Z, y + 1)).south = 0 ∧ (tile (Z, y + 1)).west = 1 := by
    intro Z hZ hm
    have hb : S (Z, y + 1) := by
      refine Classical.byContradiction fun hb => hnf _ hZ hb ?_
      rw [← tiling_frame ht hZ .south hb]
      exact hm
    have hn := tiling_agree ht hZ .south hb
    simp only [neighbor, WangTile.color, Side.opposite] at hn
    have f := tile_facts ht hb
    refine ⟨hb, by omega, by omega, by omega, by omega⟩
  obtain ⟨bY, nY, eY, sY, wY⟩ := below Y hSY hY
  obtain ⟨bY', nY', eY', sY', wY'⟩ := below Y' hSY' hY'
  -- the cut colors alternate between the two monomers, so `Y' - Y` is odd
  have alt : ∀ k : Nat, Y + k < Y' → (tile (Y + k, y)).east = k % 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Int.natCast_zero, Int.add_zero, Nat.zero_mod]
      omega
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hZ := hS (Y + (k + 1 : Nat)) (by omega) (by omega)
      have hZ' := hS (Y + k) (by omega) (by omega)
      have hag := tiling_agree ht hZ .west (by simp only [neighbor]; rw [show
        Y + ((k + 1 : Nat) : Int) - 1 = Y + k by omega]; exact hZ')
      simp only [neighbor, WangTile.color, Side.opposite,
        show Y + ((k + 1 : Nat) : Int) - 1 = Y + k by omega] at hag
      have f := tile_facts ht hZ
      have hm := (hmid _ (by omega) hk).1
      omega
  have hodd : (Y' - Y) % 2 = 1 := by
    have h1 := alt (Y' - Y - 1).toNat (by omega)
    have hZ' := hS (Y' - 1) (by omega) (by omega)
    have hag := tiling_agree ht hSY' .west (by simp only [neighbor]; exact hZ')
    simp only [neighbor, WangTile.color, Side.opposite] at hag
    rw [show Y + ((Y' - Y - 1).toNat : Int) = Y' - 1 by omega] at h1
    omega
  -- the new tiling
  let tile' : Cell → WangTile := fun c =>
    if c.2 = y ∧ Y ≤ c.1 ∧ c.1 ≤ Y' then
      (if (c.1 - Y) % 2 = 0 then ⟨0, 1, 0, 0⟩ else ⟨0, 0, 0, 1⟩)
    else if c = (Y, y + 1) ∨ c = (Y', y + 1) then ⟨0, 0, 0, 1⟩ else tile c
  -- the changed edges and their new colors
  let Chg : Cell → Side → Prop := fun c d =>
    (c.2 = y ∧ d = .east ∧ Y ≤ c.1 ∧ c.1 < Y') ∨ (c.2 = y ∧ d = .west ∧ Y < c.1 ∧ c.1 ≤ Y') ∨
      ((c = (Y, y) ∨ c = (Y', y)) ∧ d = .south) ∨
      ((c = (Y, y + 1) ∨ c = (Y', y + 1)) ∧ d = .north)
  let nv : Cell → Side → Nat := fun c d =>
    match d with
    | .east => if (c.1 - Y) % 2 = 0 then 1 else 0
    | .west => if (c.1 - Y) % 2 = 1 then 1 else 0
    | _ => 0
  have hYne : (Y, y + 1) ≠ (Y', y + 1) := by
    intro h; simp only [Prod.mk.injEq] at h; omega
  -- the new colors of a cell
  have hnew : ∀ c, S c → ∀ d, (tile' c).color d =
      (if Chg c d then nv c d else (tile c).color d) := by
    intro c hc d
    obtain ⟨X, Y₀⟩ := c
    by_cases hseg : Y₀ = y ∧ Y ≤ X ∧ X ≤ Y'
    · obtain ⟨rfl, h1, h2⟩ := hseg
      have hmidX : Y < X → X < Y' → (tile (X, Y₀)).south = 0 ∧ (tile (X, Y₀)).north = 0 :=
        hmid X
      have htile : tile' (X, Y₀) =
          (if (X - Y) % 2 = 0 then ⟨0, 1, 0, 0⟩ else ⟨0, 0, 0, 1⟩) := by
        show (if Y₀ = Y₀ ∧ Y ≤ X ∧ X ≤ Y' then _ else _) = _
        rw [ite_eq_left ⟨rfl, h1, h2⟩]
      rw [htile]
      cases d
      · -- north: unchanged, color `0`
        have hc : ¬ Chg (X, Y₀) .north := by
          rintro (⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩)
          · cases h
          · cases h
          · cases h
          · rcases h with h | h <;> simp only [Prod.mk.injEq] at h <;> omega
        rw [ite_eq_right hc]
        simp only [WangTile.color]
        by_cases hX : X = Y
        · subst hX; split <;> simp only [] <;> omega
        · by_cases hX' : X = Y'
          · subst hX'; split <;> simp only [] <;> omega
          · have := hmidX (by omega) (by omega)
            split <;> simp only [] <;> omega
      · -- east
        by_cases hX : X < Y'
        · have hc : Chg (X, Y₀) .east := Or.inl ⟨rfl, rfl, h1, hX⟩
          rw [ite_eq_left hc]
          simp only [WangTile.color, nv]
          split <;> rfl
        · have hc : ¬ Chg (X, Y₀) .east := by
            rintro (⟨-, -, -, h⟩ | ⟨-, h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩)
            · omega
            · cases h
            · cases h
            · cases h
          rw [ite_eq_right hc]
          have hX' : X = Y' := by omega
          subst hX'
          simp only [WangTile.color]
          rw [ite_eq_right (by omega)]
          dsimp only
          omega
      · -- south
        by_cases hX : X = Y ∨ X = Y'
        · have hc : Chg (X, Y₀) .south := by
            refine Or.inr (Or.inr (Or.inl ⟨?_, rfl⟩))
            rcases hX with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
          rw [ite_eq_left hc]
          simp only [WangTile.color, nv]
          split <;> rfl
        · have hc : ¬ Chg (X, Y₀) .south := by
            rintro (⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
            · cases h
            · cases h
            · rcases h with h | h <;> simp only [Prod.mk.injEq] at h <;> omega
            · cases h
          rw [ite_eq_right hc]
          have := hmidX (by omega) (by omega)
          simp only [WangTile.color]
          split <;> simp only [] <;> omega
      · -- west
        by_cases hX : Y < X
        · have hc : Chg (X, Y₀) .west := Or.inr (Or.inl ⟨rfl, rfl, hX, h2⟩)
          rw [ite_eq_left hc]
          simp only [WangTile.color, nv]
          by_cases hp : (X - Y) % 2 = 0
          · rw [ite_eq_left hp, ite_eq_right (by omega)]
          · rw [ite_eq_right hp, ite_eq_left (by omega)]
        · have hc : ¬ Chg (X, Y₀) .west := by
            rintro (⟨-, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩)
            · cases h
            · omega
            · cases h
            · cases h
          rw [ite_eq_right hc]
          have hX' : X = Y := by omega
          subst hX'
          simp only [WangTile.color, Int.sub_self, Int.zero_emod, ↓reduceIte]
          omega
    · have hseg' : ¬ (Y₀ = y ∧ Y ≤ X ∧ X ≤ Y') := hseg
      by_cases hsp : (X, Y₀) = (Y, y + 1) ∨ (X, Y₀) = (Y', y + 1)
      · have htile : tile' (X, Y₀) = ⟨0, 0, 0, 1⟩ := by
          show (if Y₀ = y ∧ Y ≤ X ∧ X ≤ Y' then _ else _) = _
          rw [ite_eq_right hseg', ite_eq_left hsp]
        rw [htile]
        have hold : (tile (X, Y₀)).east = 0 ∧ (tile (X, Y₀)).south = 0 ∧
            (tile (X, Y₀)).west = 1 := by
          rcases hsp with h | h <;> rw [h] <;> omega
        have hrow : Y₀ = y + 1 := by
          rcases hsp with h | h <;> simp only [Prod.mk.injEq] at h <;> omega
        cases d
        · have hc : Chg (X, Y₀) .north := Or.inr (Or.inr (Or.inr ⟨hsp, rfl⟩))
          rw [ite_eq_left hc]
          rfl
        · have hc : ¬ Chg (X, Y₀) .east := by
            rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩)
            · simp only at h; omega
            · simp only at h; omega
            · cases h
            · cases h
          rw [ite_eq_right hc]
          simp only [WangTile.color]
          omega
        · have hc : ¬ Chg (X, Y₀) .south := by
            rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
            · simp only at h; omega
            · simp only at h; omega
            · rcases h with h | h <;> simp only [Prod.mk.injEq] at h <;> omega
            · cases h
          rw [ite_eq_right hc]
          simp only [WangTile.color]
          omega
        · have hc : ¬ Chg (X, Y₀) .west := by
            rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩)
            · simp only at h; omega
            · simp only at h; omega
            · cases h
            · cases h
          rw [ite_eq_right hc]
          simp only [WangTile.color]
          omega
      · have htile : tile' (X, Y₀) = tile (X, Y₀) := by
          show (if Y₀ = y ∧ Y ≤ X ∧ X ≤ Y' then _ else _) = _
          rw [ite_eq_right hseg', ite_eq_right hsp]
        rw [htile]
        have hc : ¬ Chg (X, Y₀) d := by
          rintro (⟨h1, -, h2, h3⟩ | ⟨h1, -, h2, h3⟩ | ⟨h, -⟩ | ⟨h, -⟩)
          · exact hseg' ⟨h1, h2, by omega⟩
          · exact hseg' ⟨h1, by omega, h3⟩
          · rcases h with h | h <;> simp only [Prod.mk.injEq] at h <;>
              exact hseg' ⟨h.2, by omega, by omega⟩
          · exact hsp h
        rw [ite_eq_right hc]
  -- the changed edges are interior and seen alike from both sides
  have hsymm : ∀ c d, Chg c d → S (neighbor c d) ∧ Chg (neighbor c d) d.opposite ∧
      nv (neighbor c d) d.opposite = nv c d := by
    rintro ⟨X, Y₀⟩ d (⟨h1, rfl, h2, h3⟩ | ⟨h1, rfl, h2, h3⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩)
    · simp only at h1 h2 h3
      subst h1
      refine ⟨hS _ (by omega) (by omega), Or.inr (Or.inl ⟨rfl, rfl, by (try simp only [neighbor]); omega,
        by (try simp only [neighbor]); omega⟩), ?_⟩
      simp only [neighbor, Side.opposite, nv]
      by_cases hp : (X - Y) % 2 = 0
      · rw [ite_eq_left hp, ite_eq_left (by omega)]
      · rw [ite_eq_right hp, ite_eq_right (by omega)]
    · simp only at h1 h2 h3
      subst h1
      refine ⟨hS _ (by omega) (by omega), Or.inl ⟨rfl, rfl, by (try simp only [neighbor]); omega,
        by (try simp only [neighbor]); omega⟩, ?_⟩
      simp only [neighbor, Side.opposite, nv]
      by_cases hp : (X - 1 - Y) % 2 = 0
      · rw [ite_eq_left hp, ite_eq_left (by omega)]
      · rw [ite_eq_right hp, ite_eq_right (by omega)]
    · rcases h with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
      · exact ⟨bY, Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩)), rfl⟩
      · exact ⟨bY', Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, rfl⟩)), rfl⟩
    · rcases h with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
      · refine ⟨?_, Or.inr (Or.inr (Or.inl ⟨Or.inl ?_, rfl⟩)), rfl⟩
        · simp only [neighbor, Int.add_sub_cancel]; exact hSY
        · simp only [neighbor, Int.add_sub_cancel]
      · refine ⟨?_, Or.inr (Or.inr (Or.inl ⟨Or.inr ?_, rfl⟩)), rfl⟩
        · simp only [neighbor, Int.add_sub_cancel]; exact hSY'
        · simp only [neighbor, Int.add_sub_cancel]
  have hback : ∀ c d, Chg (neighbor c d) d.opposite → Chg c d := by
    intro c d h
    have := (hsymm _ _ h).2.1
    rwa [neighbor_neighbor_opposite, opposite_opposite] at this
  have ht' : IsWangTiling (paletteTiles [1, 2, 4, 9]) S frame tile' := by
    intro c hc
    refine ⟨?_, fun d => ⟨fun hn => ?_, fun hn => ?_⟩⟩
    · show (if c.2 = y ∧ Y ≤ c.1 ∧ c.1 ≤ Y' then _ else _) ∈ _
      split
      · split <;> decide
      · split
        · decide
        · exact (ht c hc).1
    · rw [hnew c hc, hnew _ hn]
      by_cases hch : Chg c d
      · rw [ite_eq_left hch, ite_eq_left (hsymm c d hch).2.1, (hsymm c d hch).2.2]
      · have hch' : ¬ Chg (neighbor c d) d.opposite := fun h => hch (hback c d h)
        rw [ite_eq_right hch, ite_eq_right hch']
        exact tiling_agree ht hc d hn
    · rw [hnew c hc]
      have hch : ¬ Chg c d := fun h => hn (hsymm c d h).1
      rw [ite_eq_right hch]
      exact tiling_frame ht hc d hn
  -- the new tiling has fewer monomers
  have hfewer : monoCount L tile' < monoCount L tile := by
    unfold monoCount
    apply Tiling.length_filter_lt_of_imp L _ _ _ (Y, y) (hL _ hSY)
    · simp only [decide_eq_true_eq]
      exact hY
    · simp only [decide_eq_false_iff_not]
      have := hnew _ hSY .south
      simp only [WangTile.color] at this
      rw [this, ite_eq_left (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩)))]
      simp only [nv]
      omega
    · intro c hc
      simp only [decide_eq_true_eq] at hc ⊢
      show (tile c).south = 1
      have : (tile' c).south = 1 := hc
      revert this
      show (if c.2 = y ∧ Y ≤ c.1 ∧ c.1 ≤ Y' then
        (if (c.1 - Y) % 2 = 0 then (⟨0, 1, 0, 0⟩ : WangTile) else ⟨0, 0, 0, 1⟩)
        else if c = (Y, y + 1) ∨ c = (Y', y + 1) then (⟨0, 0, 0, 1⟩ : WangTile)
        else tile c).south = 1 → _
      split
      · split <;> simp
      · split
        · simp
        · exact id
  have := hmin tile' ht'
  omega

end

end Tiling.Wang4
