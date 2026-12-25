module

public import Tiling.Wang4.MsgP
public import Tiling.Wang4.Four
import Lean.Elab.Tactic.Omega

/-!
# Ten palettes whose rows or columns show few words

For ten binary palettes of four tiles, the words that a row of tiles shows on its north sides,
or a column of tiles on its east sides, are special-column words, and the tiling problem is in
P by the algorithm of messages on the tree of rows (`wangTiling_inP_of_rowShape`).

* **Rows of special-column words from local conditions** (`rowShape_of_local`). If every tile
  with north color `1` has the east color `h`, and every tile with west color `h` has the north
  color `γ` and the east color `h`, then the rows of tiles show the words `gw γ k` on their north
  sides: before the first `1` the north colors are `0`, and after it the horizontal color stays
  `h`, which forces the color `γ`.
* **The four palettes of rows** `{0, 1, 7, 11}`, `{0, 3, 5, 9}`, `{0, 3, 5, 11}`,
  `{1, 2, 7, 11}` satisfy these conditions with `γ = h = 0`.
* **The six palettes of columns** are mapped by the symmetry that exchanges the coordinates and
  then reflects the second one (the image of a tile has on its north, east, south and west side
  the colors of the east, south, west and north side of the tile) to palettes that satisfy the
  conditions: `{0, 1, 6, 10}`, `{0, 3, 6, 11}` and `{1, 2, 6, 11}` to `{0, 2, 5, 12}`,
  `{0, 6, 7, 12}` and `{2, 4, 7, 12}` with `γ = 0`, `h = 1`; and `{0, 3, 6, 15}`,
  `{0, 3, 7, 14}` and `{1, 2, 7, 14}` to `{0, 6, 12, 15}`, `{0, 6, 13, 14}` and `{2, 4, 13, 14}`
  with `γ = h = 1`. The tiling problems are equivalent under the translation of instances
  (`wangTiling_translate`).

The result is `wangTiling_inP_of_mem_wordPalettes`.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Poly Complexity

/-- **Rows of special-column words from local conditions on the tiles.** -/
theorem rowShape_of_local {T : List WangTile} (γ h : Nat) (hn : ∀ t ∈ T, t.north ≤ 1)
    (hA : ∀ t ∈ T, t.north = 1 → t.east = h)
    (hB : ∀ t ∈ T, t.west = h → t.north = γ ∧ t.east = h) : RowShape T γ := by
  intro ρ s e hse hT hm
  have key : ∀ m : Nat, s + m ≤ e → ∃ k, s ≤ k ∧ k ≤ s + m + 1 ∧
      (∀ x, s ≤ x → x ≤ s + m → (ρ x).north = gw γ k x) ∧ (k ≤ s + m → (ρ (s + m)).east = h) := by
    intro m
    induction m with
    | zero =>
      intro hm0
      have e0 : s + ((0 : Nat) : Int) = s := by omega
      rw [e0]
      have hs := hT s (Int.le_refl _) hse
      by_cases h1 : (ρ s).north = 1
      · refine ⟨s, Int.le_refl _, by omega, fun x a b => ?_, fun _ => hA _ hs h1⟩
        have hx : x = s := by omega
        rw [hx, gw_self]
        exact h1
      · have h0 : (ρ s).north = 0 := by have := hn _ hs; omega
        refine ⟨s + 1, by omega, Int.le_refl _, fun x a b => ?_, fun hh => by omega⟩
        have hx : x = s := by omega
        rw [hx, gw_lt (by omega)]
        exact h0
    | succ m ih =>
      intro hm1
      obtain ⟨k, hk1, hk2, hk, hke⟩ := ih (by omega)
      have e1 : s + ((m + 1 : Nat) : Int) = s + m + 1 := by omega
      rw [e1]
      have hx' := hT (s + m + 1) (by omega) (by omega)
      have hmatch := hm (s + m) (by omega) (by omega)
      rcases Int.lt_or_eq_of_le hk2 with hlt | heq
      · have hw : (ρ (s + m + 1)).west = h := by
          rw [← hmatch]
          exact hke (by omega)
        obtain ⟨hnγ, heh⟩ := hB _ hx' hw
        refine ⟨k, hk1, by omega, fun x a b => ?_, fun _ => heh⟩
        rcases Int.lt_or_eq_of_le b with hb | hb
        · exact hk x a (by omega)
        · rw [hb, gw_gt (by omega)]
          exact hnγ
      · by_cases h1 : (ρ (s + m + 1)).north = 1
        · refine ⟨s + m + 1, by omega, by omega, fun x a b => ?_, fun _ => hA _ hx' h1⟩
          rcases Int.lt_or_eq_of_le b with hb | hb
          · rw [gw_lt hb, hk x a (by omega), gw_lt (by omega)]
          · rw [hb, gw_self]
            exact h1
        · have h0 : (ρ (s + m + 1)).north = 0 := by have := hn _ hx'; omega
          refine ⟨s + m + 2, by omega, by omega, fun x a b => ?_, fun hh => by omega⟩
          rw [gw_lt (by omega)]
          rcases Int.lt_or_eq_of_le b with hb | hb
          · rw [hk x a (by omega), gw_lt (by omega)]
          · rw [hb]
            exact h0
  obtain ⟨k, hk1, hk2, hk, -⟩ := key (e - s).toNat (by omega)
  have e2 : s + (((e - s).toNat : Nat) : Int) = e := by omega
  rw [e2] at hk2 hk
  exact ⟨k, hk1, hk2, hk⟩

/-- The tiling problem of a palette whose rows of tiles satisfy the local conditions of
special-column words is in P. -/
theorem wangTiling_inP_of_local {Q : List Nat} (γ h : Nat)
    (hA : ∀ t ∈ paletteTiles Q, t.north = 1 → t.east = h)
    (hB : ∀ t ∈ paletteTiles Q, t.west = h → t.north = γ ∧ t.east = h) :
    InP (WangTiling (paletteTiles Q)) :=
  wangTiling_inP_of_rowShape _ γ (fun _ ht => isBinary_of_mem_paletteTiles ht)
    (rowShape_of_local γ h (fun _ ht => (isBinary_of_mem_paletteTiles ht).1) hA hB)

theorem sameTiles_of_subsets {T T' : List WangTile} (h1 : ∀ t ∈ T, t ∈ T')
    (h2 : ∀ t ∈ T', t ∈ T) : SameTiles T T' :=
  fun t => ⟨h1 t, h2 t⟩

/-- **A palette and its image under a symmetry.** If the symmetry `g`, with the colors `0` and
`1` kept, maps the tiles of the palette `Q` to the tiles of the palette `Q'`, and the tiling
problem of `Q'` is in P, so is the tiling problem of `Q`. -/
theorem wangTiling_inP_of_image {Q Q' : List Nat} (g : Sym8)
    (h : SameTiles (tilesImg (g.toGridMap 0) (binMap 0 1 0 1) (paletteTiles Q)) (paletteTiles Q'))
    (hQ' : InP (WangTiling (paletteTiles Q'))) : InP (WangTiling (paletteTiles Q)) :=
  InP.of_polyRed hQ' ⟨translate g 0 1 0 1, polyTime_translate g 0 1 0 1,
    fun u => wangTiling_translate h u⟩

/-- The symmetry that maps columns to rows: the exchange of the coordinates followed by the
reflection of the second coordinate. The image of a tile has on its north, east, south and
west side the colors of the east, south, west and north side of the tile. -/
def colToRow : Sym8 := ⟨true, false, true⟩

/-! ## The four palettes of rows -/

theorem wangTiling_inP_palette_0_1_7_11 : InP (WangTiling (paletteTiles [0, 1, 7, 11])) :=
  wangTiling_inP_of_local 0 0 (by decide) (by decide)

theorem wangTiling_inP_palette_0_3_5_9 : InP (WangTiling (paletteTiles [0, 3, 5, 9])) :=
  wangTiling_inP_of_local 0 0 (by decide) (by decide)

theorem wangTiling_inP_palette_0_3_5_11 : InP (WangTiling (paletteTiles [0, 3, 5, 11])) :=
  wangTiling_inP_of_local 0 0 (by decide) (by decide)

theorem wangTiling_inP_palette_1_2_7_11 : InP (WangTiling (paletteTiles [1, 2, 7, 11])) :=
  wangTiling_inP_of_local 0 0 (by decide) (by decide)

/-! ## The six palettes of columns -/

theorem wangTiling_inP_palette_0_1_6_10 : InP (WangTiling (paletteTiles [0, 1, 6, 10])) :=
  wangTiling_inP_of_image (Q' := [0, 2, 5, 12]) colToRow
    (sameTiles_of_subsets (by decide) (by decide)) (wangTiling_inP_of_local 0 1 (by decide)
      (by decide))

theorem wangTiling_inP_palette_0_3_6_11 : InP (WangTiling (paletteTiles [0, 3, 6, 11])) :=
  wangTiling_inP_of_image (Q' := [0, 6, 7, 12]) colToRow
    (sameTiles_of_subsets (by decide) (by decide)) (wangTiling_inP_of_local 0 1 (by decide)
      (by decide))

theorem wangTiling_inP_palette_1_2_6_11 : InP (WangTiling (paletteTiles [1, 2, 6, 11])) :=
  wangTiling_inP_of_image (Q' := [2, 4, 7, 12]) colToRow
    (sameTiles_of_subsets (by decide) (by decide)) (wangTiling_inP_of_local 0 1 (by decide)
      (by decide))

theorem wangTiling_inP_palette_0_3_6_15 : InP (WangTiling (paletteTiles [0, 3, 6, 15])) :=
  wangTiling_inP_of_image (Q' := [0, 6, 12, 15]) colToRow
    (sameTiles_of_subsets (by decide) (by decide)) (wangTiling_inP_of_local 1 1 (by decide)
      (by decide))

theorem wangTiling_inP_palette_0_3_7_14 : InP (WangTiling (paletteTiles [0, 3, 7, 14])) :=
  wangTiling_inP_of_image (Q' := [0, 6, 13, 14]) colToRow
    (sameTiles_of_subsets (by decide) (by decide)) (wangTiling_inP_of_local 1 1 (by decide)
      (by decide))

theorem wangTiling_inP_palette_1_2_7_14 : InP (WangTiling (paletteTiles [1, 2, 7, 14])) :=
  wangTiling_inP_of_image (Q' := [2, 4, 13, 14]) colToRow
    (sameTiles_of_subsets (by decide) (by decide)) (wangTiling_inP_of_local 1 1 (by decide)
      (by decide))

/-- **The ten palettes with few words.** For the four palettes whose rows of tiles show at
most one `1` on their north sides, and the six palettes whose columns of tiles show at most
one `1`, or a word `0 … 0 1 … 1`, on their east sides, the tiling problem is in P. -/
theorem wangTiling_inP_of_mem_wordPalettes :
    ∀ Q ∈ rowWordPalettes ++ columnOnePalettes ++ columnStepPalettes,
      InP (WangTiling (paletteTiles Q)) := by
  intro Q hQ
  simp only [rowWordPalettes, columnOnePalettes, columnStepPalettes, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hQ
  rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wangTiling_inP_palette_0_1_7_11
  · exact wangTiling_inP_palette_0_3_5_9
  · exact wangTiling_inP_palette_0_3_5_11
  · exact wangTiling_inP_palette_1_2_7_11
  · exact wangTiling_inP_palette_0_1_6_10
  · exact wangTiling_inP_palette_0_3_6_11
  · exact wangTiling_inP_palette_1_2_6_11
  · exact wangTiling_inP_palette_0_3_6_15
  · exact wangTiling_inP_palette_0_3_7_14
  · exact wangTiling_inP_palette_1_2_7_14

end Tiling.Wang4
