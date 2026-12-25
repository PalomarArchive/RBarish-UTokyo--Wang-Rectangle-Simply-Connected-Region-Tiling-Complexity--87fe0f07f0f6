module

public import Tiling.Wang4.Translate
import Lean.Elab.Tactic.Omega

/-!
# At most four Wang tiles

* **Translation of instances** (`wangTiling_translate`). If a symmetry of the square with the
  renamings `toBinary` maps `T` to the tiles of a palette `Q`, a word is a yes-instance for `T`
  exactly if its translated word is a yes-instance for `Q`: the set of cells is mapped to its
  image (a region exactly if the set is), the frame is well formed exactly if the frame of the
  translated word is, and the frames correspond under the renamings.
* **The reduction** (`reduction_toBinary`). A set of at most four tiles has a separating corner,
  or a functional side, or is mapped to one of the 27 remaining palettes.
* **At most three tiles** (`wangTiling_inP_of_length_le_three`): the tiling problem is in P.
* **At most four tiles** (`wangTiling_inP_of_length_le_four_of_palettes`): the tiling problem
  is in P for every set of at most four tiles if it is in P for the 27 remaining
  palettes.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Correctness of the translation -/

section Translate

variable {g : Sym8} {av bv ah bh : Nat} {u : Word}

/-- A cell of the image set is the image of a cell of `u` with coordinates that are natural
numbers. -/
theorem exists_preimage {c' : Cell}
    (h : wordCells (translate g av bv ah bh u) c') :
    ∃ x y : Nat, wordCells u ((x : Int), (y : Int)) ∧
      c' = (transMap g u).cell ((x : Int), (y : Int)) := by
  rw [wordCells_translate] at h
  unfold setImg at h
  obtain ⟨x, y, hxy, -⟩ := exists_natCell h
  refine ⟨x, y, hxy ▸ h, ?_⟩
  rw [← hxy, GridMap.cell_cellInv]

theorem wordCells_translate_cell {x y : Nat} :
    wordCells (translate g av bv ah bh u) ((transMap g u).cell ((x : Int), (y : Int))) ↔
      wordCells u ((x : Int), (y : Int)) := by
  rw [wordCells_translate]
  unfold setImg
  rw [GridMap.cellInv_cell]

theorem transMap_side (g : Sym8) (u : Word) : (transMap g u).side = g.side := rfl

theorem transMap_sideInv (g : Sym8) (u : Word) : (transMap g u).sideInv = g.inv.side := rfl

theorem wordCells_translate_neighbor {x y : Nat} (d : Side) :
    wordCells (translate g av bv ah bh u)
        (neighbor ((transMap g u).cell ((x : Int), (y : Int))) (g.side d)) ↔
      wordCells u (neighbor ((x : Int), (y : Int)) d) := by
  have e := (transMap g u).cell_neighbor ((x : Int), (y : Int)) d
  rw [transMap_side] at e
  rw [← e, wordCells_translate]
  unfold setImg
  rw [GridMap.cellInv_cell]

/-- **The frame of the translated word is well formed exactly if the frame of the word is.** -/
theorem frameOK_translate :
    FrameOK (translate g av bv ah bh u) ↔ FrameOK u := by
  have hinj := binMap_injective av bv ah bh
  constructor
  · intro hF c d hc hn
    obtain ⟨x, y, rfl, -⟩ := exists_natCell hc
    have hc' := (wordCells_translate_cell (g := g) (av := av) (bv := bv) (ah := ah) (bh := bh)).mpr hc
    have hn' := fun h => hn ((wordCells_translate_neighbor (g := g) (av := av) (bv := bv)
      (ah := ah) (bh := bh) d).mp h)
    obtain ⟨⟨k', hk'⟩, huniq⟩ := hF _ (g.side d) hc' hn'
    obtain ⟨k, hk, -⟩ := (wordMarks_translate g av bv ah bh u hc d k').mp hk'
    refine ⟨⟨k, hk⟩, fun k₁ k₂ h₁ h₂ => ?_⟩
    have m₁ := (wordMarks_translate g av bv ah bh u hc d _).mpr ⟨k₁, h₁, rfl⟩
    have m₂ := (wordMarks_translate g av bv ah bh u hc d _).mpr ⟨k₂, h₂, rfl⟩
    exact ColorMap.on_injective hinj _ (huniq _ _ m₁ m₂)
  · intro hF c' d' hc' hn'
    obtain ⟨x, y, hc, rfl⟩ := exists_preimage hc'
    have hd : d' = g.side (g.inv.side d') := (Sym8.side_inv_side g d').symm
    rw [hd] at hn' ⊢
    have hn := fun h => hn' ((wordCells_translate_neighbor (g := g) (av := av) (bv := bv)
      (ah := ah) (bh := bh) (g.inv.side d')).mpr h)
    obtain ⟨⟨k, hk⟩, huniq⟩ := hF _ _ hc hn
    refine ⟨⟨_, (wordMarks_translate g av bv ah bh u hc _ _).mpr ⟨k, hk, rfl⟩⟩,
      fun k₁ k₂ h₁ h₂ => ?_⟩
    obtain ⟨l₁, hl₁, rfl⟩ := (wordMarks_translate g av bv ah bh u hc _ _).mp h₁
    obtain ⟨l₂, hl₂, rfl⟩ := (wordMarks_translate g av bv ah bh u hc _ _).mp h₂
    rw [huniq _ _ hl₁ hl₂]

/-- On the boundary edges of the image set, the frame of the translated word is the image of
the frame of the word. -/
theorem frameOfWord_translate (hF : FrameOK u) {c' : Cell} {d' : Side}
    (hc' : wordCells (translate g av bv ah bh u) c')
    (hn' : ¬ wordCells (translate g av bv ah bh u) (neighbor c' d')) :
    frameOfWord (translate g av bv ah bh u) c' d' =
      frameImg (transMap g u) (binMap av bv ah bh) (frameOfWord u) c' d' := by
  have hF' := (frameOK_translate (g := g) (av := av) (bv := bv) (ah := ah) (bh := bh)).mpr hF
  obtain ⟨x, y, hc, rfl⟩ := exists_preimage hc'
  have hd : d' = g.side (g.inv.side d') := (Sym8.side_inv_side g d').symm
  rw [hd] at hn' ⊢
  have hn := fun h => hn' ((wordCells_translate_neighbor (g := g) (av := av) (bv := bv)
    (ah := ah) (bh := bh) (g.inv.side d')).mpr h)
  have hm := wordMarks_frameOfWord (hF _ _ hc hn).1
  have hm' := (wordMarks_translate g av bv ah bh u hc _ _).mpr ⟨_, hm, rfl⟩
  rw [wordMarks_iff_frameOfWord hF' hc' hn'] at hm'
  rw [← hm']
  unfold frameImg
  rw [GridMap.cellInv_cell, transMap_sideInv, Sym8.inv_side_side]

/-- **The translation is a reduction**: if the symmetry `g` with the renamings `toBinary av bv`
and `toBinary ah bh` maps `T` to the tiles of the palette `Q`, a word is a yes-instance for `T`
exactly if its translated word is a yes-instance for `Q`. -/
theorem wangTiling_translate {T : List WangTile} {Q : List Nat}
    (h : SameTiles (tilesImg (g.toGridMap 0) (binMap av bv ah bh) T) (paletteTiles Q))
    (u : Word) :
    WangTiling T u ↔ WangTiling (paletteTiles Q) (translate g av bv ah bh u) := by
  rw [wangTiling_iff, wangTiling_iff]
  have hcells : wordCells (translate g av bv ah bh u) = setImg (transMap g u) (wordCells u) :=
    funext fun c => propext (wordCells_translate g av bv ah bh u c)
  have hpal : (∃ tile, IsWangTiling T (wordCells u) (frameOfWord u) tile) ↔
      ∃ tile, IsWangTiling (paletteTiles Q) (setImg (transMap g u) (wordCells u))
        (frameImg (transMap g u) (binMap av bv ah bh) (frameOfWord u)) tile :=
    exists_wangTiling_iff_palette (binMap_injective av bv ah bh) h _ _ _
  constructor
  · rintro ⟨hR, hF, ht⟩
    refine ⟨by rw [hcells]; exact (isRegion_img_iff _ _).mpr hR,
      (frameOK_translate (g := g) (av := av) (bv := bv) (ah := ah) (bh := bh)).mpr hF, ?_⟩
    obtain ⟨tile, htile⟩ := hpal.mp ht
    refine ⟨tile, ?_⟩
    have h2 : IsWangTiling (paletteTiles Q) (wordCells (translate g av bv ah bh u))
        (frameImg (transMap g u) (binMap av bv ah bh) (frameOfWord u)) tile := by
      rw [hcells]
      exact htile
    exact isWangTiling_congr_frame (fun c' d' hc' hn' => (frameOfWord_translate hF hc' hn').symm) h2
  · rintro ⟨hR, hF', tile, htile⟩
    have hF := (frameOK_translate (g := g) (av := av) (bv := bv) (ah := ah) (bh := bh)).mp hF'
    refine ⟨by rw [hcells] at hR; exact (isRegion_img_iff _ _).mp hR, hF, ?_⟩
    have h2 : IsWangTiling (paletteTiles Q) (wordCells (translate g av bv ah bh u))
        (frameImg (transMap g u) (binMap av bv ah bh) (frameOfWord u)) tile :=
      isWangTiling_congr_frame (fun c' d' hc' hn' => frameOfWord_translate hF hc' hn') htile
    rw [hcells] at h2
    exact hpal.mpr ⟨tile, h2⟩

end Translate

/-! ## The reduction of the sets of at most four tiles -/

theorem tilesImg_congr_colorMap (σ : GridMap) {κ₁ κ₂ : ColorMap}
    (hv : ∀ k, κ₁.vert k = κ₂.vert k) (hh : ∀ k, κ₁.horiz k = κ₂.horiz k) (T : List WangTile) :
    tilesImg σ κ₁ T = tilesImg σ κ₂ T := by
  unfold tilesImg
  apply List.map_congr_left
  intro t _
  unfold tileImg
  rw [hv, hv, hh, hh]

theorem comp_vert (fv fh sw : Bool) {v₀ v₁ h₀ h₁ : Nat} (hv : v₀ ≠ v₁) (hh : h₀ ≠ h₁) :
    ∃ a b, ∀ k, ((ColorMap.flips fv fh).comp (binMap v₀ v₁ h₀ h₁) sw).vert k = toBinary a b k := by
  cases sw <;> cases fv
  · exact ⟨v₀, v₁, fun _ => rfl⟩
  · exact ⟨v₁, v₀, fun k => swap01_toBinary hv k⟩
  · exact ⟨h₀, h₁, fun _ => rfl⟩
  · exact ⟨h₁, h₀, fun k => swap01_toBinary hh k⟩

theorem comp_horiz (fv fh sw : Bool) {v₀ v₁ h₀ h₁ : Nat} (hv : v₀ ≠ v₁) (hh : h₀ ≠ h₁) :
    ∃ a b, ∀ k, ((ColorMap.flips fv fh).comp (binMap v₀ v₁ h₀ h₁) sw).horiz k = toBinary a b k := by
  cases sw <;> cases fh
  · exact ⟨h₀, h₁, fun _ => rfl⟩
  · exact ⟨h₁, h₀, fun k => swap01_toBinary hh k⟩
  · exact ⟨v₀, v₁, fun _ => rfl⟩
  · exact ⟨v₁, v₀, fun k => swap01_toBinary hv k⟩

/-- **The reduction with the renamings `toBinary`.** A set of at most four tiles has a
separating corner, or a functional side, or a symmetry of the square with renamings
`toBinary` of the vertical and of the horizontal colors maps it to one of the 27 remaining
palettes. -/
theorem reduction_toBinary {T : List WangTile} (hT : T.length ≤ 4) :
    HasSeparatingCorner T ∨ HasFunctionalSide T ∨
      ∃ (g : Sym8) (av bv ah bh : Nat) (Q : List Nat), Q ∈ remainingPalettes ∧
        SameTiles (tilesImg (g.toGridMap 0) (binMap av bv ah bh) T) (paletteTiles Q) := by
  by_cases hsep : HasSeparatingCorner T
  · exact Or.inl hsep
  by_cases hfun : HasFunctionalSide T
  · exact Or.inr (Or.inl hfun)
  refine Or.inr (Or.inr ?_)
  obtain ⟨v₀, v₁, hv, hvc, -⟩ := two_colors hT hsep hfun .north
  obtain ⟨h₀, h₁, hh, hhc, -⟩ := two_colors hT hsep hfun .east
  have hbin : ∀ t ∈ tilesImg GridMap.id (binMap v₀ v₁ h₀ h₁) T, IsBinary t := by
    intro t' ht'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
    obtain ⟨hn, hs⟩ := hvc t ht
    obtain ⟨he, hw⟩ := hhc t ht
    exact ⟨toBinary_le hn, toBinary_le he, toBinary_le hs, toBinary_le hw⟩
  have hκ := binMap_injective v₀ v₁ h₀ h₁
  have hsame := sameTiles_codesOf hbin
  have hsepP : ¬ HasSeparatingCorner
      (paletteTiles (codesOf (tilesImg GridMap.id (binMap v₀ v₁ h₀ h₁) T))) :=
    fun h => hsep ((hasSeparatingCorner_img_iff GridMap.id hκ T).mp
      ((hasSeparatingCorner_congr hsame).mp h))
  have hfunP : ¬ HasFunctionalSide
      (paletteTiles (codesOf (tilesImg GridMap.id (binMap v₀ v₁ h₀ h₁) T))) :=
    fun h => hfun ((hasFunctionalSide_img_iff GridMap.id hκ T).mp
      ((hasFunctionalSide_congr hsame).mp h))
  have hlen : (codesOf (tilesImg GridMap.id (binMap v₀ v₁ h₀ h₁) T)).length = 4 := by
    have hle : (codesOf (tilesImg GridMap.id (binMap v₀ v₁ h₀ h₁) T)).length ≤ 4 := by
      refine Nat.le_trans (length_codesOf_le _) ?_
      unfold tilesImg
      rw [List.length_map]
      exact hT
    refine Classical.byContradiction fun hne => ?_
    have h3 : (paletteTiles (codesOf (tilesImg GridMap.id (binMap v₀ v₁ h₀ h₁) T))).length ≤ 3 := by
      unfold paletteTiles
      rw [List.length_map]
      omega
    rcases criteria_of_length_le_three h3 with h | h
    · exact hsepP h
    · exact hfunP h
  have hP : IsPalette (codesOf (tilesImg GridMap.id (binMap v₀ v₁ h₀ h₁) T)) :=
    ⟨hlen, pairwise_codesOf _, codesOf_lt hbin⟩
  rcases classification hP with h | h | ⟨Q, hQ, hPQ, -⟩
  · exact absurd h hsepP
  · exact absurd h hfunP
  · obtain ⟨e, -, hs⟩ := hPQ.sameTiles hP.2.2
    obtain ⟨av, bv, hav⟩ := comp_vert e.2.1 e.2.2 e.1.swap hv hh
    obtain ⟨ah, bh, hah⟩ := comp_horiz e.2.1 e.2.2 e.1.swap hv hh
    refine ⟨e.1, av, bv, ah, bh, Q, hQ, ?_⟩
    have e1 := tilesImg_comp e.1 0 (elemColorMap e) (binMap v₀ v₁ h₀ h₁) T
    have e2 := tilesImg_congr_colorMap (e.1.toGridMap 0) (κ₁ := (elemColorMap e).comp
      (binMap v₀ v₁ h₀ h₁) e.1.swap) (κ₂ := binMap av bv ah bh) hav hah T
    rw [← e2, ← e1]
    exact (hs.trans (sameTiles_tilesImg _ _ hsame)).symm

/-! ## The tiling problem is in P -/

/-- **At most three tiles.** For every set of at most three Wang tiles, with any colors, the
tiling problem is in P. -/
theorem wangTiling_inP_of_length_le_three (T : List WangTile) (hT : T.length ≤ 3) :
    InP (WangTiling T) := by
  rcases criteria_of_length_le_three hT with h | h
  · exact wangTiling_inP_of_hasSeparatingCorner T h
  · exact wangTiling_inP_of_hasFunctionalSide T h

/-- **At most four tiles, given the 27 remaining palettes.** If the tiling problem of each of
the 27 remaining palettes is in P, the tiling problem of every set of at most four Wang tiles,
with any colors, is in P. -/
theorem wangTiling_inP_of_length_le_four_of_palettes
    (hpal : ∀ Q ∈ remainingPalettes, InP (WangTiling (paletteTiles Q)))
    (T : List WangTile) (hT : T.length ≤ 4) : InP (WangTiling T) := by
  rcases reduction_toBinary hT with h | h | ⟨g, av, bv, ah, bh, Q, hQ, hs⟩
  · exact wangTiling_inP_of_hasSeparatingCorner T h
  · exact wangTiling_inP_of_hasFunctionalSide T h
  · exact InP.of_polyRed (hpal Q hQ)
      ⟨translate g av bv ah bh, polyTime_translate g av bv ah bh,
        fun u => wangTiling_translate hs u⟩

end Tiling.Wang4
