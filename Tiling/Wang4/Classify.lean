module

public import Tiling.Wang4.ClassifyData
public import Tiling.Wang4.Small
import Lean.Elab.Tactic.Omega

/-!
# The classification of the binary palettes of four tiles

There are 1820 binary palettes of four tiles (`length_allPalettes`, `mem_allPalettes`). The
symmetries act on them through a group of order 32 (`length_tablesLit`, `nodup_tablesLit`), and
two palettes are equivalent if a group element maps one to the other (`PalEquiv`); this is an
equivalence relation on palettes (`PalEquiv.refl`, `PalEquiv.symm`, `PalEquiv.trans`).

* Every palette is equivalent to exactly one of 101 representatives
  (`exists_unique_classRep`), so that there are 101 classes.
* The existence of a separating corner and of a functional side are properties of the class
  (`hasSeparatingCorner_of_palEquiv`, `hasFunctionalSide_of_palEquiv`). In 42 classes some
  corner separates the tiles, in 32 further classes some side is functional, and 27 classes
  remain (`classRep_kind`).
* Consequently every palette has a separating corner, or a functional side, or is equivalent
  to exactly one of the 27 remaining palettes (`classification`).

Together with the lemmas on three tiles and on two colors this reduces every set of at most
four Wang tiles to the general criteria and to the 27 palettes
(`reduction_of_length_le_four`): a set `T` of at most four tiles has a separating corner, or a
functional side, or a symmetry with injective renamings of the colors maps `T` to one of the
27 palettes, and then the tiling problems correspond (`exists_wangTiling_iff_palette`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling

/-! ## Auxiliary facts on lists of codes -/

/-- The key determines a list of four codes. -/
theorem palKey_injective_of_length {P Q : List Nat} (hPl : P.length = 4)
    (hP16 : ∀ k ∈ P, k < 16) (hQl : Q.length = 4) (hQ16 : ∀ k ∈ Q, k < 16)
    (h : palKey P = palKey Q) : P = Q := by
  match P, Q, hPl, hQl with
  | [a, b, c, d], [a', b', c', d'], _, _ =>
    simp only [palKey, List.foldl] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hP16 hQ16
    have : a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by omega
    obtain ⟨rfl, rfl, rfl, rfl⟩ := this
    rfl

theorem length_imgPal (τ P : List Nat) : (imgPal τ P).length = P.length := by
  unfold imgPal; rw [length_isort, List.length_map]

/-- A sorted list of numbers without repetitions is strictly increasing. -/
theorem pairwise_lt_of_le_of_nodup {l : List Nat} (h : l.Pairwise (· ≤ ·)) (hn : l.Nodup) :
    l.Pairwise (· < ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [List.pairwise_cons] at h ⊢
    rw [List.nodup_cons] at hn
    refine ⟨fun b hb => ?_, ih h.2 hn.2⟩
    have := h.1 b hb
    have hne : a ≠ b := fun e => hn.1 (e ▸ hb)
    omega

theorem mem_tablesLit {τ : List Nat} (h : τ ∈ tablesLit) : ∃ e ∈ groupElems, tableOf e = τ := by
  rw [← tables_eq] at h
  exact List.mem_map.mp h

theorem tableOf_mem_tablesLit {e : Sym8 × Bool × Bool} (h : e ∈ groupElems) :
    tableOf e ∈ tablesLit := by
  rw [← tables_eq]
  exact List.mem_map_of_mem h

/-- The group has 32 elements. -/
theorem length_groupElems : groupElems.length = 32 := by decide

/-! ## Equivalence of palettes -/

theorem palEquiv_iff {P Q : List Nat} : PalEquiv P Q ↔ ∃ τ ∈ tablesLit, imgPal τ P = Q := by
  unfold PalEquiv
  constructor
  · rintro ⟨e, he, h⟩; exact ⟨tableOf e, tableOf_mem_tablesLit he, h⟩
  · rintro ⟨τ, hτ, h⟩
    obtain ⟨e, he, rfl⟩ := mem_tablesLit hτ
    exact ⟨e, he, h⟩

/-- Every palette is equivalent to itself. -/
theorem PalEquiv.refl {P : List Nat} (hP : IsPalette P) : PalEquiv P P :=
  palEquiv_iff.mpr ⟨idTable, idTable_mem_tablesLit, imgPal_idTable hP⟩

/-- Equivalence of palettes is symmetric. -/
theorem PalEquiv.symm {P Q : List Nat} (hP : IsPalette P) (h : PalEquiv P Q) : PalEquiv Q P := by
  obtain ⟨τ, hτ, rfl⟩ := palEquiv_iff.mp h
  obtain ⟨σ, hσ, hinv⟩ := tablesLit_inv τ hτ
  refine palEquiv_iff.mpr ⟨σ, hσ, ?_⟩
  rw [imgPal_imgPal σ τ hP.2.2, hinv, imgPal_idTable hP]

/-- Equivalence of palettes is transitive. -/
theorem PalEquiv.trans {P Q R : List Nat} (hP : ∀ k ∈ P, k < 16) (h₁ : PalEquiv P Q)
    (h₂ : PalEquiv Q R) : PalEquiv P R := by
  obtain ⟨τ, hτ, rfl⟩ := palEquiv_iff.mp h₁
  obtain ⟨σ, hσ, rfl⟩ := palEquiv_iff.mp h₂
  exact palEquiv_iff.mpr ⟨compTable σ τ, tablesLit_closed σ hσ τ hτ, (imgPal_imgPal σ τ hP).symm⟩

/-- A table of the group is injective on the codes below `16`. -/
theorem table_injective {τ : List Nat} (hτ : τ ∈ tablesLit) {k l : Nat} (hk : k < 16)
    (hl : l < 16) (h : τ.getD k 0 = τ.getD l 0) : k = l := by
  obtain ⟨σ, -, hinv⟩ := tablesLit_inv τ hτ
  have e1 := getD_compTable σ τ hk
  have e2 := getD_compTable σ τ hl
  rw [hinv, getD_idTable hk] at e1
  rw [hinv, getD_idTable hl] at e2
  rw [e1, e2, h]

/-- The image of a palette under a table of the group is a palette. -/
theorem isPalette_imgPal {τ P : List Nat} (hτ : τ ∈ tablesLit) (hP : IsPalette P) :
    IsPalette (imgPal τ P) := by
  obtain ⟨e, -, rfl⟩ := mem_tablesLit hτ
  refine ⟨by rw [length_imgPal]; exact hP.1, ?_, imgPal_lt⟩
  unfold imgPal
  refine pairwise_lt_of_le_of_nodup (sorted_isort _) ((perm_isort _).nodup_iff.mpr ?_)
  refine List.pairwise_map.mpr (hP.2.1.imp_of_mem ?_)
  intro k l hk hl hlt h
  have := table_injective hτ (hP.2.2 k hk) (hP.2.2 l hl) h
  omega

/-- A palette that is equivalent to a palette is a palette. -/
theorem PalEquiv.isPalette {P Q : List Nat} (hP : IsPalette P) (h : PalEquiv P Q) :
    IsPalette Q := by
  obtain ⟨τ, hτ, rfl⟩ := palEquiv_iff.mp h
  exact isPalette_imgPal hτ hP

/-- Equivalent palettes agree on the existence of a separating corner. -/
theorem hasSeparatingCorner_of_palEquiv {P Q : List Nat} (hP : ∀ k ∈ P, k < 16)
    (h : PalEquiv P Q) :
    HasSeparatingCorner (paletteTiles Q) ↔ HasSeparatingCorner (paletteTiles P) := by
  obtain ⟨e, -, rfl⟩ := h
  exact hasSeparatingCorner_imgPal_iff e hP

/-- Equivalent palettes agree on the existence of a functional side. -/
theorem hasFunctionalSide_of_palEquiv {P Q : List Nat} (hP : ∀ k ∈ P, k < 16)
    (h : PalEquiv P Q) :
    HasFunctionalSide (paletteTiles Q) ↔ HasFunctionalSide (paletteTiles P) := by
  obtain ⟨e, -, rfl⟩ := h
  exact hasFunctionalSide_imgPal_iff e hP

/-! ## The 101 classes -/

theorem isPalette_of_mem_classReps {R : List Nat} (hR : R ∈ classReps) : IsPalette R :=
  (classReps_least R hR).1

/-- Every palette is equivalent to one of the representatives. -/
theorem exists_classRep {P : List Nat} (hP : IsPalette P) : ∃ R ∈ classReps, PalEquiv P R := by
  have hbit := List.all_eq_true.mp cover_check P (mem_allPalettes.mpr hP)
  rw [testBit_bitSet] at hbit
  unfold orbitKeys at hbit
  obtain ⟨R, hR, hmem⟩ := List.mem_flatMap.mp hbit
  obtain ⟨τ, hτ, hkey⟩ := List.mem_map.mp hmem
  have hRP := isPalette_of_mem_classReps hR
  have himg := isPalette_imgPal hτ hRP
  have heq : imgPal τ R = P :=
    palKey_injective_of_length himg.1 himg.2.2 hP.1 hP.2.2 hkey
  exact ⟨R, hR, PalEquiv.symm hRP (palEquiv_iff.mpr ⟨τ, hτ, heq⟩)⟩

/-- Two equivalent representatives are equal: each of them is the least palette of its
class. -/
theorem classRep_unique {R R' : List Nat} (hR : R ∈ classReps) (hR' : R' ∈ classReps)
    (h : PalEquiv R R') : R = R' := by
  have hRP := isPalette_of_mem_classReps hR
  have hRP' := isPalette_of_mem_classReps hR'
  obtain ⟨τ, hτ, e1⟩ := palEquiv_iff.mp h
  obtain ⟨σ, hσ, e2⟩ := palEquiv_iff.mp (PalEquiv.symm hRP h)
  have h1 := (classReps_least R hR).2 τ hτ
  have h2 := (classReps_least R' hR').2 σ hσ
  rw [e1] at h1
  rw [e2] at h2
  exact palKey_injective hRP hRP' (Nat.le_antisymm h1 h2)

/-- **There are 101 classes of palettes**: every palette is equivalent to exactly one of the
101 representatives. -/
theorem exists_unique_classRep {P : List Nat} (hP : IsPalette P) :
    ∃ R ∈ classReps, PalEquiv P R ∧ ∀ R' ∈ classReps, PalEquiv P R' → R' = R := by
  obtain ⟨R, hR, hPR⟩ := exists_classRep hP
  refine ⟨R, hR, hPR, fun R' hR' hPR' => ?_⟩
  have hRP := isPalette_of_mem_classReps hR
  exact (classRep_unique hR hR' (PalEquiv.trans hRP.2.2 (PalEquiv.symm hP hPR) hPR')).symm

theorem mem_classReps {R : List Nat} :
    R ∈ classReps ↔ R ∈ cornerReps ∨ R ∈ functionalReps ∨ R ∈ remainingPalettes := by
  unfold classReps
  rw [List.mem_append, List.mem_append, or_assoc]

/-- **The three kinds of classes.** The representative of the class of a palette `P` is one of
the 42 first representatives exactly if some corner separates the tiles of `P`, one of the 32
next representatives exactly if no corner separates them and some side is functional, and one
of the 27 remaining palettes exactly if neither holds. -/
theorem classRep_kind {P R : List Nat} (hP : IsPalette P) (hR : R ∈ classReps)
    (h : PalEquiv P R) :
    (R ∈ cornerReps ↔ HasSeparatingCorner (paletteTiles P)) ∧
    (R ∈ functionalReps ↔
      ¬ HasSeparatingCorner (paletteTiles P) ∧ HasFunctionalSide (paletteTiles P)) ∧
    (R ∈ remainingPalettes ↔
      ¬ HasSeparatingCorner (paletteTiles P) ∧ ¬ HasFunctionalSide (paletteTiles P)) := by
  have hs := hasSeparatingCorner_of_palEquiv hP.2.2 h
  have hf := hasFunctionalSide_of_palEquiv hP.2.2 h
  rw [← hs, ← hf]
  rcases mem_classReps.mp hR with hc | hc | hc
  · have h1 := cornerReps_spec R hc
    refine ⟨⟨fun _ => h1, fun _ => hc⟩, ⟨fun h2 => ?_, fun h2 => absurd h1 h2.1⟩,
      ⟨fun h2 => ?_, fun h2 => absurd h1 h2.1⟩⟩
    · exact absurd h1 (functionalReps_spec R h2).1
    · exact absurd h1 (remainingPalettes_spec R h2).1
  · have h1 := functionalReps_spec R hc
    refine ⟨⟨fun h2 => cornerReps_spec R h2, fun h2 => absurd h2 h1.1⟩, ⟨fun _ => h1, fun _ => hc⟩,
      ⟨fun h2 => ?_, fun h2 => absurd h1.2 h2.2⟩⟩
    exact absurd h1.2 (remainingPalettes_spec R h2).2
  · have h1 := remainingPalettes_spec R hc
    refine ⟨⟨fun h2 => cornerReps_spec R h2, fun h2 => absurd h2 h1.1⟩,
      ⟨fun h2 => functionalReps_spec R h2, fun h2 => absurd h2.2 h1.2⟩, ⟨fun _ => h1, fun _ => hc⟩⟩

/-- **The classification of the binary palettes of four tiles.** In every palette some corner
separates the tiles, or some side is functional, or the palette is equivalent to exactly one
of the 27 remaining palettes. -/
theorem classification {P : List Nat} (hP : IsPalette P) :
    HasSeparatingCorner (paletteTiles P) ∨ HasFunctionalSide (paletteTiles P) ∨
      ∃ Q ∈ remainingPalettes, PalEquiv P Q ∧
        ∀ Q' ∈ remainingPalettes, PalEquiv P Q' → Q' = Q := by
  obtain ⟨R, hR, hPR, huniq⟩ := exists_unique_classRep hP
  obtain ⟨h1, h2, h3⟩ := classRep_kind hP hR hPR
  rcases mem_classReps.mp hR with hc | hc | hc
  · exact Or.inl (h1.mp hc)
  · exact Or.inr (Or.inl (h2.mp hc).2)
  · exact Or.inr (Or.inr ⟨R, hc, hPR, fun Q' hQ' hPQ' =>
      huniq Q' (mem_classReps.mpr (Or.inr (Or.inr hQ'))) hPQ'⟩)

/-! ## The palette of a set of binary tiles -/

/-- The sorted list of the codes of a list of tiles, without repetitions. -/
def codesOf (T : List WangTile) : List Nat := isort (dedupList (T.map code))

theorem mem_codesOf {T : List WangTile} {k : Nat} : k ∈ codesOf T ↔ ∃ t ∈ T, code t = k := by
  unfold codesOf
  rw [mem_isort, mem_dedupList, List.mem_map]

theorem sameTiles_codesOf {T : List WangTile} (hbin : ∀ t ∈ T, IsBinary t) :
    SameTiles (paletteTiles (codesOf T)) T := by
  intro t
  unfold paletteTiles
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨u, hu, rfl⟩ := mem_codesOf.mp hk
    rw [binTile_code (hbin u hu)]; exact hu
  · intro ht
    exact ⟨code t, mem_codesOf.mpr ⟨t, ht, rfl⟩, binTile_code (hbin t ht)⟩

theorem codesOf_lt {T : List WangTile} (hbin : ∀ t ∈ T, IsBinary t) :
    ∀ k ∈ codesOf T, k < 16 := by
  intro k hk
  obtain ⟨t, ht, rfl⟩ := mem_codesOf.mp hk
  exact code_lt (hbin t ht)

theorem pairwise_codesOf (T : List WangTile) : (codesOf T).Pairwise (· < ·) :=
  pairwise_lt_of_le_of_nodup (sorted_isort _)
    ((perm_isort _).nodup_iff.mpr (nodup_dedupList _))

theorem length_codesOf_le (T : List WangTile) : (codesOf T).length ≤ T.length := by
  unfold codesOf
  rw [length_isort]
  have := length_dedupList_le (T.map code)
  rw [List.length_map] at this
  exact this

theorem SameTiles.trans {T T' T'' : List WangTile} (h : SameTiles T T') (h' : SameTiles T' T'') :
    SameTiles T T'' :=
  fun t => (h t).trans (h' t)

theorem sameTiles_tilesImg (σ : GridMap) (κ : ColorMap) {T T' : List WangTile}
    (h : SameTiles T T') : SameTiles (tilesImg σ κ T) (tilesImg σ κ T') := by
  intro t
  unfold tilesImg
  simp only [List.mem_map]
  exact ⟨fun ⟨u, hu, e⟩ => ⟨u, (h u).mp hu, e⟩, fun ⟨u, hu, e⟩ => ⟨u, (h u).mpr hu, e⟩⟩

/-! ## Composition of a renaming with a symmetry -/

/-- The renaming of colors that results from first renaming by `κ` and then applying a
symmetry of the square followed by the renaming `κ'`. If the symmetry exchanges the two axes
(`swap`), the vertical colors of the result come from the horizontal colors, and conversely. -/
def ColorMap.comp (κ' κ : ColorMap) (swap : Bool) : ColorMap :=
  if swap then ⟨fun k => κ'.vert (κ.horiz k), fun k => κ'.horiz (κ.vert k)⟩
  else ⟨fun k => κ'.vert (κ.vert k), fun k => κ'.horiz (κ.horiz k)⟩

theorem ColorMap.comp_injective {κ' κ : ColorMap} (h' : κ'.Injective) (h : κ.Injective)
    (swap : Bool) : (κ'.comp κ swap).Injective := by
  cases swap
  · exact ⟨fun a b e => h.1 a b (h'.1 _ _ e), fun a b e => h.2 a b (h'.2 _ _ e)⟩
  · exact ⟨fun a b e => h.2 a b (h'.1 _ _ e), fun a b e => h.1 a b (h'.2 _ _ e)⟩

theorem tileImg_comp (g : Sym8) (κ' κ : ColorMap) (t : WangTile) :
    tileImg g.inv.side κ' (tileImg (fun d => d) κ t) =
      tileImg g.inv.side (κ'.comp κ g.swap) t := by
  rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> rfl

/-- Renaming the colors and then applying a symmetry of the square with a renaming is one
symmetry with the composed renaming. -/
theorem tilesImg_comp (g : Sym8) (o : Int) (κ' κ : ColorMap) (T : List WangTile) :
    tilesImg (g.toGridMap o) κ' (tilesImg GridMap.id κ T) =
      tilesImg (g.toGridMap o) (κ'.comp κ g.swap) T := by
  unfold tilesImg
  rw [List.map_map]
  apply List.map_congr_left
  intro t _
  exact tileImg_comp g κ' κ t

/-! ## At most four tiles -/

/-- **Reduction of the sets of at most four tiles.** For a set `T` of at most four Wang tiles,
some corner separates the tiles, or some side is functional, or a symmetry of the square
together with an injective renaming of the vertical and of the horizontal colors maps `T` to
one of the 27 remaining palettes. -/
theorem reduction_of_length_le_four {T : List WangTile} (hT : T.length ≤ 4) :
    HasSeparatingCorner T ∨ HasFunctionalSide T ∨
      ∃ (g : Sym8) (κ : ColorMap), κ.Injective ∧ ∃ Q ∈ remainingPalettes,
        SameTiles (tilesImg (g.toGridMap 0) κ T) (paletteTiles Q) := by
  by_cases hsep : HasSeparatingCorner T
  · exact Or.inl hsep
  by_cases hfun : HasFunctionalSide T
  · exact Or.inr (Or.inl hfun)
  refine Or.inr (Or.inr ?_)
  obtain ⟨κ, hκ, hbin⟩ := binary_of_no_criteria hT hsep hfun
  have hsame := sameTiles_codesOf hbin
  have hsepP : ¬ HasSeparatingCorner (paletteTiles (codesOf (tilesImg GridMap.id κ T))) :=
    fun h => hsep ((hasSeparatingCorner_img_iff GridMap.id hκ T).mp
      ((hasSeparatingCorner_congr hsame).mp h))
  have hfunP : ¬ HasFunctionalSide (paletteTiles (codesOf (tilesImg GridMap.id κ T))) :=
    fun h => hfun ((hasFunctionalSide_img_iff GridMap.id hκ T).mp
      ((hasFunctionalSide_congr hsame).mp h))
  have hlen : (codesOf (tilesImg GridMap.id κ T)).length = 4 := by
    have hle : (codesOf (tilesImg GridMap.id κ T)).length ≤ 4 := by
      refine Nat.le_trans (length_codesOf_le _) ?_
      unfold tilesImg
      rw [List.length_map]
      exact hT
    refine Classical.byContradiction fun hne => ?_
    have h3 : (paletteTiles (codesOf (tilesImg GridMap.id κ T))).length ≤ 3 := by
      unfold paletteTiles
      rw [List.length_map]
      omega
    rcases criteria_of_length_le_three h3 with h | h
    · exact hsepP h
    · exact hfunP h
  have hP : IsPalette (codesOf (tilesImg GridMap.id κ T)) :=
    ⟨hlen, pairwise_codesOf _, codesOf_lt hbin⟩
  rcases classification hP with h | h | ⟨Q, hQ, hPQ, -⟩
  · exact absurd h hsepP
  · exact absurd h hfunP
  · obtain ⟨e, -, hs⟩ := hPQ.sameTiles hP.2.2
    refine ⟨e.1, (elemColorMap e).comp κ e.1.swap,
      ColorMap.comp_injective (elemColorMap_injective e) hκ _, Q, hQ, ?_⟩
    rw [← tilesImg_comp]
    exact (hs.trans (sameTiles_tilesImg _ _ hsame)).symm

/-- If a symmetry of the square with an injective renaming of the colors maps `T` to the
tiles of a palette `Q`, a framed set has a tiling by `T` exactly if its image has a tiling by
the tiles of `Q`. The reflections may be taken with any offset `o`. -/
theorem exists_wangTiling_iff_palette {T : List WangTile} {g : Sym8} {κ : ColorMap}
    (hκ : κ.Injective) {Q : List Nat}
    (h : SameTiles (tilesImg (g.toGridMap 0) κ T) (paletteTiles Q)) (o : Int)
    (S : Cell → Prop) (frame : Cell → Side → Nat) :
    (∃ tile, IsWangTiling T S frame tile) ↔
      ∃ tile, IsWangTiling (paletteTiles Q) (setImg (g.toGridMap o) S)
        (frameImg (g.toGridMap o) κ frame) tile := by
  rw [exists_wangTiling_iff_img (g.toGridMap o) hκ T S frame]
  have h' : SameTiles (tilesImg (g.toGridMap o) κ T) (paletteTiles Q) := h
  constructor
  · rintro ⟨tile, ht⟩; exact ⟨tile, (isWangTiling_congr h' _ _ _).mp ht⟩
  · rintro ⟨tile, ht⟩; exact ⟨tile, (isWangTiling_congr h' _ _ _).mpr ht⟩

end Tiling.Wang4
