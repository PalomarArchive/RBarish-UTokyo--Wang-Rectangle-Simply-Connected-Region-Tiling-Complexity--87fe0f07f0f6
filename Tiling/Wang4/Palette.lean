module

public import Tiling.Wang4.Criteria
import Lean.Elab.Tactic.Omega

/-!
# Binary palettes and the group of order 32

A *binary palette* is a set of four different binary tiles. It is given by the strictly
increasing list of the codes of its tiles (`IsPalette`, `paletteTiles`); for example
`[0, 1, 7, 13]` is the palette of the tiles `0000`, `0001`, `0111` and `1101`. The list
`allPalettes` enumerates all palettes (`mem_allPalettes`).

The symmetries act on binary tiles through a group of order 32: the eight symmetries of the
square, each followed by an optional exchange of the two colors on the vertical axis and an
optional exchange of the two colors on the horizontal axis (`groupElems`). Each element acts
on codes by a table of 16 entries (`tableOf`), and on palettes by mapping the codes and sorting
the result (`imgPal`). The image of a palette is the palette of the images of its tiles under
the corresponding symmetry of tiling problems (`sameTiles_imgPal`), so that the properties of
the general criteria carry over (`hasSeparatingCorner_imgPal_iff`,
`hasFunctionalSide_imgPal_iff`) and the tiling problems are equivalent.

Palettes are compared by their *keys*, the numbers with the base-16 digits of their codes
(`palKey`); for palettes this is the lexicographic order of the lists of codes.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling

/-! ## Sorting lists of numbers -/

/-- Insertion of a number into a sorted list. -/
def insertSorted (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: insertSorted a l

/-- Insertion sort of a list of numbers. -/
def isort : List Nat → List Nat
  | [] => []
  | a :: l => insertSorted a (isort l)

theorem perm_insertSorted (a : Nat) (l : List Nat) : (insertSorted a l).Perm (a :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons b l ih =>
    unfold insertSorted
    by_cases h : a ≤ b
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact (List.Perm.cons b ih).trans (List.Perm.swap a b l)

theorem perm_isort (l : List Nat) : (isort l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih =>
    unfold isort
    exact (perm_insertSorted a _).trans (List.Perm.cons a ih)

theorem mem_isort {x : Nat} {l : List Nat} : x ∈ isort l ↔ x ∈ l := (perm_isort l).mem_iff

theorem length_isort (l : List Nat) : (isort l).length = l.length := (perm_isort l).length_eq

theorem sorted_insertSorted (a : Nat) {l : List Nat} (h : l.Pairwise (· ≤ ·)) :
    (insertSorted a l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertSorted]
  | cons b l ih =>
    rw [List.pairwise_cons] at h
    unfold insertSorted
    by_cases hab : a ≤ b
    · rw [ite_eq_left hab, List.pairwise_cons]
      refine ⟨fun x hx => ?_, List.pairwise_cons.mpr h⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hab
      · exact Nat.le_trans hab (h.1 x hx)
    · rw [ite_eq_right hab, List.pairwise_cons]
      refine ⟨fun x hx => ?_, ih h.2⟩
      rcases List.mem_cons.mp ((perm_insertSorted a l).mem_iff.mp hx) with rfl | hx
      · omega
      · exact h.1 x hx

theorem sorted_isort (l : List Nat) : (isort l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [isort]
  | cons a l ih => exact sorted_insertSorted a ih

/-- Two sorted lists of numbers that are permutations of each other are equal. -/
theorem eq_of_perm_of_sorted {l₁ l₂ : List Nat} (hp : l₁.Perm l₂) (h₁ : l₁.Pairwise (· ≤ ·))
    (h₂ : l₂.Pairwise (· ≤ ·)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact (List.Perm.nil_eq hp)
  | cons a t ih =>
    match l₂, hp, h₂ with
    | [], hp, _ => exact absurd hp.length_eq (by simp)
    | b :: u, hp, h₂ =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        have ha : a ∈ b :: u := hp.mem_iff.mp (List.mem_cons_self ..)
        have hb : b ∈ a :: t := hp.mem_iff.mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha with e | ha
        · exact e
        · rcases List.mem_cons.mp hb with e | hb
          · exact e.symm
          · have := h₁.1 b hb; have := h₂.1 a ha; omega
      subst hab
      rw [ih (List.perm_cons a |>.mp hp) h₁.2 h₂.2]

theorem isort_eq_self {l : List Nat} (h : l.Pairwise (· ≤ ·)) : isort l = l :=
  eq_of_perm_of_sorted (perm_isort l) (sorted_isort l) h

theorem isort_eq_of_perm {l₁ l₂ : List Nat} (hp : l₁.Perm l₂) : isort l₁ = isort l₂ :=
  eq_of_perm_of_sorted ((perm_isort l₁).trans (hp.trans (perm_isort l₂).symm))
    (sorted_isort l₁) (sorted_isort l₂)

/-- The list of numbers is strictly increasing, tested on consecutive entries. -/
def increasing : List Nat → Bool
  | a :: b :: l => decide (a < b) && increasing (b :: l)
  | _ => true

theorem pairwise_of_increasing {l : List Nat} (h : increasing l = true) : l.Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    match l, h, ih with
    | [], _, _ => simp
    | b :: l, h, ih =>
      simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
      have hl := ih h.2
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hl⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact Nat.lt_trans h.1 (List.rel_of_pairwise_cons hl hx)

/-! ## Palettes -/

/-- A palette: a strictly increasing list of four codes of binary tiles. -/
def IsPalette (P : List Nat) : Prop := P.length = 4 ∧ P.Pairwise (· < ·) ∧ ∀ k ∈ P, k < 16

instance (P : List Nat) : Decidable (IsPalette P) := by
  unfold IsPalette; exact inferInstance

/-- The tiles of a palette. -/
def paletteTiles (P : List Nat) : List WangTile := P.map binTile

theorem isBinary_of_mem_paletteTiles {P : List Nat} {t : WangTile} (h : t ∈ paletteTiles P) :
    IsBinary t := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp h
  exact isBinary_binTile k

/-- The key of a list of codes: the number with these base-16 digits. For palettes, comparing
keys compares the lists of codes lexicographically. -/
def palKey (P : List Nat) : Nat := P.foldl (fun acc k => 16 * acc + k) 0

theorem palKey_injective {P Q : List Nat} (hP : IsPalette P) (hQ : IsPalette Q)
    (h : palKey P = palKey Q) : P = Q := by
  obtain ⟨hPl, -, hP16⟩ := hP
  obtain ⟨hQl, -, hQ16⟩ := hQ
  match P, Q, hPl, hQl with
  | [a, b, c, d], [a', b', c', d'], _, _ =>
    simp only [palKey, List.foldl] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hP16 hQ16
    have : a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by omega
    obtain ⟨rfl, rfl, rfl, rfl⟩ := this
    rfl

/-- All palettes, in increasing order of their keys: the strictly increasing lists
`[a, b, c, d]` of codes below `16`. -/
def allPalettes : List (List Nat) :=
  (List.range 16).flatMap fun a =>
    (List.range' (a + 1) (15 - a)).flatMap fun b =>
      (List.range' (b + 1) (15 - b)).flatMap fun c =>
        (List.range' (c + 1) (15 - c)).map fun d => [a, b, c, d]

theorem mem_allPalettes {P : List Nat} : P ∈ allPalettes ↔ IsPalette P := by
  unfold allPalettes IsPalette
  simp only [List.mem_flatMap, List.mem_range, List.mem_range'_1, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩
    refine ⟨rfl, ?_, ?_⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_imp_iff, implies_true]
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      omega
  · rintro ⟨hl, hs, h16⟩
    match P, hl with
    | [a, b, c, d], _ =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_imp_iff,
        implies_true] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h16
      exact ⟨a, by omega, b, by omega, c, by omega, d, by omega, rfl⟩

/-! ## The group of order 32 -/

/-- The 32 elements of the group: a symmetry of the square, and whether the two colors are
exchanged on the vertical and on the horizontal axis. -/
def groupElems : List (Sym8 × Bool × Bool) :=
  Sym8.all.flatMap fun g => [(g, false, false), (g, false, true), (g, true, false), (g, true, true)]

/-- The grid map of a group element (with the offset `0`). -/
def elemGridMap (e : Sym8 × Bool × Bool) : GridMap := e.1.toGridMap 0

/-- The renaming of colors of a group element. -/
def elemColorMap (e : Sym8 × Bool × Bool) : ColorMap := ColorMap.flips e.2.1 e.2.2

theorem elemColorMap_injective (e : Sym8 × Bool × Bool) : (elemColorMap e).Injective :=
  ColorMap.flips_injective _ _

/-- The action of a group element on tiles. -/
def elemTile (e : Sym8 × Bool × Bool) (t : WangTile) : WangTile :=
  tileImg (elemGridMap e).sideInv (elemColorMap e) t

/-- The action of a group element on codes. -/
def actCode (e : Sym8 × Bool × Bool) (k : Nat) : Nat := code (elemTile e (binTile k))

/-- The table of a group element: the images of the codes `0, …, 15`. -/
def tableOf (e : Sym8 × Bool × Bool) : List Nat := (List.range 16).map (actCode e)

/-- The 32 tables of the group. -/
def tables : List (List Nat) := groupElems.map tableOf

/-- The table of the identity. -/
def idTable : List Nat := List.range 16

/-- The composition of two tables: first `σ`, then `τ`. -/
def compTable (τ σ : List Nat) : List Nat := (List.range 16).map fun k => τ.getD (σ.getD k 0) 0

/-- The image of a palette under a table: the sorted list of the images of its codes. -/
def imgPal (τ : List Nat) (P : List Nat) : List Nat := isort (P.map fun k => τ.getD k 0)

theorem swap01_le {k : Nat} (h : k ≤ 1) : swap01 k ≤ 1 := by
  unfold swap01
  split
  · omega
  · split <;> omega

theorem flips_on_le (fv fh : Bool) (d : Side) {k : Nat} (h : k ≤ 1) :
    (ColorMap.flips fv fh).on d k ≤ 1 := by
  unfold ColorMap.on ColorMap.flips
  cases isVertical d <;> cases fh <;> cases fv <;>
    simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    first | exact h | exact swap01_le h

theorem isBinary_elemTile (e : Sym8 × Bool × Bool) {t : WangTile} (h : IsBinary t) :
    IsBinary (elemTile e t) := by
  have hc := color_le_of_isBinary h
  unfold IsBinary elemTile elemColorMap
  have := fun d => flips_on_le e.2.1 e.2.2 d (hc ((elemGridMap e).sideInv d))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := this .north; rwa [← color_tileImg] at this
  · have := this .east; rwa [← color_tileImg] at this
  · have := this .south; rwa [← color_tileImg] at this
  · have := this .west; rwa [← color_tileImg] at this

theorem binTile_actCode (e : Sym8 × Bool × Bool) (k : Nat) :
    binTile (actCode e k) = elemTile e (binTile k) :=
  binTile_code (isBinary_elemTile e (isBinary_binTile k))

theorem actCode_lt (e : Sym8 × Bool × Bool) (k : Nat) : actCode e k < 16 :=
  code_lt (isBinary_elemTile e (isBinary_binTile k))

theorem getD_tableOf (e : Sym8 × Bool × Bool) {k : Nat} (hk : k < 16) :
    (tableOf e).getD k 0 = actCode e k := by
  unfold tableOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

theorem getD_compTable (τ σ : List Nat) {k : Nat} (hk : k < 16) :
    (compTable τ σ).getD k 0 = τ.getD (σ.getD k 0) 0 := by
  unfold compTable
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

theorem getD_idTable {k : Nat} (hk : k < 16) : idTable.getD k 0 = k := by
  unfold idTable
  rw [List.getD_eq_getElem?_getD, List.getElem?_range hk]
  rfl

/-- The image of the image is the image under the composed table. -/
theorem imgPal_imgPal (τ σ : List Nat) {P : List Nat} (hP : ∀ k ∈ P, k < 16) :
    imgPal τ (imgPal σ P) = imgPal (compTable τ σ) P := by
  unfold imgPal
  apply isort_eq_of_perm
  have h1 : (List.map (fun k => τ.getD k 0) (isort (P.map fun k => σ.getD k 0))).Perm
      (List.map (fun k => τ.getD k 0) (P.map fun k => σ.getD k 0)) :=
    (perm_isort _).map _
  refine h1.trans ?_
  have h2 : List.map (fun k => τ.getD k 0) (P.map fun k => σ.getD k 0) =
      P.map (fun k => (compTable τ σ).getD k 0) := by
    rw [List.map_map]
    exact List.map_congr_left (fun k hk => (getD_compTable τ σ (hP k hk)).symm)
  rw [h2]

theorem imgPal_idTable {P : List Nat} (hP : IsPalette P) : imgPal idTable P = P := by
  unfold imgPal
  rw [List.map_congr_left (fun k hk => getD_idTable (hP.2.2 k hk)), List.map_id']
  exact isort_eq_self (hP.2.1.imp Nat.le_of_lt)

theorem mem_imgPal {τ P : List Nat} {j : Nat} :
    j ∈ imgPal τ P ↔ ∃ k ∈ P, τ.getD k 0 = j := by
  unfold imgPal
  rw [mem_isort, List.mem_map]

theorem imgPal_lt {e : Sym8 × Bool × Bool} {P : List Nat} : ∀ j ∈ imgPal (tableOf e) P, j < 16 := by
  intro j hj
  obtain ⟨k, -, rfl⟩ := mem_imgPal.mp hj
  unfold tableOf
  rw [List.getD_eq_getElem?_getD]
  by_cases hk : k < 16
  · rw [List.getElem?_map, List.getElem?_range hk]
    exact actCode_lt e k
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp

/-- **The image of a palette is the palette of the images of its tiles** under the symmetry of
tiling problems given by the group element. -/
theorem sameTiles_imgPal (e : Sym8 × Bool × Bool) {P : List Nat} (hP : ∀ k ∈ P, k < 16) :
    SameTiles (paletteTiles (imgPal (tableOf e) P))
      (tilesImg (elemGridMap e) (elemColorMap e) (paletteTiles P)) := by
  intro t
  unfold paletteTiles tilesImg
  simp only [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨k, hk, rfl⟩ := mem_imgPal.mp hj
    refine ⟨binTile k, ⟨k, hk, rfl⟩, ?_⟩
    rw [getD_tableOf e (hP k hk), binTile_actCode]
    rfl
  · rintro ⟨u, ⟨k, hk, rfl⟩, rfl⟩
    refine ⟨(tableOf e).getD k 0, mem_imgPal.mpr ⟨k, hk, rfl⟩, ?_⟩
    rw [getD_tableOf e (hP k hk), binTile_actCode]
    rfl

theorem hasSeparatingCorner_imgPal_iff (e : Sym8 × Bool × Bool) {P : List Nat}
    (hP : ∀ k ∈ P, k < 16) :
    HasSeparatingCorner (paletteTiles (imgPal (tableOf e) P)) ↔
      HasSeparatingCorner (paletteTiles P) := by
  rw [hasSeparatingCorner_congr (sameTiles_imgPal e hP)]
  exact hasSeparatingCorner_img_iff _ (elemColorMap_injective e) _

theorem hasFunctionalSide_imgPal_iff (e : Sym8 × Bool × Bool) {P : List Nat}
    (hP : ∀ k ∈ P, k < 16) :
    HasFunctionalSide (paletteTiles (imgPal (tableOf e) P)) ↔
      HasFunctionalSide (paletteTiles P) := by
  rw [hasFunctionalSide_congr (sameTiles_imgPal e hP)]
  exact hasFunctionalSide_img_iff _ (elemColorMap_injective e) _

/-- Two palettes are equivalent if a group element maps the first to the second. -/
def PalEquiv (P Q : List Nat) : Prop := ∃ e ∈ groupElems, imgPal (tableOf e) P = Q

/-- Equivalent palettes have equivalent tiling problems: the tiles of the second palette are
the images of the tiles of the first under a symmetry with injective renamings. -/
theorem PalEquiv.sameTiles {P Q : List Nat} (h : PalEquiv P Q) (hP : ∀ k ∈ P, k < 16) :
    ∃ e ∈ groupElems, SameTiles (paletteTiles Q)
      (tilesImg (elemGridMap e) (elemColorMap e) (paletteTiles P)) := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, he, sameTiles_imgPal e hP⟩

end Tiling.Wang4
