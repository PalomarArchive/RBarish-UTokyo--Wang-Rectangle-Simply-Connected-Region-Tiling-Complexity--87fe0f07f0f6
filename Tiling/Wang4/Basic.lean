module

public import Tiling.Wang.Defs
import Lean.Elab.Tactic.Omega

/-!
# Sides and Wang tiles: basic facts

Decidable equality of sides and tiles, the axis of a side, adjacent sides (two sides that meet
at a corner of the square), the colors that a set of tiles shows on a side, binary tiles and
their codes, and lists without repetitions.

A binary tile is a tile whose four colors are `0` or `1`. A binary tile is written as the
binary word `nesw` of its colors on the north, east, south and west side, or as the number with
these binary digits (its *code*), so that the code of the tile `1101` is `13`.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling

deriving instance DecidableEq for Side
deriving instance DecidableEq for WangTile

/-! ## Sides -/

/-- The list of the four sides. -/
def allSides : List Side := [.north, .east, .south, .west]

theorem mem_allSides (d : Side) : d ∈ allSides := by
  cases d <;> simp [allSides]

theorem forall_side {p : Side → Prop} : (∀ d, p d) ↔ p .north ∧ p .east ∧ p .south ∧ p .west :=
  ⟨fun h => ⟨h _, h _, h _, h _⟩, fun ⟨h1, h2, h3, h4⟩ d => by cases d <;> assumption⟩

theorem exists_side {p : Side → Prop} : (∃ d, p d) ↔ p .north ∨ p .east ∨ p .south ∨ p .west :=
  ⟨fun ⟨d, h⟩ => by cases d <;> simp_all, fun h => by
    rcases h with h | h | h | h <;> exact ⟨_, h⟩⟩

/-- Statements about all sides are decidable. -/
instance decidableForallSide (p : Side → Prop) [DecidablePred p] : Decidable (∀ d, p d) :=
  decidable_of_iff _ forall_side.symm

/-- Statements about some side are decidable. -/
instance decidableExistsSide (p : Side → Prop) [DecidablePred p] : Decidable (∃ d, p d) :=
  decidable_of_iff _ exists_side.symm

@[simp] theorem opposite_opposite (d : Side) : d.opposite.opposite = d := by
  cases d <;> rfl

theorem opposite_ne (d : Side) : d.opposite ≠ d := by
  cases d <;> decide

theorem opposite_injective {d e : Side} (h : d.opposite = e.opposite) : d = e := by
  cases d <;> cases e <;> first | rfl | exact absurd h (by decide)

/-- The north and south sides are vertical (their colors are the vertical colors); the east
and west sides are horizontal. -/
def isVertical : Side → Bool
  | .north => true
  | .east => false
  | .south => true
  | .west => false

@[simp] theorem isVertical_opposite (d : Side) : isVertical d.opposite = isVertical d := by
  cases d <;> rfl

/-- Two sides are adjacent if they meet at a corner of the square: they are neither equal nor
opposite. -/
def SidesAdj (d v : Side) : Prop := d ≠ v ∧ d ≠ v.opposite

instance (d v : Side) : Decidable (SidesAdj d v) := by
  unfold SidesAdj; exact inferInstance

theorem sidesAdj_iff (d v : Side) : SidesAdj d v ↔ isVertical d ≠ isVertical v := by
  cases d <;> cases v <;> decide

theorem SidesAdj.symm {d v : Side} (h : SidesAdj d v) : SidesAdj v d := by
  rw [sidesAdj_iff] at h ⊢; exact fun e => h e.symm

theorem SidesAdj.opposite_right {d v : Side} (h : SidesAdj d v) : SidesAdj d v.opposite := by
  rw [sidesAdj_iff] at h ⊢; simpa using h

theorem SidesAdj.opposite_left {d v : Side} (h : SidesAdj d v) : SidesAdj d.opposite v := by
  rw [sidesAdj_iff] at h ⊢; simpa using h

/-- The side that follows a side in clockwise order: north, east, south, west. -/
def nextSide : Side → Side
  | .north => .east
  | .east => .south
  | .south => .west
  | .west => .north

theorem sidesAdj_nextSide (d : Side) : SidesAdj d (nextSide d) := by
  cases d <;> decide

/-! ## Tiles -/

theorem WangTile.ext_color {t u : WangTile} (h : ∀ d, t.color d = u.color d) : t = u := by
  cases t; cases u
  have h1 := h .north; have h2 := h .east; have h3 := h .south; have h4 := h .west
  simp only [WangTile.color] at h1 h2 h3 h4
  subst h1 h2 h3 h4; rfl

theorem WangTile.ne_iff {t u : WangTile} : t ≠ u ↔ ∃ d, t.color d ≠ u.color d := by
  constructor
  · intro h
    by_cases hc : ∀ d, t.color d = u.color d
    · exact absurd (WangTile.ext_color hc) h
    · simpa using hc
  · rintro ⟨d, hd⟩ rfl; exact hd rfl

@[simp] theorem color_mk_north (n e s w : Nat) : (WangTile.mk n e s w).color .north = n := rfl
@[simp] theorem color_mk_east (n e s w : Nat) : (WangTile.mk n e s w).color .east = e := rfl
@[simp] theorem color_mk_south (n e s w : Nat) : (WangTile.mk n e s w).color .south = s := rfl
@[simp] theorem color_mk_west (n e s w : Nat) : (WangTile.mk n e s w).color .west = w := rfl

/-- A default tile, used where some tile has to be named. -/
instance : Inhabited WangTile := ⟨⟨0, 0, 0, 0⟩⟩

/-- The set `T` of tiles shows the color `k` on the side `d`: some tile of `T` has the color
`k` on `d`. -/
def Shows (T : List WangTile) (d : Side) (k : Nat) : Prop := ∃ t ∈ T, t.color d = k

instance (T : List WangTile) (d : Side) (k : Nat) : Decidable (Shows T d k) := by
  unfold Shows; exact inferInstance

theorem shows_of_mem {T : List WangTile} {t : WangTile} (h : t ∈ T) (d : Side) :
    Shows T d (t.color d) := ⟨t, h, rfl⟩

/-- Two lists of tiles have the same members. -/
def SameTiles (T T' : List WangTile) : Prop := ∀ t, t ∈ T ↔ t ∈ T'

theorem SameTiles.symm {T T' : List WangTile} (h : SameTiles T T') : SameTiles T' T :=
  fun t => (h t).symm

theorem shows_congr {T T' : List WangTile} (h : SameTiles T T') (d : Side) (k : Nat) :
    Shows T d k ↔ Shows T' d k := by
  unfold Shows
  exact ⟨fun ⟨t, ht, e⟩ => ⟨t, (h t).mp ht, e⟩, fun ⟨t, ht, e⟩ => ⟨t, (h t).mpr ht, e⟩⟩

/-- A tiling problem depends only on the set of tiles, not on the order or the repetitions of
the list. -/
theorem isWangTiling_congr {T T' : List WangTile} (h : SameTiles T T') (S : Cell → Prop)
    (frame : Cell → Side → Nat) (tile : Cell → WangTile) :
    IsWangTiling T S frame tile ↔ IsWangTiling T' S frame tile := by
  unfold IsWangTiling
  constructor
  · intro H c hc; exact ⟨(h _).mp (H c hc).1, (H c hc).2⟩
  · intro H c hc; exact ⟨(h _).mpr (H c hc).1, (H c hc).2⟩

/-- A frame color on a boundary edge that no tile of `T` shows on that side makes a tiling
impossible. -/
theorem no_tiling_of_frame_not_shown {T : List WangTile} {S : Cell → Prop}
    {frame : Cell → Side → Nat} {c : Cell} {d : Side} (hc : S c) (hb : ¬ S (neighbor c d))
    (hf : ¬ Shows T d (frame c d)) (tile : Cell → WangTile) : ¬ IsWangTiling T S frame tile := by
  intro H
  obtain ⟨hmem, hsides⟩ := H c hc
  exact hf ⟨tile c, hmem, (hsides d).2 hb⟩

/-! ## Binary tiles and codes -/

/-- A tile is binary if all its colors are `0` or `1`. -/
def IsBinary (t : WangTile) : Prop :=
  t.north ≤ 1 ∧ t.east ≤ 1 ∧ t.south ≤ 1 ∧ t.west ≤ 1

instance (t : WangTile) : Decidable (IsBinary t) := by
  unfold IsBinary; exact inferInstance

/-- The code of a tile: the number with the binary digits `nesw`. -/
def code (t : WangTile) : Nat := 8 * t.north + 4 * t.east + 2 * t.south + t.west

/-- The binary tile with a given code (for codes below `16`). -/
def binTile (k : Nat) : WangTile := ⟨k / 8 % 2, k / 4 % 2, k / 2 % 2, k % 2⟩

theorem isBinary_binTile (k : Nat) : IsBinary (binTile k) := by
  simp only [IsBinary, binTile]; omega

theorem binTile_code {t : WangTile} (h : IsBinary t) : binTile (code t) = t := by
  obtain ⟨n, e, s, w⟩ := t
  unfold IsBinary at h
  simp only at h
  unfold binTile code
  simp only [WangTile.mk.injEq]
  omega

theorem code_binTile {k : Nat} (h : k < 16) : code (binTile k) = k := by
  unfold code binTile; simp only; omega

theorem code_lt {t : WangTile} (h : IsBinary t) : code t < 16 := by
  unfold IsBinary at h; unfold code; omega

theorem code_injective {t u : WangTile} (ht : IsBinary t) (hu : IsBinary u)
    (h : code t = code u) : t = u := by
  rw [← binTile_code ht, ← binTile_code hu, h]

theorem binTile_injective {k l : Nat} (hk : k < 16) (hl : l < 16) (h : binTile k = binTile l) :
    k = l := by
  rw [← code_binTile hk, ← code_binTile hl, h]

theorem color_binTile_le (k : Nat) (d : Side) : (binTile k).color d ≤ 1 := by
  cases d <;> simp only [binTile, WangTile.color] <;> omega

theorem color_le_of_isBinary {t : WangTile} (h : IsBinary t) (d : Side) : t.color d ≤ 1 := by
  unfold IsBinary at h; cases d <;> simp only [WangTile.color] <;> omega

/-! ## Lists without repetitions -/

/-- The list with the repetitions removed (the last occurrence of each element is kept). -/
def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => if a ∈ l then dedupList l else a :: dedupList l

theorem mem_dedupList {α : Type} [DecidableEq α] {a : α} {l : List α} :
    a ∈ dedupList l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedupList]
  | cons b l ih =>
    unfold dedupList
    by_cases hb : b ∈ l
    · rw [ite_eq_left hb, ih]
      constructor
      · exact List.mem_cons_of_mem b
      · intro h
        rcases List.mem_cons.mp h with rfl | h
        · exact hb
        · exact h
    · rw [ite_eq_right hb, List.mem_cons, ih, List.mem_cons]

theorem nodup_dedupList {α : Type} [DecidableEq α] (l : List α) : (dedupList l).Nodup := by
  induction l with
  | nil => simp [dedupList]
  | cons b l ih =>
    unfold dedupList
    by_cases hb : b ∈ l
    · rw [ite_eq_left hb]; exact ih
    · rw [ite_eq_right hb, List.nodup_cons, mem_dedupList]; exact ⟨hb, ih⟩

theorem length_dedupList_le {α : Type} [DecidableEq α] (l : List α) :
    (dedupList l).length ≤ l.length := by
  induction l with
  | nil => simp [dedupList]
  | cons b l ih =>
    unfold dedupList
    by_cases hb : b ∈ l
    · rw [ite_eq_left hb]; simp only [List.length_cons]; omega
    · rw [ite_eq_right hb]; simp only [List.length_cons]; omega

/-- A list of length at most `n` contains no `n + 1` different elements: if `l'` has no
repetitions and all its elements belong to `l`, then `l'` is not longer than `l`. -/
theorem length_le_of_nodup_subset {α : Type} {l l' : List α} (hd : l'.Nodup)
    (hs : ∀ a ∈ l', a ∈ l) : l'.length ≤ l.length :=
  List.Nodup.length_le_of_subset hd hs

/-- If a list without repetitions lies in a list of the same length without repetitions, the
two lists have the same members. -/
theorem mem_of_nodup_subset_of_length {α : Type} {l l' : List α} (hd : l'.Nodup)
    (hs : ∀ a ∈ l', a ∈ l) (hlen : l.length ≤ l'.length) : ∀ a ∈ l, a ∈ l' := by
  intro a ha
  by_cases h : a ∈ l'
  · exact h
  · have hd' : (a :: l').Nodup := List.nodup_cons.mpr ⟨h, hd⟩
    have := List.Nodup.length_le_of_subset hd' (by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hs b hb)
    simp only [List.length_cons] at this
    omega

end Tiling.Wang4
