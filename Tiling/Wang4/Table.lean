module

public import Tiling.Wang4.ClassifyData
import Lean.Elab.Tactic.Omega

/-!
# The 27 remaining palettes: the facts that solve them

For each of the 27 palettes in which no corner separates the tiles and no side is functional,
this file proves the property of the palette on which the solution of its tiling problem
rests.

* **Ten palettes are sets of satisfying assignments of formulas in 2-CNF** (`twoCNFTable`,
  `twoCNFTable_spec`, `isTwoCNFSet_of_mem_twoCNFPalettes`). A tile is written as the word
  `nesw` of its colors; for example the tiles `0000`, `0001`, `0010`, `1100` are the satisfying
  assignments of `(n ↔ e) ∧ ¬(e ∧ s) ∧ ¬(e ∧ w) ∧ ¬(s ∧ w)`.
* **Ten palettes show few words on one side of a row or a column of tiles.** A *line* of
  tiles in the direction `d` is a sequence of tiles in which each tile has on its side `d` the
  color of the opposite side of the next tile (`IsLine`); a row is a line in the direction
  east, and a column a line in the direction south. In four palettes every tile satisfies
  `n + e ≤ w`, and thus the north sides of a row show at most one `1` (`rowWord_le_one`). In
  three palettes every tile satisfies `n + e ≤ s`, and thus the east sides of a column show at
  most one `1` (`columnWord_le_one`). In three palettes every tile satisfies `n ≤ e ≤ s`, and
  thus the east sides of a column show a word `0 … 0 1 … 1` (`columnWord_step`). In each case a
  line of `ℓ` tiles shows one of `ℓ + 1` words.
* **Seven palettes** are described by equations and inequalities between the colors, from
  which their tilings are reformulated: for example, the palette `0000`, `0001`, `0110`,
  `1100` is the set of binary words with `e = n + s` and `w + e ≤ 1`
  (`mem_palette_0_1_6_12`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling

/-! ## Membership in a palette, tested on the sixteen binary tiles -/

/-- A property of binary tiles describes a palette if it holds for exactly the tiles of the
palette among the sixteen binary tiles. -/
theorem mem_paletteTiles_iff_of_check {P : List Nat} (p : WangTile → Bool)
    (h : ((List.range 16).all fun k => decide (k ∈ P) == p (binTile k)) = true)
    (hP : ∀ k ∈ P, k < 16) (t : WangTile) :
    t ∈ paletteTiles P ↔ IsBinary t ∧ p t = true := by
  have hall := List.all_eq_true.mp h
  unfold paletteTiles
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have := hall k (List.mem_range.mpr (hP k hk))
    rw [decide_eq_true hk] at this
    exact ⟨isBinary_binTile k, (beq_iff_eq.mp this).symm⟩
  · rintro ⟨hb, hp⟩
    have := hall (code t) (List.mem_range.mpr (code_lt hb))
    rw [binTile_code hb, hp] at this
    exact ⟨code t, of_decide_eq_true (beq_iff_eq.mp this), binTile_code hb⟩

/-! ## Ten palettes of satisfying assignments of formulas in 2-CNF -/

/-- The clause `a → b`: if the color on the side `a` is `1`, the color on the side `b` is
`1`. -/
def cImp (a b : Side) : Clause := [⟨a, false⟩, ⟨b, true⟩]

/-- The clause `¬(a ∧ b)`: the colors on the sides `a` and `b` are not both `1`. -/
def cNand (a b : Side) : Clause := [⟨a, false⟩, ⟨b, false⟩]

/-- The clause `a ∨ b`: one of the colors on the sides `a` and `b` is `1`. -/
def cOr (a b : Side) : Clause := [⟨a, true⟩, ⟨b, true⟩]

/-- The two clauses of `a ↔ b`: the colors on the sides `a` and `b` are equal. -/
def cIff (a b : Side) : CNF := [cImp a b, cImp b a]

/-- The ten palettes whose tiles are the satisfying assignments of a formula in 2-CNF, each
with its formula. -/
def twoCNFTable : List (List Nat × CNF) :=
  [([0, 1, 2, 12],
      cIff .north .east ++ [cNand .east .south, cNand .east .west, cNand .south .west]),
   ([0, 1, 2, 13], cIff .north .east ++ [cImp .east .west, cNand .south .west]),
   ([0, 1, 3, 12], cIff .north .east ++ [cNand .east .west, cImp .south .west]),
   ([0, 1, 3, 13],
      cIff .north .east ++ [cNand .east .south, cImp .east .west, cImp .south .west]),
   ([0, 1, 3, 15], cIff .north .east ++ [cImp .east .south, cImp .south .west]),
   ([0, 1, 6, 14], [cImp .north .south] ++ cIff .east .south ++ [cNand .south .west]),
   ([0, 1, 7, 15], [cImp .north .south] ++ cIff .east .south ++ [cImp .south .west]),
   ([0, 3, 7, 11],
      [cNand .north .east, cImp .north .west, cImp .east .west] ++ cIff .south .west),
   ([1, 2, 3, 13], cIff .north .east ++ [cNand .east .south, cOr .south .west]),
   ([1, 2, 6, 9],
      [cImp .north .west, cNand .east .west, cNand .south .west, cOr .south .west])]

/-- The palettes of the table of formulas are the ten palettes of the classification. -/
theorem twoCNFTable_palettes : twoCNFTable.map (fun p => p.1) = twoCNFPalettes := by decide

theorem twoCNFTable_check :
    (twoCNFTable.all fun p => p.1.all (fun k => decide (k < 16)) &&
      p.2.all (fun cl => decide (cl.length ≤ 2)) &&
      (List.range 16).all fun k => decide (k ∈ p.1) == p.2.eval (binTile k)) = true := by
  decide +kernel

/-- **The ten formulas.** Each formula of the table is in 2-CNF, and the tiles of its palette
are exactly the binary tiles that satisfy it. -/
theorem twoCNFTable_spec : ∀ p ∈ twoCNFTable, p.2.IsTwo ∧ IsSolutionSet (paletteTiles p.1) p.2 := by
  intro p hp
  have h := List.all_eq_true.mp twoCNFTable_check p hp
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h16, h2⟩, hsol⟩ := h
  refine ⟨fun cl hcl => of_decide_eq_true (List.all_eq_true.mp h2 cl hcl), fun t => ?_⟩
  exact mem_paletteTiles_iff_of_check (fun t => p.2.eval t) hsol
    (fun k hk => of_decide_eq_true (List.all_eq_true.mp h16 k hk)) t

/-- The tiles of each of the ten palettes are the satisfying assignments of a formula in
2-CNF. -/
theorem isTwoCNFSet_of_mem_twoCNFPalettes {P : List Nat} (hP : P ∈ twoCNFPalettes) :
    IsTwoCNFSet (paletteTiles P) := by
  rw [← twoCNFTable_palettes] at hP
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hP
  exact ⟨p.2, twoCNFTable_spec p hp⟩

/-! ## Lines of tiles -/

/-- A line of tiles of `T` in the direction `d`: a sequence of tiles of `T` in which each tile
has on its side `d` the color of the opposite side of the next tile. A row of tiles, read from
west to east, is a line in the direction east; a column of tiles, read from north to south, is
a line in the direction south. -/
def IsLine (T : List WangTile) (d : Side) : List WangTile → Prop
  | [] => True
  | [t] => t ∈ T
  | t :: u :: r => t ∈ T ∧ t.color d = u.color d.opposite ∧ IsLine T d (u :: r)

theorem IsLine.head_mem {T : List WangTile} {d : Side} {t : WangTile} {r : List WangTile}
    (h : IsLine T d (t :: r)) : t ∈ T := by
  cases r with
  | nil => exact h
  | cons u r => exact h.1

theorem IsLine.tail {T : List WangTile} {d : Side} {t : WangTile} {r : List WangTile}
    (h : IsLine T d (t :: r)) : IsLine T d r := by
  cases r with
  | nil => trivial
  | cons u r => exact h.2.2

/-- If every tile satisfies `a + out ≤ in` for its colors on a side `a`, on the side `d` of the
direction of the line and on the opposite side, then the sum of the colors on the sides `a`
along a line is at most the color on the entering side of the first tile. -/
theorem line_sum_le_first {T : List WangTile} {d a : Side}
    (hT : ∀ t ∈ T, t.color a + t.color d ≤ t.color d.opposite) :
    ∀ {t : WangTile} {r : List WangTile}, IsLine T d (t :: r) →
      ((t :: r).map fun u => u.color a).sum ≤ t.color d.opposite := by
  intro t r
  induction r generalizing t with
  | nil =>
    intro h
    have := hT t h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  | cons u r ih =>
    intro h
    have h1 := hT t h.1
    have h2 := ih h.2.2
    have h3 := h.2.1
    rw [List.map_cons, List.sum_cons]
    omega

/-- If every tile satisfies `a + in ≤ out` and has a color at most `M` on the side `d` of the
direction of the line, then the sum of the colors on the sides `a` along a line, plus the
color on the entering side of the first tile, is at most `M`. -/
theorem line_sum_le_last {T : List WangTile} {d a : Side} {M : Nat}
    (hT : ∀ t ∈ T, t.color a + t.color d.opposite ≤ t.color d) (hM : ∀ t ∈ T, t.color d ≤ M) :
    ∀ {t : WangTile} {r : List WangTile}, IsLine T d (t :: r) →
      ((t :: r).map fun u => u.color a).sum + t.color d.opposite ≤ M := by
  intro t r
  induction r generalizing t with
  | nil =>
    intro h
    have := hT t h
    have := hM t h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  | cons u r ih =>
    intro h
    have h1 := hT t h.1
    have h2 := ih h.2.2
    have h3 := h.2.1
    rw [List.map_cons, List.sum_cons]
    omega

/-- If every tile satisfies `in ≤ a ≤ out`, the colors on the sides `a` along a line are
nondecreasing. -/
theorem line_monotone {T : List WangTile} {d a : Side}
    (hT : ∀ t ∈ T, t.color d.opposite ≤ t.color a ∧ t.color a ≤ t.color d) :
    ∀ {r : List WangTile}, IsLine T d r → (r.map fun u => u.color a).Pairwise (· ≤ ·) := by
  -- the leaving color of the first tile is a lower bound for all later tiles
  have key : ∀ {r : List WangTile} {t : WangTile}, IsLine T d (t :: r) →
      ∀ x ∈ r.map (fun u => u.color a), t.color d ≤ x := by
    intro r
    induction r with
    | nil => intro t _ x hx; simp at hx
    | cons u r ih =>
      intro t h x hx
      have hu := hT u h.2.2.head_mem
      have h3 := h.2.1
      rw [List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · have := ih h.2.2 x hx
        omega
  intro r
  induction r with
  | nil => intro _; exact List.Pairwise.nil
  | cons t r ih =>
    intro h
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun x hx => ?_, ih h.tail⟩
    have := key h x hx
    have := (hT t h.head_mem).2
    omega

/-- A nondecreasing word over the colors `0` and `1` has the form `0 … 0 1 … 1`. -/
theorem step_of_monotone {w : List Nat} (hmono : w.Pairwise (· ≤ ·)) (hbin : ∀ x ∈ w, x ≤ 1) :
    ∃ k, k ≤ w.length ∧ w = List.replicate k 0 ++ List.replicate (w.length - k) 1 := by
  induction w with
  | nil => exact ⟨0, Nat.le_refl _, rfl⟩
  | cons a w ih =>
    rw [List.pairwise_cons] at hmono
    obtain ⟨k, hk, hw⟩ := ih hmono.2 (fun x hx => hbin x (List.mem_cons_of_mem a hx))
    have ha := hbin a (List.mem_cons_self ..)
    by_cases ha0 : a = 0
    · refine ⟨k + 1, by simp only [List.length_cons]; omega, ?_⟩
      have e : (a :: w).length - (k + 1) = w.length - k := by simp only [List.length_cons]; omega
      rw [e, List.replicate_succ, List.cons_append, ← hw, ha0]
    · have ha1 : a = 1 := by omega
      refine ⟨0, Nat.zero_le _, ?_⟩
      have hall : ∀ x ∈ w, x = 1 := by
        intro x hx
        have := hmono.1 x hx
        have := hbin x (List.mem_cons_of_mem a hx)
        omega
      have hw1 : w = List.replicate w.length 1 := List.eq_replicate_iff.mpr ⟨rfl, hall⟩
      simp only [List.replicate_zero, List.nil_append, List.length_cons, Nat.sub_zero,
        List.replicate_succ]
      rw [ha1, ← hw1]

/-! ## Ten palettes with few words -/

theorem rowWordPalettes_check : ∀ P ∈ rowWordPalettes, ∀ t ∈ paletteTiles P,
    t.color .north + t.color .east ≤ t.color Side.east.opposite := by
  decide

theorem columnOnePalettes_check : ∀ P ∈ columnOnePalettes, ∀ t ∈ paletteTiles P,
    t.color .east + t.color Side.south.opposite ≤ t.color .south ∧ t.color .south ≤ 1 := by
  decide

theorem columnStepPalettes_check : ∀ P ∈ columnStepPalettes, ∀ t ∈ paletteTiles P,
    (t.color Side.south.opposite ≤ t.color .east ∧ t.color .east ≤ t.color .south) ∧
      t.color .east ≤ 1 := by
  decide

/-- **At most one `1` on the north sides of a row.** In each of the four palettes every tile
satisfies `n + e ≤ w`; hence in a row of tiles, of any length, the word on the north sides has
at most one `1`. -/
theorem rowWord_le_one {P : List Nat} (hP : P ∈ rowWordPalettes) {r : List WangTile}
    (hr : IsLine (paletteTiles P) .east r) : (r.map fun t => t.north).sum ≤ 1 := by
  cases r with
  | nil => simp
  | cons t r =>
    have h1 := line_sum_le_first (a := .north) (rowWordPalettes_check P hP) hr
    have h2 := color_le_of_isBinary (isBinary_of_mem_paletteTiles hr.head_mem) Side.east.opposite
    exact Nat.le_trans h1 h2

/-- **At most one `1` on the east sides of a column.** In each of the three palettes every
tile satisfies `n + e ≤ s`; hence in a column of tiles, of any length, the word on the east
sides has at most one `1`. -/
theorem columnWord_le_one {P : List Nat} (hP : P ∈ columnOnePalettes) {r : List WangTile}
    (hr : IsLine (paletteTiles P) .south r) : (r.map fun t => t.east).sum ≤ 1 := by
  cases r with
  | nil => simp
  | cons t r =>
    have h1 := line_sum_le_last (a := .east) (M := 1)
      (fun t ht => (columnOnePalettes_check P hP t ht).1)
      (fun t ht => (columnOnePalettes_check P hP t ht).2) hr
    exact Nat.le_trans (Nat.le_add_right _ _) h1

/-- **A word `0 … 0 1 … 1` on the east sides of a column.** In each of the three palettes
every tile satisfies `n ≤ e ≤ s`; hence in a column of tiles, of any length, the word on the
east sides consists of zeros followed by ones. -/
theorem columnWord_step {P : List Nat} (hP : P ∈ columnStepPalettes) {r : List WangTile}
    (hr : IsLine (paletteTiles P) .south r) :
    ∃ k, k ≤ r.length ∧
      (r.map fun t => t.east) = List.replicate k 0 ++ List.replicate (r.length - k) 1 := by
  have hmono := line_monotone (a := .east)
    (fun t ht => (columnStepPalettes_check P hP t ht).1) hr
  have hbin : ∀ x ∈ r.map (fun u => u.color .east), x ≤ 1 := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have hmem : ∀ {r : List WangTile}, IsLine (paletteTiles P) .south r → ∀ t ∈ r,
        t ∈ paletteTiles P := by
      intro r
      induction r with
      | nil => intro _ t ht; simp at ht
      | cons u r ih =>
        intro h t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact h.head_mem
        · exact ih h.tail t ht
    exact (columnStepPalettes_check P hP t (hmem hr t ht)).2
  have := step_of_monotone hmono hbin
  rw [List.length_map] at this
  exact this

/-! ## Seven palettes described by equations and inequalities -/

/-- The palette `0000`, `0001`, `0110`, `1100` is the set of binary words with `e = n + s` and
`w + e ≤ 1`. -/
theorem mem_palette_0_1_6_12 (t : WangTile) :
    t ∈ paletteTiles [0, 1, 6, 12] ↔
      IsBinary t ∧ t.east = t.north + t.south ∧ t.west + t.east ≤ 1 := by
  rw [mem_paletteTiles_iff_of_check
    (fun t => decide (t.east = t.north + t.south ∧ t.west + t.east ≤ 1)) (by decide) (by decide),
    decide_eq_true_eq]

/-- The palette `0000`, `0001`, `0110`, `1101` is the set of binary words with `e = n + s`,
`n ≤ w` and `w + s ≤ 1`. -/
theorem mem_palette_0_1_6_13 (t : WangTile) :
    t ∈ paletteTiles [0, 1, 6, 13] ↔
      IsBinary t ∧ t.east = t.north + t.south ∧ t.north ≤ t.west ∧ t.west + t.south ≤ 1 := by
  rw [mem_paletteTiles_iff_of_check
    (fun t => decide (t.east = t.north + t.south ∧ t.north ≤ t.west ∧ t.west + t.south ≤ 1))
    (by decide) (by decide), decide_eq_true_eq]

/-- The palette `0001`, `0010`, `0100`, `1000` is the set of binary words with exactly one
`1`. -/
theorem mem_palette_1_2_4_8 (t : WangTile) :
    t ∈ paletteTiles [1, 2, 4, 8] ↔
      IsBinary t ∧ t.north + t.east + t.south + t.west = 1 := by
  rw [mem_paletteTiles_iff_of_check
    (fun t => decide (t.north + t.east + t.south + t.west = 1)) (by decide) (by decide),
    decide_eq_true_eq]

/-- The palette `0000`, `0011`, `0101`, `1100` is the set of binary words with
`n + w = e + s`, `n ≤ e` and `e + s ≤ 1`. -/
theorem mem_palette_0_3_5_12 (t : WangTile) :
    t ∈ paletteTiles [0, 3, 5, 12] ↔
      IsBinary t ∧ t.north + t.west = t.east + t.south ∧ t.north ≤ t.east ∧
        t.east + t.south ≤ 1 := by
  rw [mem_paletteTiles_iff_of_check
    (fun t => decide (t.north + t.west = t.east + t.south ∧ t.north ≤ t.east ∧
      t.east + t.south ≤ 1)) (by decide) (by decide), decide_eq_true_eq]

/-- The palette `0001`, `0010`, `0100`, `1101` is the set of binary words with
`e + s + w = n + 1`, `n ≤ e` and `e + s ≤ 1`. -/
theorem mem_palette_1_2_4_13 (t : WangTile) :
    t ∈ paletteTiles [1, 2, 4, 13] ↔
      IsBinary t ∧ t.east + t.south + t.west = t.north + 1 ∧ t.north ≤ t.east ∧
        t.east + t.south ≤ 1 := by
  rw [mem_paletteTiles_iff_of_check
    (fun t => decide (t.east + t.south + t.west = t.north + 1 ∧ t.north ≤ t.east ∧
      t.east + t.south ≤ 1)) (by decide) (by decide), decide_eq_true_eq]

/-- The palette `0000`, `0001`, `0111`, `1101` is the set of binary words with `e = n + s` and
`e ≤ w`. -/
theorem mem_palette_0_1_7_13 (t : WangTile) :
    t ∈ paletteTiles [0, 1, 7, 13] ↔
      IsBinary t ∧ t.east = t.north + t.south ∧ t.east ≤ t.west := by
  rw [mem_paletteTiles_iff_of_check
    (fun t => decide (t.east = t.north + t.south ∧ t.east ≤ t.west)) (by decide) (by decide),
    decide_eq_true_eq]

/-- The palette `0001`, `0010`, `0100`, `1001` is the set of binary words with
`e + s + w = 1` and `n ≤ w`. -/
theorem mem_palette_1_2_4_9 (t : WangTile) :
    t ∈ paletteTiles [1, 2, 4, 9] ↔
      IsBinary t ∧ t.east + t.south + t.west = 1 ∧ t.north ≤ t.west := by
  rw [mem_paletteTiles_iff_of_check
    (fun t => decide (t.east + t.south + t.west = 1 ∧ t.north ≤ t.west)) (by decide) (by decide),
    decide_eq_true_eq]

/-- The seven palettes that are described by equations and inequalities are the seven special
palettes of the classification. -/
theorem specialPalettes_eq : specialPalettes =
    [[0, 1, 6, 12], [0, 1, 6, 13], [1, 2, 4, 8], [0, 3, 5, 12], [1, 2, 4, 13], [0, 1, 7, 13],
      [1, 2, 4, 9]] := rfl

end Tiling.Wang4
