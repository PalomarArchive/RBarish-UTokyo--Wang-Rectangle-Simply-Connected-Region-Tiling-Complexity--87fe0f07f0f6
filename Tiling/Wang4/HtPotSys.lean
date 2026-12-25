module

public import Tiling.Wang4.HtPotential
public import Tiling.Grid.Rank
import Lean.Elab.Tactic.Omega

/-!
# Colors read from a function on the corners: bounds and the system of differences

Two facts about the functions `H` on the points from which a tiling is read (`CellOK`).

* **Bounds** (`exists_bounded`). If the offsets of the reader are `0` or `1`, the values of `H`
  at the two ends of a side of a cell differ by at most one (`side_bounds`). Along a chain of
  adjacent cells from a root, whose length is bounded by the number of cells (`exists_rank`),
  the values at the north-west corners change by at most one per step. Since the conditions
  only involve differences, `H` can be shifted so that its values at the corners of all cells
  lie between `0` and `2 L + 4`, where `L` is the length of a list of the cells.
* **The system** (`tmplOK_iff`). The conditions at a cell are a list of difference conditions
  `H (corner i) - H (corner j) ≤ k` (`tmpls`), each of which applies to the cells of one class
  of parities, possibly only if a given side is a boundary edge with a given frame color
  (`Tmpl.Applies`). For a frame with the colors `0` and `1`, the conditions at a cell hold
  exactly if all templates that apply to it hold.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo

variable {R : Reader} {ex : Bool → Bool → List (Fin 4 × Fin 4 × Int)} {S : Cell → Prop}
  {frame : Cell → Side → Nat}

/-! ## Bounds -/

/-- The offsets of a reader are `0` or `1`. -/
def OffSpec (R : Reader) : Prop :=
  ∀ px py, 0 ≤ R.ho px py ∧ R.ho px py ≤ 1 ∧ 0 ≤ R.vo px py ∧ R.vo px py ≤ 1

/-- Along the sides of a cell, the values of a function that satisfies the conditions differ
by at most one. -/
theorem side_bounds (hoff : OffSpec R) {H : Point → Int} {c : Cell}
    (h : CellOK R ex S frame H c) :
    (H (c.1 + 1, c.2) - H c ≤ 1 ∧ H c - H (c.1 + 1, c.2) ≤ 1) ∧
    (H (c.1, c.2 + 1) - H c ≤ 1 ∧ H c - H (c.1, c.2 + 1) ≤ 1) ∧
    (H (c.1 + 1, c.2 + 1) - H (c.1, c.2 + 1) ≤ 1 ∧
      H (c.1, c.2 + 1) - H (c.1 + 1, c.2 + 1) ≤ 1) ∧
    (H (c.1 + 1, c.2 + 1) - H (c.1 + 1, c.2) ≤ 1 ∧
      H (c.1 + 1, c.2) - H (c.1 + 1, c.2 + 1) ≤ 1) := by
  obtain ⟨hr, -, -⟩ := h
  have h1 := hr .north
  have h2 := hr .west
  have h3 := hr .south
  have h4 := hr .east
  simp only [scol, lcol_north, lcol_west, lcol_south, lcol_east, cval, corner] at h1 h2 h3 h4
  obtain ⟨o1, o2, o3, o4⟩ := hoff (pb c.1) (pb c.2)
  obtain ⟨o5, o6, -, -⟩ := hoff (pb c.1) (!pb c.2)
  obtain ⟨-, -, o7, o8⟩ := hoff (!pb c.1) (pb c.2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · split at h1 <;> omega
  · split at h2 <;> omega
  · split at h3 <;> omega
  · split at h4 <;> omega

/-- The values of a function that satisfies the conditions at the north-west corners of two
adjacent cells differ by at most one. -/
theorem adjacent_bound (hoff : OffSpec R) {H : Point → Int}
    (h : ∀ c, S c → CellOK R ex S frame H c) {c c' : Cell} (hc : S c) (hc' : S c')
    (adj : Adjacent c' c) : H c - H c' ≤ 1 ∧ H c' - H c ≤ 1 := by
  obtain ⟨x, y⟩ := c
  obtain ⟨x', y'⟩ := c'
  unfold Adjacent at adj
  simp only at adj
  rcases adj with ⟨rfl, h1 | h1⟩ | ⟨rfl, h1 | h1⟩
  · obtain ⟨-, ⟨b1, b2⟩, -, -⟩ := side_bounds hoff (h _ hc')
    simp only at b1 b2
    rw [h1] at b1 b2
    omega
  · obtain ⟨-, ⟨b1, b2⟩, -, -⟩ := side_bounds hoff (h _ hc)
    simp only at b1 b2
    rw [h1] at b1 b2
    omega
  · obtain ⟨⟨b1, b2⟩, -, -, -⟩ := side_bounds hoff (h _ hc')
    simp only at b1 b2
    rw [h1] at b1 b2
    omega
  · obtain ⟨⟨b1, b2⟩, -, -, -⟩ := side_bounds hoff (h _ hc)
    simp only at b1 b2
    rw [h1] at b1 b2
    omega

theorem scol_shift (H : Point → Int) (a : Int) (c : Cell) (d : Side) :
    scol R (fun p => H p + a) c d = scol R H c d := by
  cases d <;> simp only [scol, lcol_north, lcol_south, lcol_east, lcol_west, cval] <;>
    split <;> omega

/-- The conditions are invariant under adding a constant to the function. -/
theorem cellOK_shift {H : Point → Int} {c : Cell} (h : CellOK R ex S frame H c) (a : Int) :
    CellOK R ex S frame (fun p => H p + a) c := by
  obtain ⟨hr, hf, he⟩ := h
  refine ⟨fun d => ?_, fun d hn => ?_, fun e he' => ?_⟩
  · rw [scol_shift]
    exact hr d
  · rw [scol_shift]
    exact hf d hn
  · have := he e he'
    simp only [cval] at this ⊢
    omega

/-- **Bounded functions.** If a function on the points satisfies the conditions at every cell
of a region whose cells are those of the list `cells`, then a shifted function satisfies them
too and has values between `0` and `2 |cells| + 4` at the corners of all cells. -/
theorem exists_bounded (hoff : OffSpec R) (hR : IsRegion S) (cells : List Cell)
    (hS : ∀ c, S c ↔ c ∈ cells) {H : Point → Int} (h : ∀ c, S c → CellOK R ex S frame H c) :
    ∃ H' : Point → Int, (∀ c, S c → CellOK R ex S frame H' c) ∧
      ∀ c, S c → ∀ i, 0 ≤ cval H' c i ∧ cval H' c i ≤ 2 * cells.length + 4 := by
  obtain ⟨r, hr⟩ := hR.1
  obtain ⟨rank, hrank, hadj⟩ := exists_rank cells S hS r hr (fun c hc => hR.2.2.1 r c hr hc)
  have key : ∀ k, ∀ c, S c → rank c ≤ k → H c - H r ≤ rank c ∧ H r - H c ≤ rank c := by
    intro k
    induction k with
    | zero =>
      intro c hc hk
      by_cases hcr : c = r
      · subst hcr
        omega
      · obtain ⟨c', -, -, hlt⟩ := hadj c hc hcr
        omega
    | succ k ih =>
      intro c hc hk
      by_cases hcr : c = r
      · subst hcr
        omega
      · obtain ⟨c', hc', adj, hlt⟩ := hadj c hc hcr
        have h1 := ih c' hc' (by omega)
        have h2 := adjacent_bound hoff h hc hc' adj
        omega
  have hcorner : ∀ c, S c → ∀ i, cval H c i - H r ≤ rank c + 2 ∧
      H r - cval H c i ≤ rank c + 2 := by
    intro c hc i
    have h1 := key (rank c) c hc (Nat.le_refl _)
    obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, -, ⟨b5, b6⟩⟩ := side_bounds hoff (h c hc)
    match i with
    | 0 => simp only [cval, corner]; omega
    | 1 => simp only [cval, corner]; omega
    | 2 => simp only [cval, corner]; omega
    | 3 => simp only [cval, corner]; omega
  refine ⟨fun p => H p + ((cells.length : Int) + 2 - H r), fun c hc =>
    cellOK_shift (h c hc) _, fun c hc i => ?_⟩
  have h1 := hcorner c hc i
  have h2 := hrank c
  simp only [cval] at h1 ⊢
  omega

/-! ## The system of differences -/

/-- A template of a difference condition: at a cell with the parities `(px, py)`, and, if
`st = some f`, only if the side `side` is a boundary edge with the frame color `f`, the value at
the corner `tgt` minus the value at the corner `src` is at most `k`. -/
structure Tmpl where
  /-- The parity of the first coordinate of the cell. -/
  px : Bool
  /-- The parity of the second coordinate of the cell. -/
  py : Bool
  /-- The side whose kind matters. -/
  side : Side
  /-- The frame color required on the side, if any. -/
  st : Option Nat
  /-- The corner whose value is bounded. -/
  tgt : Fin 4
  /-- The corner from which the bound is taken. -/
  src : Fin 4
  /-- The bound on the difference. -/
  k : Int

/-- The two templates that keep the difference `h a - h b + o` in `[lo, hi]`. -/
def rangeTmpls (px py : Bool) (d : Side) (st : Option Nat) (a b : Fin 4) (o lo hi : Int) :
    List Tmpl :=
  [⟨px, py, d, st, a, b, hi - o⟩, ⟨px, py, d, st, b, a, o - lo⟩]

/-- The templates of a side: its color lies in `{0, 1}`, and it is `f` if the side is a
boundary edge with the frame color `f ∈ {0, 1}`. -/
def sideTmpls (R : Reader) (px py : Bool) (d : Side) : List Tmpl :=
  rangeTmpls px py d none (sideData R px py d).1 (sideData R px py d).2.1
      (sideData R px py d).2.2 0 1 ++
    rangeTmpls px py d (some 0) (sideData R px py d).1 (sideData R px py d).2.1
      (sideData R px py d).2.2 0 0 ++
    rangeTmpls px py d (some 1) (sideData R px py d).1 (sideData R px py d).2.1
      (sideData R px py d).2.2 1 1

/-- The templates of the extra conditions. -/
def exTmpls (ex : Bool → Bool → List (Fin 4 × Fin 4 × Int)) (px py : Bool) : List Tmpl :=
  (ex px py).map fun e => ⟨px, py, .north, none, e.1, e.2.1, e.2.2⟩

/-- The templates of a class of parities. -/
def classTmpls (R : Reader) (ex : Bool → Bool → List (Fin 4 × Fin 4 × Int)) (px py : Bool) :
    List Tmpl :=
  allSides.flatMap (sideTmpls R px py) ++ exTmpls ex px py

/-- All templates. -/
def tmpls (R : Reader) (ex : Bool → Bool → List (Fin 4 × Fin 4 × Int)) : List Tmpl :=
  [false, true].flatMap fun px => [false, true].flatMap fun py => classTmpls R ex px py

/-- The template applies to the cell `c`. -/
def Tmpl.Applies (t : Tmpl) (S : Cell → Prop) (frame : Cell → Side → Nat) (c : Cell) : Prop :=
  pb c.1 = t.px ∧ pb c.2 = t.py ∧
    ∀ f, t.st = some f → ¬ S (neighbor c t.side) ∧ frame c t.side = f

/-- All templates that apply to the cell `c` hold for `H`. -/
def TmplOK (R : Reader) (ex : Bool → Bool → List (Fin 4 × Fin 4 × Int)) (S : Cell → Prop)
    (frame : Cell → Side → Nat) (H : Point → Int) (c : Cell) : Prop :=
  ∀ t ∈ tmpls R ex, t.Applies S frame c → cval H c t.tgt - cval H c t.src ≤ t.k

/-- The frame has the colors `0` and `1` on the boundary edges of the cell `c`. -/
def FrameBin (S : Cell → Prop) (frame : Cell → Side → Nat) (c : Cell) : Prop :=
  ∀ d, ¬ S (neighbor c d) → frame c d ≤ 1

theorem mem_tmpls {t : Tmpl} : t ∈ tmpls R ex ↔ ∃ px py, t ∈ classTmpls R ex px py := by
  unfold tmpls
  constructor
  · intro h
    obtain ⟨px, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨py, -, h⟩ := List.mem_flatMap.mp h
    exact ⟨px, py, h⟩
  · rintro ⟨px, py, h⟩
    refine List.mem_flatMap.mpr ⟨px, by cases px <;> simp, List.mem_flatMap.mpr ⟨py, ?_, h⟩⟩
    cases py <;> simp

theorem mem_classTmpls_side {px py : Bool} {d : Side} {t : Tmpl} (h : t ∈ sideTmpls R px py d) :
    t ∈ tmpls R ex :=
  mem_tmpls.mpr ⟨px, py, List.mem_append_left _ (List.mem_flatMap.mpr ⟨d, mem_allSides d, h⟩)⟩

theorem scol_eq (H : Point → Int) (c : Cell) (d : Side) :
    scol R H c d = cval H c (sideData R (pb c.1) (pb c.2) d).1 -
      cval H c (sideData R (pb c.1) (pb c.2) d).2.1 + (sideData R (pb c.1) (pb c.2) d).2.2 :=
  rfl

/-- **The conditions at a cell as a system of differences.** For a frame with the colors `0`
and `1` on the boundary edges of the cell, the conditions at the cell hold exactly if all
templates that apply to it hold. -/
theorem tmplOK_iff {H : Point → Int} {c : Cell} (hbin : FrameBin S frame c) :
    TmplOK R ex S frame H c ↔ CellOK R ex S frame H c := by
  constructor
  · intro hok
    have hside : ∀ d (st : Option Nat) (lo hi : Int),
        (∀ f, st = some f → ¬ S (neighbor c d) ∧ frame c d = f) →
        (∀ t, t ∈ rangeTmpls (pb c.1) (pb c.2) d st (sideData R (pb c.1) (pb c.2) d).1
          (sideData R (pb c.1) (pb c.2) d).2.1 (sideData R (pb c.1) (pb c.2) d).2.2 lo hi →
          t ∈ sideTmpls R (pb c.1) (pb c.2) d) →
        lo ≤ scol R H c d ∧ scol R H c d ≤ hi := by
      intro d st lo hi hst hmem
      have h1 := hok _ (mem_classTmpls_side (hmem _ (List.mem_cons_self ..)))
        ⟨rfl, rfl, hst⟩
      have h2 := hok _ (mem_classTmpls_side (hmem _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..)))) ⟨rfl, rfl, hst⟩
      simp only at h1 h2
      rw [scol_eq]
      omega
    refine ⟨fun d => ?_, fun d hn => ?_, fun e he => ?_⟩
    · exact hside d none 0 1 (fun f hf => by cases hf) (fun t ht => by
        unfold sideTmpls
        exact List.mem_append_left _ (List.mem_append_left _ ht))
    · have hb := hbin d hn
      by_cases h0 : frame c d = 0
      · have := hside d (some 0) 0 0 (fun f hf => by cases hf; exact ⟨hn, h0⟩) (fun t ht => by
          unfold sideTmpls
          exact List.mem_append_left _ (List.mem_append_right _ ht))
        rw [h0]
        simp only [Int.natCast_zero]
        omega
      · have h1 : frame c d = 1 := by omega
        have := hside d (some 1) 1 1 (fun f hf => by cases hf; exact ⟨hn, h1⟩) (fun t ht => by
          unfold sideTmpls
          exact List.mem_append_right _ ht)
        rw [h1]
        simp only [Int.natCast_one]
        omega
    · have := hok ⟨pb c.1, pb c.2, .north, none, e.1, e.2.1, e.2.2⟩
        (mem_tmpls.mpr ⟨pb c.1, pb c.2, List.mem_append_right _
          (List.mem_map.mpr ⟨e, he, rfl⟩)⟩) ⟨rfl, rfl, fun f hf => by cases hf⟩
      exact this
  · intro hok t ht happ
    obtain ⟨hr, hf, he⟩ := hok
    obtain ⟨hpx, hpy, hst⟩ := happ
    obtain ⟨px, py, ht⟩ := mem_tmpls.mp ht
    unfold classTmpls at ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨d, -, ht⟩ := List.mem_flatMap.mp ht
      unfold sideTmpls rangeTmpls at ht
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      have hrd := hr d
      rw [scol_eq] at hrd
      rcases ht with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;>
        simp only at hpx hpy hst ⊢ <;> subst hpx hpy
      · omega
      · omega
      · obtain ⟨hn, h0⟩ := hst 0 rfl
        have := hf d hn
        rw [h0, scol_eq] at this
        simp only [Int.natCast_zero] at this
        omega
      · obtain ⟨hn, h0⟩ := hst 0 rfl
        have := hf d hn
        rw [h0, scol_eq] at this
        simp only [Int.natCast_zero] at this
        omega
      · obtain ⟨hn, h1⟩ := hst 1 rfl
        have := hf d hn
        rw [h1, scol_eq] at this
        simp only [Int.natCast_one] at this
        omega
      · obtain ⟨hn, h1⟩ := hst 1 rfl
        have := hf d hn
        rw [h1, scol_eq] at this
        simp only [Int.natCast_one] at this
        omega
    · obtain ⟨e, he', rfl⟩ := List.mem_map.mp ht
      simp only at hpx hpy ⊢
      subst hpx hpy
      exact he e he'

end Tiling.Wang4
