module

public import Tiling.Topo.Corner
import Lean.Elab.Tactic.Omega

/-!
# Rows of a set of cells

A *row* (or *interval*) of a set `S` of cells is a maximal nonempty set of horizontally
consecutive cells of `S`; it is described by a run `(y, x0, x1)`, the cells `(x, y)` with
`x0 ≤ x ≤ x1` (`Row`, `IsRowOf`). Two runs *overlap* if they lie in consecutive lines and a cell
of one lies directly above a cell of the other (`Overlap`); they *touch at a corner* if they lie
in consecutive lines, do not overlap, and a cell of one shares a corner with a cell of the
other (`TouchCorner`).

Every cell of a finite set lies in exactly one row (`exists_row`, `IsRowOf.eq_of_mem`), a finite
set has a list of its rows (`exists_rows_list`), and adjacent cells of `S` lie in the same row
or in overlapping rows (`IsRowOf.eq_or_overlap`). For a region, the corner lemma shows that no
two rows touch at a corner (`region_not_touchCorner`) and that two distinct rows with a common
corner point overlap (`region_overlap_of_corner`).

Columns are rows of the transposed set (`transpose`, `IsColumnOf`); the transposed set of a
region is a region (`isRegion_transpose`).
-/

@[expose] public section

namespace Tiling.Topo

open Tiling

/-- A horizontal run of cells: the cells `(x, y)` with `x0 ≤ x ≤ x1` in the line `y`. -/
structure Row where
  /-- The line of the run. -/
  y : Int
  /-- The first column of the run. -/
  x0 : Int
  /-- The last column of the run. -/
  x1 : Int
deriving DecidableEq, Repr

/-- The cell `c` belongs to the run `r`. -/
def Row.Mem (r : Row) (c : Cell) : Prop := c.2 = r.y ∧ r.x0 ≤ c.1 ∧ c.1 ≤ r.x1

/-- The point `p` is a corner of a cell of the run `r`. -/
def Row.Corner (r : Row) (p : Point) : Prop :=
  (p.2 = r.y ∨ p.2 = r.y + 1) ∧ r.x0 ≤ p.1 ∧ p.1 ≤ r.x1 + 1

/-- A row of the set `S` (also called an interval of `S`): a maximal nonempty set of
horizontally consecutive cells of `S`. -/
def IsRowOf (S : Cell → Prop) (r : Row) : Prop :=
  r.x0 ≤ r.x1 ∧ (∀ x, r.x0 ≤ x → x ≤ r.x1 → S (x, r.y)) ∧ ¬ S (r.x0 - 1, r.y) ∧
    ¬ S (r.x1 + 1, r.y)

/-- Two runs overlap: they lie in consecutive lines and a cell of one lies directly above a
cell of the other. -/
def Overlap (r s : Row) : Prop := (r.y + 1 = s.y ∨ s.y + 1 = r.y) ∧ r.x0 ≤ s.x1 ∧ s.x0 ≤ r.x1

/-- Two runs touch at a corner: they lie in consecutive lines and one begins in the column right
after the end of the other, so that they do not overlap but a cell of one shares a corner with a
cell of the other. -/
def TouchCorner (r s : Row) : Prop :=
  (r.y + 1 = s.y ∨ s.y + 1 = r.y) ∧ (s.x0 = r.x1 + 1 ∨ r.x0 = s.x1 + 1)

/-- Overlapping is a symmetric relation. -/
theorem Overlap.symm {r s : Row} (h : Overlap r s) : Overlap s r := by
  unfold Overlap at *; omega

/-- Touching at a corner is a symmetric relation. -/
theorem TouchCorner.symm {r s : Row} (h : TouchCorner r s) : TouchCorner s r := by
  unfold TouchCorner at *; omega

/-- Overlapping runs lie in different lines; in particular they are distinct. -/
theorem Overlap.ne {r s : Row} (h : Overlap r s) : r ≠ s := by
  rintro rfl; unfold Overlap at h; omega

section rows

variable {S : Cell → Prop}

/-- The cells of a row of `S` belong to `S`. -/
theorem IsRowOf.mem {r : Row} (hr : IsRowOf S r) {c : Cell} (hc : r.Mem c) : S c := by
  obtain ⟨cx, cy⟩ := c
  obtain ⟨h1, h2, h3⟩ := hc
  dsimp only at h1 h2 h3
  subst h1
  exact hr.2.1 cx h2 h3

/-- The cells of a row of `S` belong to `S`, with the membership spelled out. -/
theorem IsRowOf.mem' {r : Row} (hr : IsRowOf S r) {c : Cell} (h1 : c.2 = r.y) (h2 : r.x0 ≤ c.1)
    (h3 : c.1 ≤ r.x1) : S c := hr.mem ⟨h1, h2, h3⟩

/-- The cell next to the west end of a row of `S` does not belong to `S`. -/
theorem IsRowOf.not_mem_left {r : Row} (hr : IsRowOf S r) {c : Cell} (h1 : c.2 = r.y)
    (h2 : c.1 = r.x0 - 1) : ¬ S c := by
  obtain ⟨cx, cy⟩ := c
  dsimp only at h1 h2
  subst h1; subst h2
  exact hr.2.2.1

/-- The cell next to the east end of a row of `S` does not belong to `S`. -/
theorem IsRowOf.not_mem_right {r : Row} (hr : IsRowOf S r) {c : Cell} (h1 : c.2 = r.y)
    (h2 : c.1 = r.x1 + 1) : ¬ S c := by
  obtain ⟨cx, cy⟩ := c
  dsimp only at h1 h2
  subst h1; subst h2
  exact hr.2.2.2

/-- Two rows of `S` with a common cell are equal. -/
theorem IsRowOf.eq_of_mem {r s : Row} (hr : IsRowOf S r) (hs : IsRowOf S s) {c : Cell}
    (hcr : r.Mem c) (hcs : s.Mem c) : r = s := by
  obtain ⟨cx, cy⟩ := c
  obtain ⟨hr1, hr2, hr3⟩ := hcr
  obtain ⟨hs1, hs2, hs3⟩ := hcs
  dsimp only at hr1 hr2 hr3 hs1 hs2 hs3
  have hy : r.y = s.y := by omega
  have h0 : r.x0 = s.x0 := by
    apply Classical.byContradiction
    intro hne
    rcases Int.lt_or_gt_of_ne hne with h | h
    · exact hs.not_mem_left (c := (s.x0 - 1, s.y)) rfl rfl (hr.mem' (by dsimp only; omega)
        (by dsimp only; omega) (by dsimp only; omega))
    · exact hr.not_mem_left (c := (r.x0 - 1, r.y)) rfl rfl (hs.mem' (by dsimp only; omega)
        (by dsimp only; omega) (by dsimp only; omega))
  have h1 : r.x1 = s.x1 := by
    apply Classical.byContradiction
    intro hne
    rcases Int.lt_or_gt_of_ne hne with h | h
    · exact hr.not_mem_right (c := (r.x1 + 1, r.y)) rfl rfl (hs.mem' (by dsimp only; omega)
        (by dsimp only; omega) (by dsimp only; omega))
    · exact hs.not_mem_right (c := (s.x1 + 1, s.y)) rfl rfl (hr.mem' (by dsimp only; omega)
        (by dsimp only; omega) (by dsimp only; omega))
  cases r; cases s
  dsimp only at hy h0 h1
  subst hy; subst h0; subst h1
  rfl

/-- Distinct rows of `S` are disjoint. -/
theorem IsRowOf.not_mem_of_ne {r s : Row} (hr : IsRowOf S r) (hs : IsRowOf S s) (hrs : r ≠ s)
    {c : Cell} (hcr : r.Mem c) : ¬ s.Mem c := fun hcs => hrs (hr.eq_of_mem hs hcr hcs)

/-- Two distinct rows of `S` in the same line are separated by a gap of at least one cell. -/
theorem IsRowOf.sep {r s : Row} (hr : IsRowOf S r) (hs : IsRowOf S s) (hrs : r ≠ s)
    (hy : r.y = s.y) : r.x1 + 1 < s.x0 ∨ s.x1 + 1 < r.x0 := by
  apply Classical.byContradiction
  intro hn
  have hr0 := hr.1
  have hs0 := hs.1
  -- the runs meet or are adjacent; in both cases they share a cell or contradict maximality
  by_cases h1 : r.x1 + 1 = s.x0
  · exact hr.not_mem_right (c := (r.x1 + 1, r.y)) rfl rfl (hs.mem' (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega))
  · by_cases h2 : s.x1 + 1 = r.x0
    · exact hs.not_mem_right (c := (s.x1 + 1, s.y)) rfl rfl (hr.mem' (by dsimp only; omega)
        (by dsimp only; omega) (by dsimp only; omega))
    · -- a common cell
      have hc : r.Mem (max r.x0 s.x0, r.y) := ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
      have hc' : s.Mem (max r.x0 s.x0, r.y) := ⟨by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega⟩
      exact hrs (hr.eq_of_mem hs hc hc')

/-- Adjacent cells of `S` lie in the same row or in overlapping rows. -/
theorem IsRowOf.eq_or_overlap {r s : Row} (hr : IsRowOf S r) (hs : IsRowOf S s) {c d : Cell}
    (hc : r.Mem c) (hd : s.Mem d) (adj : Adjacent c d) : r = s ∨ Overlap r s := by
  obtain ⟨cx, cy⟩ := c
  obtain ⟨dx, dy⟩ := d
  obtain ⟨hc1, hc2, hc3⟩ := hc
  obtain ⟨hd1, hd2, hd3⟩ := hd
  unfold Adjacent at adj
  dsimp only at hc1 hc2 hc3 hd1 hd2 hd3 adj
  rcases adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right; unfold Overlap; omega
  · left
    -- `d` is in the line of `r`, next to `c`; by maximality it belongs to `r`
    have hdr : r.Mem (dx, dy) := by
      refine ⟨by dsimp only; omega, ?_, ?_⟩
      · dsimp only
        apply Classical.byContradiction
        intro hlt
        exact hr.not_mem_left (c := (dx, dy)) (by dsimp only; omega) (by dsimp only; omega)
          (hs.mem ⟨hd1, hd2, hd3⟩)
      · dsimp only
        apply Classical.byContradiction
        intro hlt
        exact hr.not_mem_right (c := (dx, dy)) (by dsimp only; omega) (by dsimp only; omega)
          (hs.mem ⟨hd1, hd2, hd3⟩)
    exact hr.eq_of_mem hs hdr ⟨hd1, hd2, hd3⟩

/-- A predicate that holds at `0` and fails at `N` holds at some `k` and fails at `k + 1`. -/
theorem exists_last (P : Nat → Prop) (h0 : P 0) (N : Nat) (hN : ¬ P N) :
    ∃ k, P k ∧ ¬ P (k + 1) := by
  induction N with
  | zero => exact absurd h0 hN
  | succ n ih =>
    by_cases hn : P n
    · exact ⟨n, hn, hN⟩
    · exact ih hn

/-- **Every cell of a finite set lies in a row of the set.** -/
theorem exists_row (hfin : ∃ cells : List Cell, ∀ c, S c → c ∈ cells) {c : Cell} (hc : S c) :
    ∃ r, IsRowOf S r ∧ r.Mem c := by
  obtain ⟨cells, hcells⟩ := hfin
  obtain ⟨M, hM⟩ := exists_bound cells
  have hbd : ∀ d, S d → -M < d.1 ∧ d.1 < M := fun d hd => ⟨(hM d (hcells d hd)).1,
    (hM d (hcells d hd)).2.1⟩
  -- extend to the west
  obtain ⟨k, hk, hk'⟩ := exists_last (fun i => ∀ j : Nat, j ≤ i → S (c.1 - j, c.2))
    (fun j hj => by
      have : j = 0 := by omega
      subst this; simpa using hc)
    (c.1 + M).toNat (by
      intro h
      have := hbd _ (h (c.1 + M).toNat (Nat.le_refl _))
      dsimp only at this
      have := hbd c hc
      omega)
  -- extend to the east
  obtain ⟨k', hk2, hk2'⟩ := exists_last (fun i => ∀ j : Nat, j ≤ i → S (c.1 + j, c.2))
    (fun j hj => by
      have : j = 0 := by omega
      subst this; simpa using hc)
    (M - c.1).toNat (by
      intro h
      have := hbd _ (h (M - c.1).toNat (Nat.le_refl _))
      dsimp only at this
      have := hbd c hc
      omega)
  refine ⟨⟨c.2, c.1 - k, c.1 + k'⟩, ⟨by dsimp only; omega, ?_, ?_, ?_⟩,
    ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩⟩
  · intro x h1 h2
    dsimp only at h1 h2 ⊢
    by_cases hx : x ≤ c.1
    · have := hk (c.1 - x).toNat (by omega)
      have e : c.1 - ((c.1 - x).toNat : Int) = x := by omega
      rw [e] at this; exact this
    · have := hk2 (x - c.1).toNat (by omega)
      have e : c.1 + ((x - c.1).toNat : Int) = x := by omega
      rw [e] at this; exact this
  · dsimp only
    intro hs
    apply hk'
    intro j hj
    by_cases hjk : j ≤ k
    · exact hk j hjk
    · have : j = k + 1 := by omega
      subst this
      have e : c.1 - ((k + 1 : Nat) : Int) = c.1 - k - 1 := by omega
      rw [e]; exact hs
  · dsimp only
    intro hs
    apply hk2'
    intro j hj
    by_cases hjk : j ≤ k'
    · exact hk2 j hjk
    · have : j = k' + 1 := by omega
      subst this
      have e : c.1 + ((k' + 1 : Nat) : Int) = c.1 + k' + 1 := by omega
      rw [e]; exact hs

/-- **The rows of a finite set form a finite list.** -/
theorem exists_rows_list (hfin : ∃ cells : List Cell, ∀ c, S c → c ∈ cells) :
    ∃ rows : List Row, rows.Nodup ∧ ∀ r, r ∈ rows ↔ IsRowOf S r := by
  classical
  obtain ⟨cells, hcells⟩ := hfin
  have key : ∀ l : List Cell, ∃ rows : List Row, rows.Nodup ∧
      ∀ r, r ∈ rows ↔ (IsRowOf S r ∧ ∃ c ∈ l, r.Mem c) := by
    intro l
    induction l with
    | nil => exact ⟨[], List.nodup_nil, by simp⟩
    | cons c l ih =>
      obtain ⟨rows, hnd, hmem⟩ := ih
      by_cases hc : S c
      · obtain ⟨rc, hrc, hcrc⟩ := exists_row ⟨cells, hcells⟩ hc
        by_cases hin : rc ∈ rows
        · refine ⟨rows, hnd, fun r => ?_⟩
          rw [hmem]
          constructor
          · rintro ⟨h1, d, hd, h2⟩; exact ⟨h1, d, List.mem_cons_of_mem _ hd, h2⟩
          · rintro ⟨h1, d, hd, h2⟩
            rcases List.mem_cons.mp hd with rfl | hd
            · have := h1.eq_of_mem hrc h2 hcrc
              subst this
              exact (hmem _).mp hin
            · exact ⟨h1, d, hd, h2⟩
        · refine ⟨rc :: rows, List.nodup_cons.mpr ⟨hin, hnd⟩, fun r => ?_⟩
          rw [List.mem_cons, hmem]
          constructor
          · rintro (rfl | ⟨h1, d, hd, h2⟩)
            · exact ⟨hrc, c, List.mem_cons_self .., hcrc⟩
            · exact ⟨h1, d, List.mem_cons_of_mem _ hd, h2⟩
          · rintro ⟨h1, d, hd, h2⟩
            rcases List.mem_cons.mp hd with rfl | hd
            · exact Or.inl (h1.eq_of_mem hrc h2 hcrc)
            · exact Or.inr ⟨h1, d, hd, h2⟩
      · refine ⟨rows, hnd, fun r => ?_⟩
        rw [hmem]
        constructor
        · rintro ⟨h1, d, hd, h2⟩; exact ⟨h1, d, List.mem_cons_of_mem _ hd, h2⟩
        · rintro ⟨h1, d, hd, h2⟩
          rcases List.mem_cons.mp hd with rfl | hd
          · exact absurd (h1.mem h2) hc
          · exact ⟨h1, d, hd, h2⟩
  obtain ⟨rows, hnd, hmem⟩ := key cells
  refine ⟨rows, hnd, fun r => ?_⟩
  rw [hmem]
  constructor
  · exact fun h => h.1
  · intro hr
    have hm : r.Mem (r.x0, r.y) := ⟨rfl, Int.le_refl _, hr.1⟩
    exact ⟨hr, _, hcells _ (hr.mem hm), hm⟩

/-- The cells of a row are joined within the row. -/
theorem Row.joined (r : Row) {c d : Cell} (hc : r.Mem c) (hd : r.Mem d) : Joined r.Mem c d := by
  obtain ⟨cx, cy⟩ := c
  obtain ⟨dx, dy⟩ := d
  obtain ⟨hc1, hc2, hc3⟩ := hc
  obtain ⟨hd1, hd2, hd3⟩ := hd
  dsimp only at hc1 hc2 hc3 hd1 hd2 hd3
  subst hc1; subst hd1
  exact joined_row r.Mem r.y cx dx
    (fun x h1 h2 => ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩)

end rows

/-! ## Rows of a region -/

section region

variable {R : Cell → Prop} (hR : IsRegion R)
include hR

/-- Two rows of a region in consecutive lines whose ranges of corners meet overlap. -/
theorem region_overlap_of_lines {r s : Row} (hr : IsRowOf R r) (hs : IsRowOf R s)
    (hy : s.y = r.y + 1) (h1 : s.x0 ≤ r.x1 + 1) (h2 : r.x0 ≤ s.x1 + 1) : Overlap r s := by
  have hr0 := hr.1
  have hs0 := hs.1
  refine ⟨Or.inl hy.symm, ?_, ?_⟩
  · apply Classical.byContradiction
    intro hlt
    -- the runs touch at the corner `(r.x0, r.y + 1)`: an antidiagonal pair
    exact region_no_antidiagonal hR (r.x0 - 1) r.y
      ⟨hr.mem' (by dsimp only) (by dsimp only; omega) (by dsimp only; have := hr.1; omega),
       hs.mem' (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega),
       hr.not_mem_left (by dsimp only) (by dsimp only),
       hs.not_mem_right (by dsimp only; omega) (by dsimp only; omega)⟩
  · apply Classical.byContradiction
    intro hlt
    -- the runs touch at the corner `(r.x1 + 1, r.y + 1)`: a diagonal pair
    exact region_no_diagonal hR r.x1 r.y
      ⟨hr.mem' (by dsimp only) (by dsimp only; have := hr.1; omega) (by dsimp only; omega),
       hs.mem' (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; have := hs.1; omega),
       hr.not_mem_right (by dsimp only) (by dsimp only),
       hs.not_mem_left (by dsimp only; omega) (by dsimp only; omega)⟩

/-- **No two rows of a region touch at a corner.** -/
theorem region_not_touchCorner {r s : Row} (hr : IsRowOf R r) (hs : IsRowOf R s) :
    ¬ TouchCorner r s := by
  intro h
  have hr0 := hr.1
  have hs0 := hs.1
  rcases h with ⟨hy | hy, hx⟩
  · have := region_overlap_of_lines hR hr hs hy.symm (by omega) (by omega)
    unfold Overlap at this; omega
  · have := region_overlap_of_lines hR hs hr hy.symm (by omega) (by omega)
    unfold Overlap at this; omega

/-- **Two distinct rows of a region with a common corner point overlap.** -/
theorem region_overlap_of_corner {r s : Row} (hr : IsRowOf R r) (hs : IsRowOf R s) (hrs : r ≠ s)
    {p : Point} (hpr : r.Corner p) (hps : s.Corner p) : Overlap r s := by
  obtain ⟨hpr1, hpr2, hpr3⟩ := hpr
  obtain ⟨hps1, hps2, hps3⟩ := hps
  by_cases hy : r.y = s.y
  · exfalso
    have := hr.sep hs hrs hy
    omega
  · by_cases hy1 : s.y = r.y + 1
    · exact region_overlap_of_lines hR hr hs hy1 (by omega) (by omega)
    · by_cases hy2 : r.y = s.y + 1
      · exact (region_overlap_of_lines hR hs hr hy2 (by omega) (by omega)).symm
      · exfalso; omega

end region

/-! ## Columns -/

/-- The transposed set, obtained by the reflection `(x, y) ↦ (y, x)`. -/
def transpose (S : Cell → Prop) : Cell → Prop := fun c => S (c.2, c.1)

/-- A column of the set `S`: a row of the transposed set. The column described by the run `r`
consists of the cells `(r.y, t)` with `r.x0 ≤ t ≤ r.x1`. -/
def IsColumnOf (S : Cell → Prop) (r : Row) : Prop := IsRowOf (transpose S) r

/-- The reflection `(x, y) ↦ (y, x)` preserves adjacency. -/
theorem adjacent_swap {c d : Cell} (h : Adjacent c d) : Adjacent (c.2, c.1) (d.2, d.1) := by
  unfold Adjacent at *; dsimp only; omega

/-- The reflection `(x, y) ↦ (y, x)` maps paths of a set to paths of the transposed set. -/
theorem joined_transpose {S : Cell → Prop} {a b : Cell} (h : Joined S a b) :
    Joined (transpose S) (a.2, a.1) (b.2, b.1) := by
  induction h with
  | refl => exact .refl _
  | @step d e _ adj mem ih => exact .step ih (adjacent_swap adj) mem

/-- **The transposed set of a region is a region.** -/
theorem isRegion_transpose {S : Cell → Prop} (h : IsRegion S) : IsRegion (transpose S) := by
  obtain ⟨⟨c, hc⟩, ⟨cells, hcells⟩, hconn, hcompl⟩ := h
  refine ⟨⟨(c.2, c.1), hc⟩, ⟨cells.map (fun c => (c.2, c.1)), fun d hd => ?_⟩, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨(d.2, d.1), hcells _ hd, rfl⟩
  · intro a b ha hb
    have := joined_transpose (hconn _ _ ha hb)
    exact this
  · intro a b ha hb
    have := joined_transpose (hcompl _ _ ha hb)
    exact this

end Tiling.Topo
