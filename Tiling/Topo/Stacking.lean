module

public import Tiling.Topo.Tree
import Lean.Elab.Tactic.Omega

/-!
# Stacking intervals

A finite set of cells in which no two rows (intervals) touch at a corner and whose rows form a
tree under the overlap relation is a region (`isRegion_of_stacking`). Together with the tree of
rows of a region this characterizes regions by their rows (`isRegion_iff_stacking`). For a set
that is given as a list of runs there is a version in terms of the list alone
(`isRegion_cover`).

The proof adds the rows one at a time in a tree order. The set stays connected because every
new row overlaps an earlier row. For the complement, consider the ring of cells around the new
row `I`: the cells outside `I` that share a side or a corner with a cell of `I`. The ring cells
that belong to the earlier rows all lie in the parent of `I`, on one side of `I`, and they are
consecutive; the remaining ring cells form a chain in which consecutive cells are adjacent.
A path outside the earlier rows that passes through `I` enters and leaves `I` at cells of this
chain and is rerouted along it (`connected_diff_run`).
-/

@[expose] public section

namespace Tiling.Topo

open Tiling

/-- Any two cells of the grid are joined. -/
theorem connected_univ : Connected (fun _ : Cell => True) := by
  intro c d _ _
  have h1 := joined_row (fun _ => True) c.2 c.1 d.1 (fun _ _ _ => trivial)
  have h2 := joined_col (fun _ => True) d.1 c.2 d.2 (fun _ _ _ => trivial)
  exact h1.trans h2

/-- **Removing a run with a free ring.** Let `T` be a connected set of cells and `r` a run.
Suppose that `T` contains the two cells next to the ends of `r`, all cells of the ring around
`r` in the line `v` on one side of `r`, and the cells of the ring in the line `u` on the other
side except those in the columns from `j0` to `j1`. Then `T` without `r` is connected. -/
theorem connected_diff_run {T : Cell → Prop} (hT : Connected T) (r : Row) (hr : r.x0 ≤ r.x1)
    (u v : Int) (hu : u = r.y + 1 ∨ u + 1 = r.y) (hv : u + v = 2 * r.y) (j0 j1 : Int)
    (hw : T (r.x0 - 1, r.y)) (he : T (r.x1 + 1, r.y))
    (hfar : ∀ x, r.x0 - 1 ≤ x → x ≤ r.x1 + 1 → T (x, v))
    (hnear : ∀ x, r.x0 - 1 ≤ x → x ≤ r.x1 + 1 → (T (x, u) ↔ (x < j0 ∨ j1 < x))) :
    Connected (fun c => T c ∧ ¬ r.Mem c) := by
  -- the base cell of the chain
  have ho : T (r.x0 - 1, v) ∧ ¬ r.Mem (r.x0 - 1, v) :=
    ⟨hfar _ (by omega) (by omega), fun h => by unfold Row.Mem at h; dsimp only at h; omega⟩
  -- the side of the ring that is free
  have hfar' : ∀ x, r.x0 - 1 ≤ x → x ≤ r.x1 + 1 →
      Joined (fun c => T c ∧ ¬ r.Mem c) (r.x0 - 1, v) (x, v) := by
    intro x h1 h2
    apply joined_row
    intro x' h3 h4
    exact ⟨hfar x' (by omega) (by omega), fun h => by unfold Row.Mem at h; dsimp only at h; omega⟩
  -- the two cells next to the ends of the run
  have hwest : Joined (fun c => T c ∧ ¬ r.Mem c) (r.x0 - 1, v) (r.x0 - 1, r.y) :=
    Joined.single (by unfold Adjacent; dsimp only; omega)
      ⟨hw, fun h => by unfold Row.Mem at h; dsimp only at h; omega⟩
  have heast : Joined (fun c => T c ∧ ¬ r.Mem c) (r.x0 - 1, v) (r.x1 + 1, r.y) :=
    (hfar' (r.x1 + 1) (by omega) (by omega)).trans
      (Joined.single (by unfold Adjacent; dsimp only; omega)
        ⟨he, fun h => by unfold Row.Mem at h; dsimp only at h; omega⟩)
  -- the two free parts of the other side
  have hnear' : ∀ x, r.x0 - 1 ≤ x → x ≤ r.x1 + 1 → (x < j0 ∨ j1 < x) →
      Joined (fun c => T c ∧ ¬ r.Mem c) (r.x0 - 1, v) (x, u) := by
    intro x h1 h2 h3
    rcases h3 with h3 | h3
    · have s1 : Joined (fun c => T c ∧ ¬ r.Mem c) (r.x0 - 1, r.y) (r.x0 - 1, u) :=
        Joined.single (by unfold Adjacent; dsimp only; omega)
          ⟨(hnear _ (by omega) (by omega)).mpr (Or.inl (by omega)),
            fun h => by unfold Row.Mem at h; dsimp only at h; omega⟩
      have s2 : Joined (fun c => T c ∧ ¬ r.Mem c) (r.x0 - 1, u) (x, u) := by
        apply joined_row
        intro x' h4 h5
        exact ⟨(hnear x' (by omega) (by omega)).mpr (Or.inl (by omega)),
          fun h => by unfold Row.Mem at h; dsimp only at h; omega⟩
      exact (hwest.trans s1).trans s2
    · have s1 : Joined (fun c => T c ∧ ¬ r.Mem c) (r.x1 + 1, r.y) (r.x1 + 1, u) :=
        Joined.single (by unfold Adjacent; dsimp only; omega)
          ⟨(hnear _ (by omega) (by omega)).mpr (Or.inr (by omega)),
            fun h => by unfold Row.Mem at h; dsimp only at h; omega⟩
      have s2 : Joined (fun c => T c ∧ ¬ r.Mem c) (r.x1 + 1, u) (x, u) := by
        apply joined_row
        intro x' h4 h5
        exact ⟨(hnear x' (by omega) (by omega)).mpr (Or.inr (by omega)),
          fun h => by unfold Row.Mem at h; dsimp only at h; omega⟩
      exact (heast.trans s1).trans s2
  -- every cell of `T` next to the run is joined to the base cell
  have hring : ∀ d e, T d → ¬ r.Mem d → r.Mem e → Adjacent d e →
      Joined (fun c => T c ∧ ¬ r.Mem c) (r.x0 - 1, v) d := by
    intro d e hd hdr her hadj
    obtain ⟨dx, dy⟩ := d
    obtain ⟨ex, ey⟩ := e
    unfold Row.Mem at hdr her
    unfold Adjacent at hadj
    dsimp only at hdr her hadj
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hdu : dy = u
      · rw [hdu] at hd ⊢
        exact hnear' dx (by omega) (by omega) ((hnear dx (by omega) (by omega)).mp hd)
      · have hdv : dy = v := by omega
        rw [hdv]
        exact hfar' dx (by omega) (by omega)
    · have hdy : dy = r.y := by omega
      by_cases hdw : dx = r.x0 - 1
      · rw [hdw, hdy]; exact hwest
      · have hde : dx = r.x1 + 1 := by omega
        rw [hde, hdy]; exact heast
  -- reroute a path of `T` along the chain
  intro c c' hc hc'
  have key : ∀ d, Joined T c d →
      ((T d ∧ ¬ r.Mem d) → Joined (fun c => T c ∧ ¬ r.Mem c) c d) ∧
      (r.Mem d → Joined (fun c => T c ∧ ¬ r.Mem c) c (r.x0 - 1, v)) := by
    intro d hd
    induction hd with
    | refl => exact ⟨fun _ => .refl _, fun h => absurd h hc.2⟩
    | @step d e path adj mem ih =>
      have hTd : T d := path.mem hc.1
      constructor
      · intro he'
        by_cases hdr : r.Mem d
        · exact (ih.2 hdr).trans (hring e d he'.1 he'.2 hdr adj.symm)
        · exact .step (ih.1 ⟨hTd, hdr⟩) adj he'
      · intro her
        by_cases hdr : r.Mem d
        · exact ih.2 hdr
        · exact (ih.1 ⟨hTd, hdr⟩).trans ((hring d e hTd hdr her adj).symm ho)
  exact (key c' (hT c c' hc.1 hc'.1)).1 hc'

/-- **The complement of stacked rows is connected.** If the rows of a tree order are rows of a
set `S` and no two of them touch at a corner, the complement of their union is connected. -/
theorem TreeOrder.connected_compl {S : Cell → Prop} {l : List Row} (h : TreeOrder l)
    (hrows : ∀ r, r ∈ l → IsRowOf S r) (htouch : ∀ r s, r ∈ l → s ∈ l → ¬ TouchCorner r s) :
    Connected (fun c => ¬ cover l c) := by
  induction h with
  | single r =>
    have hr := (hrows r (List.mem_singleton.mpr rfl)).1
    have := connected_diff_run connected_univ r hr (r.y + 1) (r.y - 1) (Or.inl rfl) (by omega)
      1 0 trivial trivial (fun _ _ _ => trivial)
      (fun x _ _ => ⟨fun _ => by omega, fun _ => trivial⟩)
    refine connected_congr (fun c => ?_) this
    rw [cover_singleton]
    exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  | @snoc l r p h hp hov huniq ih =>
    have hrows' : ∀ s, s ∈ l → IsRowOf S s := fun s hs => hrows s (List.mem_append_left _ hs)
    have hrl : r ∈ l ++ [r] := List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have hr := hrows r hrl
    have hr0 := hr.1
    have ih' := ih hrows'
      (fun a b ha hb => htouch a b (List.mem_append_left _ ha) (List.mem_append_left _ hb))
    obtain ⟨hy, hx1, hx2⟩ := hov
    -- an earlier row with a cell in the ring above or below `r` is the parent of `r`
    have hpar : ∀ s, s ∈ l → ∀ x w, r.x0 - 1 ≤ x → x ≤ r.x1 + 1 →
        (w = r.y + 1 ∨ w + 1 = r.y) → s.Mem (x, w) → s = p := by
      intro s hs x w h1 h2 hw hm
      obtain ⟨hm1, hm2, hm3⟩ := hm
      dsimp only at hm1 hm2 hm3
      apply huniq s hs
      have hnt := htouch r s hrl (List.mem_append_left _ hs)
      unfold TouchCorner at hnt
      unfold Overlap
      omega
    have hw : ¬ cover l (r.x0 - 1, r.y) := by
      rintro ⟨s, hs, hm⟩
      exact hr.2.2.1 ((hrows' s hs).mem hm)
    have he : ¬ cover l (r.x1 + 1, r.y) := by
      rintro ⟨s, hs, hm⟩
      exact hr.2.2.2 ((hrows' s hs).mem hm)
    refine connected_congr (fun c => ?_) (connected_diff_run ih' r hr0 p.y (2 * r.y - p.y)
      (by omega) (by omega) p.x0 p.x1 hw he ?_ ?_)
    · rw [cover_append]
      exact ⟨fun h h' => h'.elim h.1 h.2,
        fun h => ⟨fun h' => h (Or.inl h'), fun h' => h (Or.inr h')⟩⟩
    · rintro x h1 h2 ⟨s, hs, hm⟩
      have hsp := hpar s hs x _ h1 h2 (by omega) hm
      rw [hsp] at hm
      unfold Row.Mem at hm
      dsimp only at hm
      omega
    · intro x h1 h2
      constructor
      · intro hnc
        apply Classical.byContradiction
        intro hx
        exact hnc ⟨p, hp, rfl, by dsimp only; omega, by dsimp only; omega⟩
      · rintro hx ⟨s, hs, hm⟩
        have hsp := hpar s hs x _ h1 h2 (by omega) hm
        rw [hsp] at hm
        unfold Row.Mem at hm
        dsimp only at hm
        omega

/-- **Stacking intervals.** Let `S` be a finite set of cells. Suppose that no two rows of `S`
touch at a corner and that the rows of `S` form a tree under the overlap relation: they can be
listed without repetition so that every row other than the first overlaps exactly one earlier
row. Then `S` is a region. (A tree order has at least one row, so `S` is nonempty.) -/
theorem isRegion_of_stacking {S : Cell → Prop}
    (hfin : ∃ cells : List Cell, ∀ c, S c → c ∈ cells)
    (htouch : ∀ r s, IsRowOf S r → IsRowOf S s → ¬ TouchCorner r s) {rows : List Row}
    (hrows : IsRowOrder S rows) : IsRegion S := by
  have hcov := hrows.cover_iff hfin
  obtain ⟨hnd, hmem, htree⟩ := hrows
  refine ⟨?_, hfin, ?_, ?_⟩
  · obtain ⟨r, l', hl⟩ := List.exists_cons_of_ne_nil htree.ne_nil
    have hr : IsRowOf S r := (hmem r).mp (by rw [hl]; exact List.mem_cons_self ..)
    exact ⟨(r.x0, r.y), hr.mem ⟨rfl, Int.le_refl _, hr.1⟩⟩
  · exact connected_congr hcov
      (htree.chainOrder.connected (fun r hr => ((hmem r).mp hr).1))
  · exact connected_congr (fun c => not_congr (hcov c))
      (htree.connected_compl (fun r hr => (hmem r).mp hr)
        (fun r s hr hs => htouch r s ((hmem r).mp hr) ((hmem s).mp hs)))

/-- **Regions by their rows.** A set of cells is a region if and only if it is finite, no two
of its rows touch at a corner, and its rows form a tree under the overlap relation. -/
theorem isRegion_iff_stacking {S : Cell → Prop} :
    IsRegion S ↔ (∃ cells : List Cell, ∀ c, S c → c ∈ cells) ∧
      (∀ r s, IsRowOf S r → IsRowOf S s → ¬ TouchCorner r s) ∧ ∃ rows, IsRowOrder S rows := by
  constructor
  · intro hS
    exact ⟨hS.2.1, fun r s hr hs => region_not_touchCorner hS hr hs, exists_rowOrder' hS⟩
  · rintro ⟨hfin, htouch, rows, hrows⟩
    exact isRegion_of_stacking hfin htouch hrows

/-! ## Sets given by a list of runs -/

/-- The cells of a list of runs are finitely many. -/
theorem cover_finite (l : List Row) : ∃ cells : List Cell, ∀ c, cover l c → c ∈ cells := by
  induction l with
  | nil => exact ⟨[], fun c ⟨r, hr, _⟩ => by simp at hr⟩
  | cons r l ih =>
    obtain ⟨cells, hcells⟩ := ih
    refine ⟨(List.range (r.x1 + 1 - r.x0).toNat).map (fun i : Nat => (r.x0 + (i : Int), r.y)) ++
      cells, ?_⟩
    rintro c ⟨s, hs, hc⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · apply List.mem_append_left
      obtain ⟨h1, h2, h3⟩ := hc
      refine List.mem_map.mpr ⟨(c.1 - s.x0).toNat, List.mem_range.mpr (by omega), ?_⟩
      have e : s.x0 + ((c.1 - s.x0).toNat : Int) = c.1 := by omega
      rw [e, ← h1]
    · exact List.mem_append_right _ (hcells c ⟨s, hs, hc⟩)

/-- **The rows of a union of runs.** If the runs of a list are nonempty and any two distinct
runs in the same line are separated by at least one cell, the rows of their union are exactly
the runs of the list. -/
theorem isRowOf_cover {l : List Row} (hne : ∀ r, r ∈ l → r.x0 ≤ r.x1)
    (hsep : ∀ r s, r ∈ l → s ∈ l → r ≠ s → r.y = s.y → r.x1 + 1 < s.x0 ∨ s.x1 + 1 < r.x0)
    (r : Row) : IsRowOf (cover l) r ↔ r ∈ l := by
  have hmem : ∀ r, r ∈ l → IsRowOf (cover l) r := by
    intro r hr
    have hr0 := hne r hr
    refine ⟨hr0, fun x h1 h2 => ⟨r, hr, rfl, h1, h2⟩, ?_, ?_⟩
    · rintro ⟨s, hs, hm1, hm2, hm3⟩
      dsimp only at hm1 hm2 hm3
      have hs0 := hne s hs
      by_cases hrs : r = s
      · rw [hrs] at hm2; omega
      · have := hsep r s hr hs hrs hm1
        omega
    · rintro ⟨s, hs, hm1, hm2, hm3⟩
      dsimp only at hm1 hm2 hm3
      have hs0 := hne s hs
      by_cases hrs : r = s
      · rw [hrs] at hm3; omega
      · have := hsep r s hr hs hrs hm1
        omega
  constructor
  · intro hr
    have hc : r.Mem (r.x0, r.y) := ⟨rfl, Int.le_refl _, hr.1⟩
    obtain ⟨s, hs, hcs⟩ := hr.mem hc
    rw [hr.eq_of_mem (hmem s hs) hc hcs]
    exact hs
  · exact hmem r

/-- **Stacking intervals, for a list of runs.** Let `l` be a list of nonempty runs without
repetition in which two distinct runs in the same line are separated by at least one cell, no
two runs touch at a corner, and every run other than the first overlaps exactly one earlier
run. Then the union of the runs is a region. -/
theorem isRegion_cover {l : List Row} (hnd : l.Nodup) (hne : ∀ r, r ∈ l → r.x0 ≤ r.x1)
    (hsep : ∀ r s, r ∈ l → s ∈ l → r ≠ s → r.y = s.y → r.x1 + 1 < s.x0 ∨ s.x1 + 1 < r.x0)
    (htouch : ∀ r s, r ∈ l → s ∈ l → ¬ TouchCorner r s) (htree : TreeOrder l) :
    IsRegion (cover l) := by
  have hrow := isRowOf_cover hne hsep
  exact isRegion_of_stacking (cover_finite l)
    (fun r s hr hs => htouch r s ((hrow r).mp hr) ((hrow s).mp hs))
    ⟨hnd, fun r => (hrow r).symm, htree⟩

/-- **Prefixes of a tree order of the rows of a region are regions.** If the rows of a region
are listed in a tree order, the union of the first `n ≥ 1` rows is a region whose rows are
these `n` rows, in a tree order. Thus a region is built up row by row through regions, and
statements about regions can be proved by removing a last row, which is a leaf of the tree. -/
theorem IsRowOrder.take {R : Cell → Prop} (hR : IsRegion R) {rows : List Row}
    (h : IsRowOrder R rows) {n : Nat} (hn : 0 < n) :
    IsRegion (cover (rows.take n)) ∧ IsRowOrder (cover (rows.take n)) (rows.take n) := by
  obtain ⟨hnd, hmem, htree⟩ := h
  have hsub : ∀ r, r ∈ rows.take n → IsRowOf R r :=
    fun r hr => (hmem r).mp (List.mem_of_mem_take hr)
  have hnd' : (rows.take n).Nodup := List.Nodup.sublist (List.take_sublist n rows) hnd
  have hne : ∀ r, r ∈ rows.take n → r.x0 ≤ r.x1 := fun r hr => (hsub r hr).1
  have hsep : ∀ r s, r ∈ rows.take n → s ∈ rows.take n → r ≠ s → r.y = s.y →
      r.x1 + 1 < s.x0 ∨ s.x1 + 1 < r.x0 :=
    fun r s hr hs hrs hy => (hsub r hr).sep (hsub s hs) hrs hy
  have htouch : ∀ r s, r ∈ rows.take n → s ∈ rows.take n → ¬ TouchCorner r s :=
    fun r s hr hs => region_not_touchCorner hR (hsub r hr) (hsub s hs)
  have ht := htree.take hn
  exact ⟨isRegion_cover hnd' hne hsep htouch ht, hnd',
    fun r => (isRowOf_cover hne hsep r).symm, ht⟩

end Tiling.Topo
