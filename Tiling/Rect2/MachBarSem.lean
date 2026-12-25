module

public import Tiling.Rect2.MachPair
import Lean.Elab.Tactic.Omega

/-!
# A bar and a second rectangle: the rounds of the machine

The machine for the bar `m × 1` and the slab `r × s` (`m, s ≥ 2`, `r ≥ 1`, `gcd(m, r) = 1`)
works in rounds on a finite set `D` with a connected complement. A round

* removes the row of the least short cell (`IsLeastShort`), if `D` has a short row
  (`short_facts`);
* otherwise takes the component `C` of the least cell `c₀` of `D` (`IsLeastCell`), walks along
  the boundary of `C` from the point `c₀` with a canonical choice of the next point (`cnext`,
  `bwalk`), computes the labels along the walk (`blab`), takes the least time `i ≤ N` at which
  the label has the greatest length (`IsTop`), and removes the tile selected at the point of
  the walk at that time; it rejects if this tile is not defined or does not lie in `C`.

For a region the walk visits every boundary point before the time `N`, if `N` bounds the number
of points (`bwalk_visits`). Labels that are read along the walk are boundary labels
(`blabels_of_visits`), and at the chosen time the label has the greatest length among them.
Hence the selected tile exists, lies in `C`, and the rest has a tiling, whenever `D` has a
tiling; and the complement of the rest is connected (`sel_facts`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-! ## Removing a part that touches the complement -/

/-- Removing a connected set with a cell next to the complement keeps the complement
connected. -/
theorem connected_compl_diff {D R : Cell → Prop} (hcc : Connected (fun c => ¬ D c))
    (hR : Connected R) {c c' : Cell} (hc : R c) (hc' : ¬ D c') (hadj : Adjacent c c') :
    Connected (fun x => ¬ (D x ∧ ¬ R x)) := by
  have h := connected_union hcc hR hc' hc hadj.symm
  intro a b ha hb
  have hor : ∀ x, ¬ (D x ∧ ¬ R x) → (¬ D x ∨ R x) := fun x hx => by
    by_cases hRx : R x
    · exact Or.inr hRx
    · exact Or.inl (fun hD => hx ⟨hD, hRx⟩)
  exact (h a b (hor a ha) (hor b hb)).mono (fun x hx => by
    rcases hx with hx | hx
    · exact fun h' => hx h'.1
    · exact fun h' => h'.2 hx)

/-! ## The least cell -/

/-- The cell `c` is the least cell of `D`: lowest, and among the lowest the leftmost. -/
def IsLeastCell (D : Cell → Prop) (c : Cell) : Prop := D c ∧ ∀ d, D d → ¬ Before d c

theorem exists_isLeastCell {D : Cell → Prop} (hfin : IsFinite D) {c : Cell} (hc : D c) :
    ∃ c₀, IsLeastCell D c₀ := by
  classical
  obtain ⟨cells, hcells⟩ := hfin
  refine ⟨lowest c (cells.filter (fun d => decide (D d))), ?_, fun d hd => ?_⟩
  · rcases List.mem_cons.mp (lowest_mem c _) with h | h
    · rw [h]; exact hc
    · exact of_decide_eq_true (List.mem_filter.mp h).2
  · exact not_before_lowest c _ d
      (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hcells d hd, decide_eq_true hd⟩))

theorem IsLeastCell.unique {D : Cell → Prop} {c c' : Cell} (h : IsLeastCell D c)
    (h' : IsLeastCell D c') : c = c' := by
  have h1 := h.2 c' h'.1
  have h2 := h'.2 c h.1
  unfold Before at h1 h2
  exact Prod.ext (by omega) (by omega)

theorem IsLeastCell.below {D : Cell → Prop} {c : Cell} (h : IsLeastCell D c) :
    ¬ D (c.1, c.2 - 1) :=
  fun hd => h.2 _ hd (by unfold Before; dsimp only; omega)

/-- The lower left corner of the least cell is a boundary point of its component. -/
theorem IsLeastCell.bpoint {D : Cell → Prop} {c : Cell} (h : IsLeastCell D c) :
    IsBoundaryPoint (comp D c) c.1 c.2 :=
  ⟨Or.inl (comp_self h.1), fun hin => h.below (comp_mem hin.2.2.2)⟩

/-! ## Short rows -/

/-- The cell `c` lies in a short row of `D`: a row of `w m` cells with `1 ≤ w < r`. -/
def ShortCell (m r : Nat) (D : Cell → Prop) (c : Cell) : Prop :=
  ∃ w : Nat, 1 ≤ w ∧ w < r ∧ ∃ k : Nat, k < w * m ∧ IsRow D (c.1 - k) c.2 (w * m)

/-- The cell `c` is the least cell of `D` in a short row. -/
def IsLeastShort (m r : Nat) (D : Cell → Prop) (c : Cell) : Prop :=
  D c ∧ ShortCell m r D c ∧ ∀ d, D d → ShortCell m r D d → ¬ Before d c

/-- The least cell in a short row starts its row. -/
theorem IsLeastShort.row {m r : Nat} {D : Cell → Prop} {c : Cell} (h : IsLeastShort m r D c) :
    ∃ w, 1 ≤ w ∧ w < r ∧ IsRow D c.1 c.2 (w * m) := by
  obtain ⟨_, ⟨w, hw1, hw, k, hk, hrow⟩, hleast⟩ := h
  by_cases hk0 : k = 0
  · rw [hk0, show c.1 - ((0 : Nat) : Int) = c.1 by omega] at hrow
    exact ⟨w, hw1, hw, hrow⟩
  · exfalso
    have hd : D (c.1 - k, c.2) := by
      have := hrow.1 0 (by omega)
      rwa [show c.1 - (k : Int) + ((0 : Nat) : Int) = c.1 - k by omega] at this
    apply hleast _ hd ⟨w, hw1, hw, 0, by omega, by
      rw [show (c.1 - (k : Int), c.2).1 - ((0 : Nat) : Int) = c.1 - k by dsimp only; omega]
      exact hrow⟩
    unfold Before; dsimp only; omega

/-- Without short cells in `D`, no component of `D` has a short row. -/
theorem noShort_comp {m r : Nat} (hm : 1 ≤ m) {D : Cell → Prop}
    (hno : ∀ c, D c → ¬ ShortCell m r D c) (c₀ : Cell) :
    ∀ x y w, 1 ≤ w → w < r → ¬ IsRow (comp D c₀) x y (w * m) := by
  intro x y w hw1 hw hrow
  have hpos : 0 < w * m := Nat.mul_pos (by omega) (by omega)
  have h0 : comp D c₀ (x, y) := by
    have := hrow.1 0 hpos
    rwa [show x + ((0 : Nat) : Int) = x by omega] at this
  have hlast : comp D c₀ (x + ((w * m - 1 : Nat) : Int), y) := hrow.1 _ (by omega)
  apply hno (x, y) (comp_mem h0) ⟨w, hw1, hw, 0, hpos, ?_⟩
  refine ⟨fun k hk => comp_mem (by
    have := hrow.1 k hk
    rwa [show (x, y).1 - ((0 : Nat) : Int) = x by dsimp only; omega]), ?_, ?_⟩
  · intro hD
    apply hrow.2.1
    rw [show ((x, y) : Cell).1 - ((0 : Nat) : Int) - 1 = x - 1 by dsimp only; omega] at hD
    exact comp_adj h0 (by unfold Adjacent; dsimp only; omega) hD
  · intro hD
    apply hrow.2.2
    rw [show ((x, y) : Cell).1 - ((0 : Nat) : Int) + ((w * m : Nat) : Int) =
        x + ((w * m : Nat) : Int) by dsimp only; omega] at hD
    exact comp_adj hlast (by unfold Adjacent; dsimp only; omega) hD

/-- **A round that removes a short row.** -/
theorem short_facts {m r s : Nat} (hm : 1 ≤ m) (hs : 2 ≤ s) (hmr : Nat.Coprime m r)
    {D : Cell → Prop} (hcc : Connected (fun c => ¬ D c)) {x y : Int} {w : Nat} (hw1 : 1 ≤ w)
    (hw : w < r) (hrow : IsRow D x y (w * m)) :
    (Tileable (barSizes m r s) D ↔
      Tileable (barSizes m r s) (fun c => D c ∧ ¬ rowSet x y (w * m) c)) ∧
    Connected (fun c => ¬ (D c ∧ ¬ rowSet x y (w * m) c)) := by
  refine ⟨tileable_short_row hm hs hmr hw hrow, ?_⟩
  have hpos : 0 < w * m := Nat.mul_pos (by omega) (by omega)
  have hconn : Connected (rowSet x y (w * m)) := by
    intro a b ha hb
    have ha' : InRect (w * m) 1 (x, y) a := by
      unfold rowSet at ha; unfold InRect; dsimp only; omega
    have hb' : InRect (w * m) 1 (x, y) b := by
      unfold rowSet at hb; unfold InRect; dsimp only; omega
    have := connected_rect' (w * m) 1 (x, y) a b ha' hb'
    exact this.mono (fun z hz => by unfold InRect at hz; unfold rowSet; dsimp only at hz; omega)
  exact connected_compl_diff hcc hconn (c := (x, y)) (c' := (x - 1, y))
    (by unfold rowSet; dsimp only; omega) hrow.2.1 (by unfold Adjacent; dsimp only; omega)

/-! ## The canonical boundary walk -/

/-- The canonical next point after the point `p` on the boundary of `C`: the first of the
points to the east, the north, the west and the south that is reached by a boundary edge. -/
noncomputable def cnext (C : Cell → Prop) (p : Cell) : Cell := by
  classical
  exact if C (p.1, p.2) ∧ ¬ C (p.1, p.2 - 1) then (p.1 + 1, p.2)
    else if C (p.1 - 1, p.2) ∧ ¬ C (p.1, p.2) then (p.1, p.2 + 1)
    else if C (p.1 - 1, p.2 - 1) ∧ ¬ C (p.1 - 1, p.2) then (p.1 - 1, p.2)
    else (p.1, p.2 - 1)

/-- The canonical next point follows a boundary edge if there is one. -/
theorem cnext_bEdge {C : Cell → Prop} {p : Cell} (h : ∃ q, Topo.BEdge C p q) :
    Topo.BEdge C p (cnext C p) := by
  classical
  unfold cnext
  by_cases h1 : C (p.1, p.2) ∧ ¬ C (p.1, p.2 - 1)
  · rw [ite_eq_left h1]; exact Or.inl ⟨rfl, h1⟩
  rw [ite_eq_right h1]
  by_cases h2 : C (p.1 - 1, p.2) ∧ ¬ C (p.1, p.2)
  · rw [ite_eq_left h2]; exact Or.inr (Or.inl ⟨rfl, h2⟩)
  rw [ite_eq_right h2]
  by_cases h3 : C (p.1 - 1, p.2 - 1) ∧ ¬ C (p.1 - 1, p.2)
  · rw [ite_eq_left h3]; exact Or.inr (Or.inr (Or.inl ⟨rfl, h3⟩))
  rw [ite_eq_right h3]
  obtain ⟨q, hq⟩ := h
  rcases hq with ⟨_, a⟩ | ⟨_, a⟩ | ⟨_, a⟩ | ⟨_, a⟩
  · exact absurd a h1
  · exact absurd a h2
  · exact absurd a h3
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, a⟩))

/-- On a region the canonical next point is the end of the boundary edge. -/
theorem cnext_eq {C : Cell → Prop} (hR : IsRegion C) {p q : Cell} (h : Topo.BEdge C p q) :
    cnext C p = q :=
  Topo.bEdge_out_unique hR (cnext_bEdge ⟨q, h⟩) h

/-- The canonical boundary walk from `o`. -/
noncomputable def bwalk (C : Cell → Prop) (o : Cell) : Nat → Cell
  | 0 => o
  | i + 1 => cnext C (bwalk C o i)

/-- The labels along the canonical boundary walk, starting with `1`. -/
noncomputable def blab (m s : Nat) (C : Cell → Prop) (o : Cell) : Nat → FP m s
  | 0 => FP.one
  | i + 1 => bmove (bwalk C o i) (bwalk C o (i + 1)) (blab m s C o i)

/-- The walk follows boundary edges. -/
theorem bwalk_bEdge {C : Cell → Prop} {o : Cell} (ho : Topo.BoundaryPoint C o) :
    ∀ i, Topo.BoundaryPoint C (bwalk C o i) ∧ Topo.BEdge C (bwalk C o i) (bwalk C o (i + 1)) := by
  intro i
  induction i with
  | zero => exact ⟨ho, cnext_bEdge (Topo.exists_bEdge_out ho)⟩
  | succ i ih =>
    have hb := Topo.BEdge.right ih.2
    exact ⟨hb, cnext_bEdge (Topo.exists_bEdge_out hb)⟩

/-- **The walk visits every boundary point of a region** before the time `N`, if `N` bounds the
length of every list of distinct boundary points. -/
theorem bwalk_visits {C : Cell → Prop} (hR : IsRegion C) {o : Cell} (ho : Topo.BoundaryPoint C o)
    {N : Nat} (hN : ∀ γ : List Cell, γ.Nodup → (∀ p ∈ γ, Topo.BoundaryPoint C p) → γ.length ≤ N) :
    ∀ p, Topo.BoundaryPoint C p → ∃ i, i < N ∧ bwalk C o i = p := by
  obtain ⟨γ, hhead, hnd, hmem, hsteps⟩ := Topo.exists_boundary_cycle hR ho
  have key : ∀ i (hi : i < γ.length), bwalk C o i = γ[i] := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at hhead
      exact (Option.some.inj hhead).symm
    | succ i ih =>
      intro hi
      have hedge : Topo.BEdge C γ[i] γ[i + 1] := by
        apply (hsteps _ _).mpr
        rw [Topo.mem_steps_iff]
        refine ⟨i, by simp; omega, ?_⟩
        rw [List.getElem_append_left (by omega), List.getElem_append_left hi]
      show cnext C (bwalk C o i) = _
      rw [ih (by omega)]
      exact cnext_eq hR hedge
  intro p hp
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((hmem p).mpr hp)
  exact ⟨k, Nat.lt_of_lt_of_le hk (hN γ hnd (fun q hq => (hmem q).mp hq)), key k hk⟩

/-- The labeled walk up to the time `t`. -/
noncomputable def bwalkList (m s : Nat) (C : Cell → Prop) (o : Cell) (t : Nat) :
    List (Cell × FP m s) :=
  (List.range (t + 1)).map (fun i => (bwalk C o i, blab m s C o i))

/-- **Labels read along the walk are boundary labels.** -/
theorem blabels_of_visits {m s : Nat} {C : Cell → Prop} {o : Cell} (ho : Topo.BoundaryPoint C o)
    (β : Cell → FP m s)
    (hβ : ∀ x y, IsBoundaryPoint C x y → ∃ t, bwalk C o t = (x, y) ∧ blab m s C o t = β (x, y)) :
    BLabels C o β := by
  intro x y hp
  obtain ⟨t, h1, h2⟩ := hβ x y hp
  refine ⟨bwalkList m s C o t, ?_, ?_, fun st hst => ?_⟩
  · unfold bwalkList
    rw [List.head?_eq_getElem?, List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  · unfold bwalkList
    rw [List.getLast?_eq_getElem?, List.length_map, List.length_range, List.getElem?_map,
      Nat.add_sub_cancel, List.getElem?_range (by omega)]
    simp only [Option.map_some, h1, h2]
  · rw [Topo.mem_steps_iff] at hst
    obtain ⟨i, hi, rfl⟩ := hst
    unfold bwalkList at hi ⊢
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact ⟨(bwalk_bEdge ho i).2, rfl⟩

/-! ## The time of the greatest height -/

/-- The time `i ≤ N` is the least time at which the label has the greatest length among the
times up to `N`. -/
def IsTop {m s : Nat} (lab : Nat → FP m s) (N i : Nat) : Prop :=
  i ≤ N ∧ (∀ j, j ≤ N → (lab j).len ≤ (lab i).len) ∧ ∀ j, j < i → (lab j).len < (lab i).len

theorem exists_isTop {m s : Nat} (lab : Nat → FP m s) (N : Nat) : ∃ i, IsTop lab N i := by
  have hmax : ∃ i, i ≤ N ∧ ∀ j, j ≤ N → (lab j).len ≤ (lab i).len := by
    induction N with
    | zero => exact ⟨0, Nat.le_refl _, fun j hj => by rw [show j = 0 by omega]; exact Nat.le_refl _⟩
    | succ N ih =>
      obtain ⟨i, hi, hmx⟩ := ih
      by_cases hlt : (lab i).len < (lab (N + 1)).len
      · refine ⟨N + 1, Nat.le_refl _, fun j hj => ?_⟩
        by_cases hj' : j ≤ N
        · have := hmx j hj'; omega
        · rw [show j = N + 1 by omega]; exact Nat.le_refl _
      · refine ⟨i, by omega, fun j hj => ?_⟩
        by_cases hj' : j ≤ N
        · exact hmx j hj'
        · rw [show j = N + 1 by omega]; omega
  obtain ⟨i, hi, hmx⟩ := hmax
  obtain ⟨k, hk, hfirst⟩ := exists_first (fun k => (lab k).len < (lab i).len) ⟨i, by omega⟩
  have hki : k ≤ i := by
    apply Classical.byContradiction
    intro h
    have := hfirst i (by omega)
    omega
  have := hmx k (by omega)
  exact ⟨k, by omega, fun j hj => by have := hmx j hj; omega, fun j hj => by
    have := hfirst j hj; omega⟩

theorem IsTop.unique {m s : Nat} {lab : Nat → FP m s} {N i i' : Nat} (h : IsTop lab N i)
    (h' : IsTop lab N i') : i = i' := by
  rcases Nat.lt_trichotomy i i' with hlt | heq | hgt
  · have := h'.2.2 i hlt
    have := h.2.1 i' h'.1
    omega
  · exact heq
  · have := h.2.2 i' hgt
    have := h'.2.1 i h.1
    omega

/-! ## Lists of points -/

theorem exists_pointList {D : Cell → Prop} (hfin : IsFinite D) : ∃ pts, PointList D pts := by
  classical
  obtain ⟨cells, hcells⟩ := hfin
  refine ⟨dedup ((cells.flatMap corners).filter (fun p => decide (IsPoint D p.1 p.2))),
    nodup_dedup _, fun p => ?_⟩
  rw [mem_dedup, List.mem_filter, decide_eq_true_eq]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with h | h | h | h
  · exact List.mem_flatMap.mpr ⟨_, hcells _ h, by unfold corners; simp⟩
  · exact List.mem_flatMap.mpr ⟨_, hcells _ h, by unfold corners; simp⟩
  · exact List.mem_flatMap.mpr ⟨_, hcells _ h, by unfold corners; simp⟩
  · exact List.mem_flatMap.mpr ⟨_, hcells _ h, by unfold corners; simp⟩

/-! ## The round with a selected tile -/

/-- **A round that removes the selected tile.** Let `D` be finite with a connected complement and
without short cells, let `c₀` be its least cell and `C` its component, and let `N` bound the
length of every list of distinct points of `D`. If `D` has a tiling, then the tile selected at
the point of the walk at the time of the greatest height is defined, lies in `C`, the rest of
`D` has a tiling, and its complement is connected. -/
theorem sel_facts {m r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r) (hmr : Nat.Coprime m r)
    {D : Cell → Prop} (hfin : IsFinite D) (hcc : Connected (fun c => ¬ D c)) {c₀ : Cell}
    (hc₀ : IsLeastCell D c₀) (hno : ∀ c, D c → ¬ ShortCell m r D c) {N : Nat}
    (hN : ∀ γ : List Cell, γ.Nodup → (∀ p ∈ γ, IsPoint D p.1 p.2) → γ.length ≤ N)
    {i : Nat} (hi : IsTop (blab m s (comp D c₀) c₀) N i) (inNE : Bool)
    (hinNE : inNE = true ↔ comp D c₀ (bwalk (comp D c₀) c₀ i))
    (htile : Tileable (barSizes m r s) D) :
    ∃ Q, selTile r inNE (bwalk (comp D c₀) c₀ i).1 (bwalk (comp D c₀) c₀ i).2
        (blab m s (comp D c₀) c₀ i) = some Q ∧
      (∀ c, Covers Q c → comp D c₀ c) ∧
      Tileable (barSizes m r s) (fun c => D c ∧ ¬ Covers Q c) ∧
      Connected (fun c => ¬ (D c ∧ ¬ Covers Q c)) := by
  classical
  have hC : IsRegion (comp D c₀) := isRegion_comp hfin hcc hc₀.1
  have ho : IsBoundaryPoint (comp D c₀) c₀.1 c₀.2 := hc₀.bpoint
  have hoT : Topo.BoundaryPoint (comp D c₀) c₀ := isBoundaryPoint_iff.mp ho
  have hvis := bwalk_visits hC hoT (N := N + 1) (fun γ hnd hall => Nat.le_succ_of_le
    (hN γ hnd (fun p hp => by
      have := isBoundaryPoint_iff.mpr (hall p hp)
      rcases this.1 with h | h | h | h
      · exact Or.inl (comp_mem h)
      · exact Or.inr (Or.inl (comp_mem h))
      · exact Or.inr (Or.inr (Or.inl (comp_mem h)))
      · exact Or.inr (Or.inr (Or.inr (comp_mem h))))))
  let v := bwalk (comp D c₀) c₀ i
  have hv : IsBoundaryPoint (comp D c₀) v.1 v.2 := isBoundaryPoint_iff.mpr (bwalk_bEdge hoT i).1
  let β : Cell → FP m s := fun p =>
    if p = v then blab m s (comp D c₀) c₀ i
    else if hb : Topo.BoundaryPoint (comp D c₀) p then
      blab m s (comp D c₀) c₀ (Classical.choose (hvis p hb))
    else FP.one
  have hβv : β (v.1, v.2) = blab m s (comp D c₀) c₀ i := by
    show (if (v.1, v.2) = v then _ else _) = _
    rw [ite_eq_left rfl]
  have hβ : ∀ x y, IsBoundaryPoint (comp D c₀) x y → ∃ t, t ≤ N ∧
      bwalk (comp D c₀) c₀ t = (x, y) ∧ blab m s (comp D c₀) c₀ t = β (x, y) := by
    intro x y hp
    by_cases hxv : ((x, y) : Cell) = v
    · refine ⟨i, hi.1, hxv.symm, ?_⟩
      show _ = (if (x, y) = v then _ else _)
      rw [ite_eq_left hxv]
    · have hb := isBoundaryPoint_iff.mp hp
      obtain ⟨ht, hw⟩ := Classical.choose_spec (hvis (x, y) hb)
      refine ⟨Classical.choose (hvis (x, y) hb), by omega, hw, ?_⟩
      show _ = (if (x, y) = v then _ else _)
      rw [ite_eq_right hxv, dite_eq_left hb]
  have hBL : BLabels (comp D c₀) c₀ β := blabels_of_visits hoT β (fun x y hp => by
    obtain ⟨t, _, h1, h2⟩ := hβ x y hp
    exact ⟨t, h1, h2⟩)
  have hmax : ∀ x' y', IsBoundaryPoint (comp D c₀) x' y' →
      (β (x', y')).len ≤ (β (v.1, v.2)).len := by
    intro x' y' hp
    obtain ⟨t, ht, _, h2⟩ := hβ x' y' hp
    rw [← h2, hβv]
    exact hi.2.1 t ht
  obtain ⟨pts, hpts⟩ := exists_pointList (D := comp D c₀) (by
    obtain ⟨cells, hcells⟩ := hfin
    exact ⟨cells, fun c hc => hcells c (comp_mem hc)⟩)
  obtain ⟨Q, hQ, hQC, hQt, c, c', hc, hc', hadj⟩ := selected_facts hm hs hr hmr hC hpts
    (noShort_comp (by omega) hno c₀) ho hBL hv hmax inNE hinNE (tileable_comp htile c₀)
  rw [hβv] at hQ
  refine ⟨Q, hQ, hQC, ?_, ?_⟩
  · refine Tileable.union hQt (tileable_diff_comp htile c₀) (fun x hx hx' => hx'.2 hx.1)
      (fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
    · by_cases hxC : comp D c₀ x
      · exact Or.inl ⟨hxC, hx.2⟩
      · exact Or.inr ⟨hx.1, hxC⟩
    · rcases hx with hx | hx
      · exact ⟨comp_mem hx.1, hx.2⟩
      · exact ⟨hx.1, fun hq => hx.2 (hQC x hq)⟩
  · have hc'D : ¬ D c' := fun hD => hc' (comp_adj (hQC c hc) hadj hD)
    exact connected_compl_diff hcc (connected_rect' _ _ _) hc hc'D hadj

end Tiling.Rect2
