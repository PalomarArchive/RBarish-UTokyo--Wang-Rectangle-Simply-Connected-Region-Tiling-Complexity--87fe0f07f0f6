module

public import Tiling.Rect.Defs
import Lean.Elab.Tactic.Omega

/-!
# Listing all tilings of a small set of cells

For a finite set of cells, given as a list, and rectangles with positive sides, the function
`searchTilings` lists tilings by the following rule: the first cell in reading order (least `y`,
then least `x`) must be the north-west cell of its rectangle; try every size whose rectangle at
this cell lies in the set, and continue with the remaining cells. Every listed tiling is a tiling,
and every tiling is listed, up to the order of its rectangles. Evaluated in the kernel, this
decides small questions about tilings, such as uniqueness, exactly.
-/

@[expose] public section

namespace Tiling

/-- The cells of the rectangle of width `w` and height `h` with north-west cell `p`. -/
def rectCells (w h : Nat) (p : Cell) : List Cell :=
  (List.range h).flatMap (fun (j : Nat) =>
    (List.range w).map (fun (i : Nat) => (p.1 + (i : Int), p.2 + (j : Int))))

theorem mem_rectCells (w h : Nat) (p c : Cell) : c ∈ rectCells w h p ↔ InRect w h p c := by
  unfold rectCells InRect
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨j, hj, i, hi, rfl⟩
    dsimp only
    omega
  · intro h
    refine ⟨(c.2 - p.2).toNat, by omega, (c.1 - p.1).toNat, by omega, ?_⟩
    ext <;> dsimp only <;> omega

/-- `c` comes before `d` in reading order, or is equal to it. -/
def readsBefore (c d : Cell) : Bool := c.2 < d.2 || (c.2 = d.2 && c.1 ≤ d.1)

/-- The first cell of a list in reading order. -/
def firstCell : List Cell → Option Cell
  | [] => none
  | c :: cs => match firstCell cs with
    | none => some c
    | some d => if readsBefore c d then some c else some d

theorem firstCell_eq_none : ∀ cs : List Cell, firstCell cs = none → cs = []
  | [], _ => rfl
  | c :: cs, h => by
    simp only [firstCell] at h
    split at h
    · simp at h
    · split at h <;> simp at h

theorem firstCell_spec : ∀ (cs : List Cell) (c : Cell), firstCell cs = some c →
    c ∈ cs ∧ ∀ d ∈ cs, readsBefore c d = true
  | [], c, h => by simp [firstCell] at h
  | e :: cs, c, h => by
    simp only [firstCell] at h
    have ih := firstCell_spec cs
    cases hf : firstCell cs with
    | none =>
      rw [hf] at h
      simp only [Option.some.injEq] at h
      subst h
      have hnil : cs = [] := firstCell_eq_none cs hf
      subst hnil
      simp [readsBefore]
    | some d =>
      rw [hf] at h
      dsimp only at h
      obtain ⟨hd, hmin⟩ := ih d hf
      by_cases hed : readsBefore e d = true
      · rw [ite_eq_left hed] at h
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨List.mem_cons_self, ?_⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · simp [readsBefore]
        · have := hmin x hx
          simp only [readsBefore, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hed this ⊢
          omega
      · rw [ite_eq_right hed] at h
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨List.mem_cons_of_mem e hd, ?_⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · simp only [readsBefore, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hed ⊢
          omega
        · exact hmin x hx

theorem firstCell_some_of_ne_nil : ∀ cs : List Cell, cs ≠ [] → ∃ c, firstCell cs = some c
  | [], h => absurd rfl h
  | c :: cs, _ => by
    simp only [firstCell]
    cases firstCell cs with
    | none => exact ⟨c, rfl⟩
    | some d => by_cases h : readsBefore c d = true <;> simp [h]

/-- List the tilings of the set of cells `cells` by rectangles with sizes in `sizes`, using at
most `fuel` rectangles. -/
def searchTilings (sizes : List (Nat × Nat)) : Nat → List Cell → List (List (Nat × Nat × Cell))
  | _, [] => [[]]
  | 0, _ :: _ => []
  | fuel + 1, c :: cs =>
    match firstCell (c :: cs) with
    | none => []
    | some p => sizes.flatMap (fun s =>
        if 0 < s.1 ∧ 0 < s.2 ∧ (rectCells s.1 s.2 p).all (fun d => d ∈ c :: cs) then
          (searchTilings sizes fuel ((c :: cs).filter (fun d => d ∉ rectCells s.1 s.2 p))).map
            (fun l => (s.1, s.2, p) :: l)
        else [])

/-- **Every listed tiling is a tiling** of the set of the listed cells. -/
theorem isRectTiling_of_mem_searchTilings (sizes : List (Nat × Nat)) :
    ∀ (fuel : Nat) (cells : List Cell) (l : List (Nat × Nat × Cell)),
      l ∈ searchTilings sizes fuel cells → IsRectTiling sizes (fun c => c ∈ cells) l
  | _, [], l, h => by
    simp only [searchTilings, List.mem_singleton] at h
    subst h
    exact ⟨by simp, List.Pairwise.nil, by simp⟩
  | 0, _ :: _, l, h => by simp [searchTilings] at h
  | fuel + 1, c :: cs, l, h => by
    simp only [searchTilings] at h
    cases hf : firstCell (c :: cs) with
    | none => rw [hf] at h; simp at h
    | some p =>
      rw [hf] at h
      simp only [List.mem_flatMap] at h
      obtain ⟨s, hs, hl⟩ := h
      split at hl
      · rename_i hcond
        obtain ⟨hw, hh, hall⟩ := hcond
        simp only [List.mem_map] at hl
        obtain ⟨l', hl', rfl⟩ := hl
        have ih := isRectTiling_of_mem_searchTilings sizes fuel _ l' hl'
        obtain ⟨ih1, ih2, ih3⟩ := ih
        have hsub : ∀ d, InRect s.1 s.2 p d → d ∈ c :: cs := by
          intro d hd
          have := List.all_eq_true.mp hall d ((mem_rectCells _ _ _ _).mpr hd)
          simpa using this
        refine ⟨?_, ?_, ?_⟩
        · intro t ht
          simp only [List.mem_cons] at ht
          rcases ht with rfl | ht
          · exact hs
          · exact ih1 t ht
        · refine List.Pairwise.cons ?_ ih2
          intro t ht d ⟨hd1, hd2⟩
          have := (ih3 d).mpr ⟨t, ht, hd2⟩
          simp only [List.mem_filter, decide_eq_true_eq] at this
          exact this.2 ((mem_rectCells _ _ _ _).mpr hd1)
        · intro d
          constructor
          · intro hd
            by_cases hin : InRect s.1 s.2 p d
            · exact ⟨_, List.mem_cons_self, hin⟩
            · have : d ∈ (c :: cs).filter (fun d => d ∉ rectCells s.1 s.2 p) := by
                simp only [List.mem_filter, decide_eq_true_eq]
                exact ⟨hd, fun h => hin ((mem_rectCells _ _ _ _).mp h)⟩
              obtain ⟨t, ht, htd⟩ := (ih3 d).mp this
              exact ⟨t, List.mem_cons_of_mem _ ht, htd⟩
          · rintro ⟨t, ht, htd⟩
            simp only [List.mem_cons] at ht
            rcases ht with rfl | ht
            · exact hsub d htd
            · have := (ih3 d).mpr ⟨t, ht, htd⟩
              simp only [List.mem_filter] at this
              exact this.1
      · simp at hl

/-- A tiling by rectangles with positive sides contains no rectangle twice. -/
theorem nodup_of_isRectTiling {sizes : List (Nat × Nat)} {S : Cell → Prop}
    {l : List (Nat × Nat × Cell)} (hpos : ∀ s ∈ sizes, 0 < s.1 ∧ 0 < s.2)
    (h : IsRectTiling sizes S l) : l.Nodup := by
  obtain ⟨h1, h2, _⟩ := h
  refine h2.imp_of_mem ?_
  intro t t' ht _ hdisj heq
  subst heq
  have hp := hpos _ (h1 t ht)
  exact hdisj t.2.2 ⟨⟨Int.le_refl _, by omega, Int.le_refl _, by omega⟩,
    ⟨Int.le_refl _, by omega, Int.le_refl _, by omega⟩⟩

/-- **Every tiling is listed**, up to the order of its rectangles, if the sizes are positive and
`fuel` is at least the number of cells. -/
theorem exists_mem_searchTilings (sizes : List (Nat × Nat)) (hpos : ∀ s ∈ sizes, 0 < s.1 ∧ 0 < s.2) :
    ∀ (fuel : Nat) (cells : List Cell), cells.Nodup → cells.length ≤ fuel →
      ∀ l, IsRectTiling sizes (fun c => c ∈ cells) l →
        ∃ l' ∈ searchTilings sizes fuel cells, ∀ t, t ∈ l' ↔ t ∈ l
  | _, [], _, _, l, h => by
    refine ⟨[], by simp [searchTilings], ?_⟩
    intro t
    simp only [List.not_mem_nil, false_iff]
    intro ht
    obtain ⟨h1, _, h3⟩ := h
    have hp := hpos _ (h1 t ht)
    have := (h3 t.2.2).mpr ⟨t, ht, ⟨Int.le_refl _, by omega, Int.le_refl _, by omega⟩⟩
    simp at this
  | 0, c :: cs, _, hlen, _, _ => by simp at hlen
  | fuel + 1, c :: cs, hnd, hlen, l, h => by
    obtain ⟨p, hp⟩ := firstCell_some_of_ne_nil (c :: cs) (by simp)
    obtain ⟨hpmem, hpmin⟩ := firstCell_spec _ p hp
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨t, ht, htp⟩ := (h3 p).mp hpmem
    obtain ⟨w, hh, q⟩ := t
    have hsz := h1 _ ht
    have hwh := hpos _ hsz
    simp only at hwh htp hsz
    -- the north-west cell of the rectangle that covers the first cell is the first cell
    have hq : q = p := by
      have hqin : InRect w hh q q := ⟨Int.le_refl _, by omega, Int.le_refl _, by omega⟩
      have hqmem : q ∈ c :: cs := (h3 q).mpr ⟨_, ht, hqin⟩
      have := hpmin q hqmem
      simp only [InRect, readsBefore, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at htp this
      ext <;> omega
    subst hq
    obtain ⟨rest, hrest_def⟩ :
        ∃ rest, rest = (c :: cs).filter (fun d => d ∉ rectCells w hh q) := ⟨_, rfl⟩
    have hsub : ∀ d, InRect w hh q d → d ∈ c :: cs := fun d hd => (h3 d).mpr ⟨_, ht, hd⟩
    have hrestnd : rest.Nodup := hrest_def ▸ hnd.filter _
    have hrestlen : rest.length ≤ fuel := by
      have hlt : rest.length < (c :: cs).length := by
        rw [hrest_def]
        apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨q, hpmem, by simp [mem_rectCells, InRect]; omega⟩
      have e : (c :: cs).length = cs.length + 1 := rfl
      omega
    have hnodup := nodup_of_isRectTiling hpos ⟨h1, h2, h3⟩
    -- the other rectangles tile the remaining cells
    have hrest : IsRectTiling sizes (fun d => d ∈ rest) (l.erase (w, hh, q)) := by
      refine ⟨fun t' ht' => h1 t' (List.mem_of_mem_erase ht'), h2.sublist (List.erase_sublist), ?_⟩
      intro d
      simp only [hrest_def, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨hd, hnot⟩
        obtain ⟨t', ht', htd⟩ := (h3 d).mp hd
        have hne : t' ≠ (w, hh, q) := by
          rintro rfl
          exact hnot ((mem_rectCells _ _ _ _).mpr htd)
        exact ⟨t', (List.mem_erase_of_ne hne).mpr ht', htd⟩
      · rintro ⟨t', ht', htd⟩
        have ht'l := List.mem_of_mem_erase ht'
        have hne : t' ≠ (w, hh, q) := fun e => by
          rw [e] at ht'
          exact (List.Nodup.not_mem_erase hnodup) ht'
        refine ⟨(h3 d).mpr ⟨t', ht'l, htd⟩, fun hin => ?_⟩
        have hin' := (mem_rectCells _ _ _ _).mp hin
        -- two different rectangles of the tiling are disjoint
        have hdisj : ∀ x, ¬ (InRect w hh q x ∧ InRect t'.1 t'.2.1 t'.2.2 x) := by
          have hpw := List.pairwise_iff_getElem.mp h2
          obtain ⟨i, hi, hti⟩ := List.getElem_of_mem ht
          obtain ⟨j, hj, htj⟩ := List.getElem_of_mem ht'l
          have hij : i ≠ j := by
            intro e
            subst e
            exact hne (htj.symm.trans hti)
          rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
          · have := hpw i j hi hj hlt
            rw [hti, htj] at this
            exact this
          · have := hpw j i hj hi hlt
            rw [hti, htj] at this
            intro x ⟨hx1, hx2⟩
            exact this x ⟨hx2, hx1⟩
        exact hdisj d ⟨hin', htd⟩
    obtain ⟨l', hl', hmem⟩ := exists_mem_searchTilings sizes hpos fuel rest hrestnd hrestlen _ hrest
    refine ⟨(w, hh, q) :: l', ?_, ?_⟩
    · rw [hrest_def] at hl'
      simp only [searchTilings, hp, List.mem_flatMap]
      refine ⟨(w, hh), hsz, ?_⟩
      have hall : (rectCells w hh q).all (fun d => d ∈ c :: cs) = true := by
        apply List.all_eq_true.mpr
        intro d hd
        simpa using hsub d ((mem_rectCells _ _ _ _).mp hd)
      rw [ite_eq_left ⟨hwh.1, hwh.2, hall⟩]
      exact List.mem_map.mpr ⟨l', hl', rfl⟩
    · intro t'
      simp only [List.mem_cons, hmem]
      constructor
      · rintro (rfl | h')
        · exact ht
        · exact List.mem_of_mem_erase h'
      · intro h'
        by_cases e : t' = (w, hh, q)
        · exact Or.inl e
        · exact Or.inr ((List.mem_erase_of_ne e).mpr h')

/-- If the search lists no tiling, there is none. -/
theorem no_tiling_of_searchTilings_nil (sizes : List (Nat × Nat))
    (hpos : ∀ s ∈ sizes, 0 < s.1 ∧ 0 < s.2) (cells : List Cell) (hnd : cells.Nodup)
    (h : searchTilings sizes cells.length cells = []) :
    ∀ l, ¬ IsRectTiling sizes (fun c => c ∈ cells) l := by
  intro l hl
  obtain ⟨l', hl', _⟩ := exists_mem_searchTilings sizes hpos _ cells hnd (Nat.le_refl _) l hl
  rw [h] at hl'
  simp at hl'

/-- If the search lists exactly one tiling, every tiling consists of its rectangles. -/
theorem tiling_unique_of_searchTilings (sizes : List (Nat × Nat))
    (hpos : ∀ s ∈ sizes, 0 < s.1 ∧ 0 < s.2) (cells : List Cell) (hnd : cells.Nodup)
    (l₀ : List (Nat × Nat × Cell)) (h : searchTilings sizes cells.length cells = [l₀]) :
    IsRectTiling sizes (fun c => c ∈ cells) l₀ ∧
      ∀ l, IsRectTiling sizes (fun c => c ∈ cells) l → ∀ t, t ∈ l ↔ t ∈ l₀ := by
  refine ⟨isRectTiling_of_mem_searchTilings sizes _ cells l₀ (by rw [h]; simp), ?_⟩
  intro l hl t
  obtain ⟨l', hl', hmem⟩ := exists_mem_searchTilings sizes hpos _ cells hnd (Nat.le_refl _) l hl
  rw [h, List.mem_singleton] at hl'
  subst hl'
  exact (hmem t).symm

end Tiling
