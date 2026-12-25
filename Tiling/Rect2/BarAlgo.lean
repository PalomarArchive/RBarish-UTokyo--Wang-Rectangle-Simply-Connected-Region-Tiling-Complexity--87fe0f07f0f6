module

public import Tiling.Rect2.BarStep
public import Tiling.Rect2.LClosure
import Lean.Elab.Tactic.Omega

/-!
# A bar and a second rectangle: the computations of one round

For a finite set given as a list `L` of cells:

* `compL L c`: the component of the cell `c` (`mem_compL`);
* `bptsL L`: the boundary points (`mem_bptsL`), and `ptsL L`, the points (`pointList_ptsL`);
* `betaL L o`: the labels of the boundary points computed from the boundary point `o` by a
  closure along the boundary edges; for a region they are boundary labels in the sense of
  `BLabels` (`blabels_betaL`);
* `shortRowL m r L`: a short row, if there is one (`shortRowL_some`, `shortRowL_none`);
* `argmaxL β l d`: an element of `d :: l` where `β` has the greatest height.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

instance (c d : Cell) : Decidable (Adjacent c d) := by unfold Adjacent; infer_instance

instance (L : List Cell) (x y : Int) : Decidable (IsPoint (· ∈ L) x y) := by
  unfold IsPoint; infer_instance

instance (L : List Cell) (x y : Int) : Decidable (IsInner (· ∈ L) x y) := by
  unfold IsInner; infer_instance

instance (L : List Cell) (x y : Int) : Decidable (IsBoundaryPoint (· ∈ L) x y) := by
  unfold IsBoundaryPoint; infer_instance

instance (L : List Cell) (p q : Cell) : Decidable (Topo.BEdge (· ∈ L) p q) := by
  unfold Topo.BEdge; dsimp only; exact instDecidableOr

instance (x y : Int) (ℓ : Nat) (c : Cell) : Decidable (rowSet x y ℓ c) := by
  unfold rowSet; infer_instance

/-! ### Components -/

/-- The component of the cell `c` in the list `L`. -/
def compL (L : List Cell) (c : Cell) : List Cell :=
  (lclose L (fun a _ b => if Adjacent a b then some () else none) [(c, ())]).map Prod.fst

theorem mem_compL {L : List Cell} {c : Cell} (hc : c ∈ L) (d : Cell) :
    d ∈ compL L c ↔ comp (· ∈ L) c d := by
  unfold compL
  constructor
  · intro hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    exact lclose_inv (fun e => comp (· ∈ L) c e.1)
      (fun e he => by rw [List.mem_singleton.mp he]; exact comp_self hc)
      (fun a _ b _ hb ha hf => by
        by_cases hab : Adjacent a b
        · exact comp_adj ha hab hb
        · rw [ite_eq_right hab] at hf; cases hf) e he
  · rintro ⟨_, hj⟩
    induction hj with
    | refl => exact List.mem_map.mpr ⟨(c, ()), sub_lclose List.mem_cons_self, rfl⟩
    | @step d₁ d₂ _ adj mem ih =>
      obtain ⟨e, he, he1⟩ := List.mem_map.mp ih
      have he' : (d₁, ()) ∈ lclose L (fun a _ b => if Adjacent a b then some () else none)
          [(c, ())] := by rw [← he1]; exact he
      obtain ⟨h', hh'⟩ := lclose_step he' mem (h := ()) (by rw [ite_eq_left adj])
      exact List.mem_map.mpr ⟨(d₂, h'), hh', rfl⟩

/-! ### Points and boundary points -/

/-- The four corners of a cell. -/
def corners (c : Cell) : List Cell :=
  [(c.1, c.2), (c.1 + 1, c.2), (c.1, c.2 + 1), (c.1 + 1, c.2 + 1)]

theorem mem_corners_of_isPoint {L : List Cell} {x y : Int} (h : IsPoint (· ∈ L) x y) :
    (x, y) ∈ L.flatMap corners := by
  rcases h with h | h | h | h
  · exact List.mem_flatMap.mpr ⟨_, h, by unfold corners; simp⟩
  · exact List.mem_flatMap.mpr ⟨_, h, by unfold corners; simp⟩
  · exact List.mem_flatMap.mpr ⟨_, h, by unfold corners; simp⟩
  · exact List.mem_flatMap.mpr ⟨_, h, by unfold corners; simp⟩

/-- The boundary points of the set of the cells of `L`. -/
def bptsL (L : List Cell) : List Cell :=
  dedup ((L.flatMap corners).filter (fun p => decide (IsBoundaryPoint (· ∈ L) p.1 p.2)))

theorem mem_bptsL (L : List Cell) (p : Cell) :
    p ∈ bptsL L ↔ IsBoundaryPoint (· ∈ L) p.1 p.2 := by
  unfold bptsL
  rw [mem_dedup, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨mem_corners_of_isPoint h.1, h⟩⟩

/-- The points of the set of the cells of `L`. -/
def ptsL (L : List Cell) : List Cell :=
  dedup ((L.flatMap corners).filter (fun p => decide (IsPoint (· ∈ L) p.1 p.2)))

theorem pointList_ptsL (L : List Cell) : PointList (· ∈ L) (ptsL L) := by
  refine ⟨nodup_dedup _, fun p => ?_⟩
  unfold ptsL
  rw [mem_dedup, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨mem_corners_of_isPoint h, h⟩⟩

/-! ### Labels of the boundary points -/

/-- The step of the closure for the labels: along a boundary edge from `a` to `b`, the label
changes by `bmove`. -/
def bstepF {m s : Nat} (L : List Cell) (a : Cell) (g : FP m s) (b : Cell) : Option (FP m s) :=
  if Topo.BEdge (· ∈ L) a b then some (bmove a b g) else none

/-- The labeled boundary points reached from `o`. -/
def blabsL {m s : Nat} (L : List Cell) (o : Cell) : List (Cell × FP m s) :=
  lclose (bptsL L) (bstepF L) [(o, FP.one)]

/-- The computed label of a boundary point. -/
def betaL {m s : Nat} (L : List Cell) (o : Cell) (p : Cell) : FP m s :=
  (lookupE (blabsL L o) p).getD FP.one

/-- Labeled walks along boundary edges from `(o, 1)`. -/
def LWalk {m s : Nat} (D : Cell → Prop) (o : Cell) (e : Cell × FP m s) : Prop :=
  ∃ l : List (Cell × FP m s), l.head? = some (o, FP.one) ∧ l.getLast? = some e ∧
    ∀ st, st ∈ Topo.steps l → Topo.BEdge D st.1.1 st.2.1 ∧ st.2.2 = bmove st.1.1 st.2.1 st.1.2

theorem lwalk_blabsL {m s : Nat} (L : List Cell) (o : Cell) :
    ∀ e, e ∈ (blabsL L o : List (Cell × FP m s)) → LWalk (· ∈ L) o e := by
  apply lclose_inv
  · intro e he
    rw [List.mem_singleton.mp he]
    exact ⟨[(o, FP.one)], rfl, rfl, fun st hs => by simp [Topo.steps] at hs⟩
  · intro a g b h _ ⟨l, h1, h2, h3⟩ hf
    unfold bstepF at hf
    by_cases hab : Topo.BEdge (· ∈ L) a b
    · rw [ite_eq_left hab] at hf
      cases hf
      refine ⟨l ++ [(b, bmove a b g)], ?_, List.getLast?_concat, fun st hs => ?_⟩
      · rw [List.head?_append, h1]; rfl
      · rw [Topo.steps_join h2, Topo.steps_cons_cons, Topo.steps_singleton] at hs
        rcases List.mem_append.mp hs with hs | hs
        · exact h3 st hs
        · rw [List.mem_singleton.mp hs]
          exact ⟨hab, rfl⟩
    · rw [ite_eq_right hab] at hf
      cases hf

/-- **The computed labels are boundary labels.** For a region and a boundary point `o`, the
labels computed by the closure are boundary labels computed from `o`. -/
theorem blabels_betaL {m s : Nat} {L : List Cell} (hD : IsRegion (· ∈ L)) {o : Cell}
    (ho : IsBoundaryPoint (· ∈ L) o.1 o.2) : BLabels (· ∈ L) o (betaL (m := m) (s := s) L o) := by
  intro x y hp
  -- every boundary point has an entry
  have hentry : ∀ (l : List Cell) (a b : Cell), l.head? = some a → l.getLast? = some b →
      (∀ st, st ∈ Topo.steps l → Topo.BEdge (· ∈ L) st.1 st.2) →
      (∃ g, (a, g) ∈ (blabsL L o : List (Cell × FP m s))) →
      ∃ g, (b, g) ∈ (blabsL L o : List (Cell × FP m s)) := by
    intro l
    induction l with
    | nil => intro a b ha; simp at ha
    | cons c l ih =>
      intro a b ha hb hst hab
      simp only [List.head?_cons, Option.some.injEq] at ha
      subst ha
      cases l with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hb
        subst hb
        exact hab
      | cons d l =>
        have hcd := hst (c, d) (by rw [Topo.steps_cons_cons]; exact List.mem_cons_self)
        obtain ⟨g, hg⟩ := hab
        have hdb : d ∈ bptsL L := (mem_bptsL L d).mpr
          (isBoundaryPoint_iff.mpr (Topo.BEdge.right hcd))
        have hd := lclose_step hg hdb (h := bmove c d g) (by unfold bstepF; rw [ite_eq_left hcd])
        exact ih d b rfl (by rw [List.getLast?_cons_cons] at hb; exact hb)
          (fun st hs => hst st (by rw [Topo.steps_cons_cons]; exact List.mem_cons_of_mem _ hs)) hd
  obtain ⟨l, h1, h2, h3⟩ := Topo.exists_boundary_path hD (isBoundaryPoint_iff.mp ho)
    (isBoundaryPoint_iff.mp hp)
  obtain ⟨g, hg⟩ := hentry l o (x, y) h1 h2 h3 ⟨FP.one, sub_lclose List.mem_cons_self⟩
  obtain ⟨g', hl, hg'⟩ := lookupE_some hg
  have hβ : betaL (m := m) (s := s) L o (x, y) = g' := by unfold betaL; rw [hl]; rfl
  rw [hβ]
  exact lwalk_blabsL L o _ hg'

/-! ### Short rows -/

/-- The length of the row of `L` that starts at the cell `(c.1 + k, c.2)`, counted from `k`,
with `fuel` steps. -/
def rowLenAux (L : List Cell) (c : Cell) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k => if (c.1 + k, c.2) ∈ L then rowLenAux L c fuel (k + 1) else k

/-- The number of consecutive cells of `L` from the cell `c` to the east. -/
def rowLen (L : List Cell) (c : Cell) : Nat := rowLenAux L c (2 * absBound L + 2) 0

theorem rowLenAux_spec (L : List Cell) (c : Cell) :
    ∀ fuel k : Nat, (∀ k' : Nat, k' < k → (c.1 + (k' : Int), c.2) ∈ L) →
      (∀ k' : Nat, k' < rowLenAux L c fuel k → (c.1 + (k' : Int), c.2) ∈ L) ∧
      (rowLenAux L c fuel k < k + fuel → (c.1 + (rowLenAux L c fuel k : Int), c.2) ∉ L) ∧
      k ≤ rowLenAux L c fuel k ∧ rowLenAux L c fuel k ≤ k + fuel := by
  intro fuel
  induction fuel with
  | zero => intro k hk; exact ⟨hk, fun h => by unfold rowLenAux at h; omega, by
      unfold rowLenAux; omega, by unfold rowLenAux; omega⟩
  | succ fuel ih =>
    intro k hk
    by_cases hin : (c.1 + k, c.2) ∈ L
    · have e : rowLenAux L c (fuel + 1) k = rowLenAux L c fuel (k + 1) := by
        rw [rowLenAux, ite_eq_left hin]
      rw [e]
      obtain ⟨a1, a2, a3, a4⟩ := ih (k + 1) (fun k' hk' => by
        by_cases h : k' < k
        · exact hk k' h
        · rw [show k' = k by omega]; exact hin)
      exact ⟨a1, fun h => a2 (by omega), by omega, by omega⟩
    · have e : rowLenAux L c (fuel + 1) k = k := by
        rw [rowLenAux, ite_eq_right hin]
      rw [e]
      exact ⟨hk, fun _ => hin, Nat.le_refl _, by omega⟩

/-- For a cell `c` of `L` without a cell of `L` to its west, `c` starts a row of `rowLen L c`
cells. -/
theorem isRow_rowLen {L : List Cell} {c : Cell} (hc : c ∈ L) (hw : (c.1 - 1, c.2) ∉ L) :
    IsRow (· ∈ L) c.1 c.2 (rowLen L c) := by
  obtain ⟨a1, a2, _, a4⟩ := rowLenAux_spec L c (2 * absBound L + 2) 0 (fun k' h => by omega)
  refine ⟨a1, hw, ?_⟩
  unfold rowLen
  by_cases hlt : rowLenAux L c (2 * absBound L + 2) 0 < 0 + (2 * absBound L + 2)
  · exact a2 hlt
  · intro hin
    have h1 := inSq_absBound hc
    have h2 := inSq_absBound hin
    unfold InSq at h1 h2
    dsimp only at h1 h2
    omega

/-- A row of `L` has the length computed by `rowLen`. -/
theorem rowLen_of_isRow {L : List Cell} {x y : Int} {ℓ : Nat} (h : IsRow (· ∈ L) x y ℓ)
    (hℓ : 0 < ℓ) : rowLen L (x, y) = ℓ := by
  have hc : ((x, y) : Cell) ∈ L := by
    have := h.1 0 hℓ
    rwa [show x + ((0 : Nat) : Int) = x by omega] at this
  obtain ⟨a1, a2, _, a4⟩ := rowLenAux_spec L (x, y) (2 * absBound L + 2) 0 (fun k' h => by omega)
  have hb := (isRow_rowLen hc (by exact h.2.1)).2.2
  unfold rowLen at hb ⊢
  dsimp only at a1 hb
  apply Nat.le_antisymm
  · apply Classical.byContradiction
    intro hgt
    exact h.2.2 (a1 ℓ (by omega))
  · apply Classical.byContradiction
    intro hlt
    exact hb (h.1 _ (by omega))

/-- A short row of `L`: a row with `w m` cells, `1 ≤ w < r`, if there is one. -/
def shortRowL (m r : Nat) (L : List Cell) : Option (Int × Int × Nat) :=
  L.findSome? (fun c => if (c.1 - 1, c.2) ∈ L then none else
    if rowLen L c % m = 0 ∧ 1 ≤ rowLen L c / m ∧ rowLen L c / m < r then
      some (c.1, c.2, rowLen L c / m) else none)

theorem shortRowL_some {m r : Nat} {L : List Cell} {x y : Int} {w : Nat}
    (h : shortRowL m r L = some (x, y, w)) : 1 ≤ w ∧ w < r ∧ IsRow (· ∈ L) x y (w * m) := by
  obtain ⟨c, hc, hf⟩ := List.exists_of_findSome?_eq_some h
  by_cases hw : (c.1 - 1, c.2) ∈ L
  · rw [ite_eq_left hw] at hf; cases hf
  · rw [ite_eq_right hw] at hf
    by_cases hk : rowLen L c % m = 0 ∧ 1 ≤ rowLen L c / m ∧ rowLen L c / m < r
    · rw [ite_eq_left hk] at hf
      cases hf
      refine ⟨hk.2.1, hk.2.2, ?_⟩
      rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hk.1)]
      exact isRow_rowLen hc hw
    · rw [ite_eq_right hk] at hf; cases hf

theorem shortRowL_none {m r : Nat} {L : List Cell} (hm : 1 ≤ m) (h : shortRowL m r L = none) :
    ∀ x y w, 1 ≤ w → w < r → ¬ IsRow (· ∈ L) x y (w * m) := by
  intro x y w hw1 hw2 hrow
  have hpos : 0 < w * m := Nat.mul_pos (by omega) (by omega)
  have hc : ((x, y) : Cell) ∈ L := by
    have := hrow.1 0 hpos
    rwa [show x + ((0 : Nat) : Int) = x by omega] at this
  have := (List.findSome?_eq_none_iff.mp h) (x, y) hc
  dsimp only at this
  rw [ite_eq_right hrow.2.1, rowLen_of_isRow hrow hpos, Nat.mul_div_cancel _ (by omega),
    ite_eq_left ⟨Nat.mul_mod_left _ _, hw1, hw2⟩] at this
  cases this

/-! ### The point of greatest height -/

/-- An element of `d :: l` where `β` has the greatest height. -/
def argmaxL {m s : Nat} (β : Cell → FP m s) : List Cell → Cell → Cell
  | [], d => d
  | p :: l, d => argmaxL β l (if (β d).len < (β p).len then p else d)

theorem argmaxL_spec {m s : Nat} (β : Cell → FP m s) :
    ∀ (l : List Cell) (d : Cell), (∀ p, p ∈ d :: l → (β p).len ≤ (β (argmaxL β l d)).len) ∧
      argmaxL β l d ∈ d :: l := by
  intro l
  induction l with
  | nil => intro d; exact ⟨fun p hp => by rw [List.mem_singleton.mp hp]; exact Nat.le_refl _,
      List.mem_cons_self⟩
  | cons q l ih =>
    intro d
    obtain ⟨h1, h2⟩ := ih (if (β d).len < (β q).len then q else d)
    refine ⟨fun p hp => ?_, ?_⟩
    · unfold argmaxL
      rcases List.mem_cons.mp hp with rfl | hp
      · by_cases hlt : (β p).len < (β q).len
        · have := h1 q (by rw [ite_eq_left hlt]; exact List.mem_cons_self)
          omega
        · exact h1 p (by rw [ite_eq_right hlt]; exact List.mem_cons_self)
      · rcases List.mem_cons.mp hp with rfl | hp
        · by_cases hlt : (β d).len < (β p).len
          · exact h1 p (by rw [ite_eq_left hlt]; exact List.mem_cons_self)
          · have := h1 d (by rw [ite_eq_right hlt]; exact List.mem_cons_self)
            omega
        · exact h1 p (List.mem_cons_of_mem _ hp)
    · unfold argmaxL
      rcases List.mem_cons.mp h2 with h | h
      · rw [h]
        by_cases hlt : (β d).len < (β q).len
        · rw [ite_eq_left hlt]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [ite_eq_right hlt]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

end Tiling.Rect2
