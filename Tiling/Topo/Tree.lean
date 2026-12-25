module

public import Tiling.Topo.Separation
import Lean.Elab.Tactic.Omega

/-!
# The rows of a region form a tree

The graph whose vertices are the rows of a region and whose edges are the pairs of rows that
overlap is a tree. The statement is given in the form that serves for inductions and for
dynamic programming from a root: the rows of a region can be listed, starting with any given
row, so that every row other than the first overlaps exactly one earlier row, its parent
(`exists_rowOrder`).

* `TreeOrder l`: the rows of the list `l` are added one at a time, and every row other than the
  first overlaps exactly one of the rows before it. By positions: `TreeOrder.exists_parent` and
  `treeOrder_of_getElem`.
* `IsRowOrder S rows`: the list `rows` enumerates the rows of `S` without repetition in a tree
  order.
* `exists_rowOrder`: a region has a tree order of its rows that starts with any given row; and
  `exists_columnOrder` for the columns, the rows of the transposed region.

The proof first lists the rows so that every row overlaps some earlier row (`ChainOrder`),
which is possible because the region is connected. The cells of the rows before a row `r` then
form a connected set that avoids `r`, and since `r` separates the rows that overlap it, only
one of them occurs before `r`.
-/

@[expose] public section

namespace Tiling.Topo

open Tiling

/-- The cells of the runs of a list. -/
def cover (l : List Row) (c : Cell) : Prop := ∃ r, r ∈ l ∧ r.Mem c

/-- The cells of a list of runs with one more run at its end. -/
theorem cover_append (l : List Row) (r : Row) (c : Cell) :
    cover (l ++ [r]) c ↔ cover l c ∨ r.Mem c := by
  constructor
  · rintro ⟨s, hs, hc⟩
    rcases List.mem_append.mp hs with hs | hs
    · exact Or.inl ⟨s, hs, hc⟩
    · rw [List.mem_singleton] at hs; subst hs; exact Or.inr hc
  · rintro (⟨s, hs, hc⟩ | hc)
    · exact ⟨s, List.mem_append_left _ hs, hc⟩
    · exact ⟨r, List.mem_append_right _ (List.mem_singleton.mpr rfl), hc⟩

/-- The cells of a list with a single run. -/
theorem cover_singleton (r : Row) (c : Cell) : cover [r] c ↔ r.Mem c := by
  constructor
  · rintro ⟨s, hs, hc⟩
    rw [List.mem_singleton] at hs; subst hs; exact hc
  · exact fun hc => ⟨r, List.mem_singleton.mpr rfl, hc⟩

/-- **A tree order.** The rows of the list are added one at a time, and every row other than
the first overlaps exactly one of the rows before it, its parent. -/
inductive TreeOrder : List Row → Prop where
  | single (r : Row) : TreeOrder [r]
  | snoc {l : List Row} {r p : Row} (h : TreeOrder l) (hp : p ∈ l) (hov : Overlap r p)
      (huniq : ∀ t, t ∈ l → Overlap r t → t = p) : TreeOrder (l ++ [r])

/-- A chain order: every row of the list other than the first overlaps some row before it. -/
inductive ChainOrder : List Row → Prop where
  | single (r : Row) : ChainOrder [r]
  | snoc {l : List Row} {r p : Row} (h : ChainOrder l) (hp : p ∈ l) (hov : Overlap r p) :
      ChainOrder (l ++ [r])

/-- A tree order is a chain order. -/
theorem TreeOrder.chainOrder {l : List Row} (h : TreeOrder l) : ChainOrder l := by
  induction h with
  | single r => exact .single r
  | snoc _ hp hov _ ih => exact .snoc ih hp hov

/-- A chain order has at least one row. -/
theorem ChainOrder.ne_nil {l : List Row} (h : ChainOrder l) : l ≠ [] := by
  cases h with
  | single r => simp
  | snoc _ _ _ => simp

/-- A tree order has at least one row. -/
theorem TreeOrder.ne_nil {l : List Row} (h : TreeOrder l) : l ≠ [] := h.chainOrder.ne_nil

/-- **A tree order of the rows of a set.** The list enumerates the rows of `S` without
repetition, and every row other than the first overlaps exactly one earlier row. -/
def IsRowOrder (S : Cell → Prop) (rows : List Row) : Prop :=
  rows.Nodup ∧ (∀ r, r ∈ rows ↔ IsRowOf S r) ∧ TreeOrder rows

/-! ## Tree orders by positions -/

/-- In a tree order, the row at a position `i > 0` overlaps a row at an earlier position `j`,
and every earlier row that it overlaps is this row. -/
theorem TreeOrder.exists_parent {l : List Row} (h : TreeOrder l) (i : Nat) (hi : i < l.length)
    (h0 : 0 < i) :
    ∃ j, ∃ hj : j < i, Overlap l[i] l[j] ∧ ∀ k (hk : k < i), Overlap l[i] l[k] → l[k] = l[j] := by
  induction h generalizing i with
  | single r => simp at hi; omega
  | @snoc l r p h hp hov huniq ih =>
    by_cases hil : i < l.length
    · obtain ⟨j, hj, h1, h2⟩ := ih i hil h0
      refine ⟨j, hj, ?_, ?_⟩
      · rw [List.getElem_append_left hil, List.getElem_append_left (by omega)]
        exact h1
      · intro k hk
        rw [List.getElem_append_left hil, List.getElem_append_left (by omega),
          List.getElem_append_left (by omega)]
        exact h2 k hk
    · have hil' : i = l.length := by simp at hi; omega
      subst hil'
      obtain ⟨j, hj, hjp⟩ := List.getElem_of_mem hp
      have e : (l ++ [r])[l.length] = r := by
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp
      refine ⟨j, hj, ?_, ?_⟩
      · rw [e, List.getElem_append_left hj, hjp]
        exact hov
      · intro k hk
        rw [e, List.getElem_append_left hk, List.getElem_append_left hj, hjp]
        exact fun hk' => huniq _ (List.getElem_mem hk) hk'

/-- A nonempty list in which the row at every position `i > 0` overlaps exactly one of the rows
at earlier positions is a tree order. -/
theorem treeOrder_of_getElem {l : List Row} (hne : l ≠ [])
    (h : ∀ i (hi : i < l.length), 0 < i →
      ∃ j, ∃ hj : j < i, Overlap l[i] l[j] ∧ ∀ k (hk : k < i), Overlap l[i] l[k] → l[k] = l[j]) :
    TreeOrder l := by
  have hpos : 0 < l.length := List.length_pos_iff.mpr hne
  have key : ∀ n, n + 1 ≤ l.length → TreeOrder (l.take (n + 1)) := by
    intro n
    induction n with
    | zero =>
      intro _
      have : l.take 1 = [l[0]] := by
        rw [List.take_add_one]
        simp [List.getElem?_eq_getElem hpos]
      rw [this]
      exact .single _
    | succ n ih =>
      intro hn
      have hn' : n + 1 < l.length := by omega
      have e : l.take (n + 1 + 1) = l.take (n + 1) ++ [l[n + 1]] := by
        rw [List.take_add_one (i := n + 1)]
        simp [List.getElem?_eq_getElem hn']
      rw [e]
      obtain ⟨j, hj, h1, h2⟩ := h (n + 1) hn' (by omega)
      refine .snoc (ih (by omega)) (p := l[j]) ?_ h1 ?_
      · exact List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
      · intro t ht
        obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp ht
        exact h2 k (by omega)
  have := key (l.length - 1) (by omega)
  have e : l.length - 1 + 1 = l.length := by omega
  rw [e, List.take_length] at this
  exact this

/-- A nonempty prefix of a tree order is a tree order. -/
theorem TreeOrder.take {l : List Row} (h : TreeOrder l) {n : Nat} (hn : 0 < n) :
    TreeOrder (l.take n) := by
  induction h with
  | single r =>
    have : [r].take n = [r] := List.take_of_length_le (by simp; omega)
    rw [this]
    exact .single r
  | @snoc l r p h hp hov huniq ih =>
    by_cases hnl : n ≤ l.length
    · rw [List.take_append_of_le_length hnl]
      exact ih
    · have : (l ++ [r]).take n = l ++ [r] := List.take_of_length_le (by simp; omega)
      rw [this]
      exact .snoc h hp hov huniq

/-- **The last row of a tree order is a leaf.** If a tree order has at least two rows, the rows
before the last form a tree order, and the last row overlaps exactly one of them. -/
theorem TreeOrder.snoc_inv {l : List Row} {r : Row} (h : TreeOrder (l ++ [r])) (hl : l ≠ []) :
    TreeOrder l ∧ ∃ p, p ∈ l ∧ Overlap r p ∧ ∀ t, t ∈ l → Overlap r t → t = p := by
  generalize hm : l ++ [r] = m at h
  cases h with
  | single r' =>
    exfalso
    have hlen := congrArg List.length hm
    simp only [List.length_append, List.length_singleton] at hlen
    exact hl (List.eq_nil_of_length_eq_zero (by omega))
  | @snoc l' r' p h hp hov huniq =>
    obtain ⟨e1, e2⟩ := List.append_inj' hm rfl
    simp only [List.cons.injEq, and_true] at e2
    subst e1; subst e2
    exact ⟨h, p, hp, hov, huniq⟩

/-! ## Chain orders -/

/-- The cells of the rows of a chain order form a connected set. -/
theorem ChainOrder.connected {l : List Row} (h : ChainOrder l) (hne : ∀ r, r ∈ l → r.x0 ≤ r.x1) :
    Connected (cover l) := by
  induction h with
  | single r =>
    intro c d hc hd
    rw [cover_singleton] at hc hd
    exact (Row.joined r hc hd).mono (fun e he => (cover_singleton r e).mpr he)
  | @snoc l r p h hp hov ih =>
    have hl := ih (fun s hs => hne s (List.mem_append_left _ hs))
    have hr := hne r (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have hp0 := hne p (List.mem_append_left _ hp)
    obtain ⟨hy, h1, h2⟩ := hov
    have ha : cover l (max r.x0 p.x0, p.y) :=
      ⟨p, hp, rfl, by dsimp only; omega, by dsimp only; omega⟩
    have hb : r.Mem (max r.x0 p.x0, r.y) := ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
    have hadj : Adjacent (max r.x0 p.x0, p.y) (max r.x0 p.x0, r.y) := by
      unfold Adjacent; dsimp only; omega
    have hrconn : Connected r.Mem := fun c d hc hd => Row.joined r hc hd
    exact connected_congr (fun c => (cover_append l r c).symm)
      (connected_union hl hrconn ha hb hadj)

/-- **Growing a chain order.** Let `P` be a property of runs that holds for finitely many runs
only, and suppose that every list of runs with the property that contains `root` and misses a
run with the property can be extended: there is a run with the property outside the list that
overlaps a run of the list. Then the runs with the property can be listed without repetition,
starting with `root`, so that every other run overlaps some earlier run. -/
theorem exists_chainOrder_of_extend (P : Row → Prop) (all : List Row) (hall : ∀ r, P r → r ∈ all)
    {root : Row} (hroot : P root)
    (hext : ∀ l : List Row, root ∈ l → (∀ r, r ∈ l → P r) → ∀ r', P r' → r' ∉ l →
      ∃ e p, P e ∧ e ∉ l ∧ p ∈ l ∧ Overlap e p) :
    ∃ l, ChainOrder l ∧ l.Nodup ∧ l.head? = some root ∧ ∀ r, r ∈ l ↔ P r := by
  have key : ∀ n : Nat, ∃ l, ChainOrder l ∧ l.Nodup ∧ l.head? = some root ∧
      (∀ r, r ∈ l → P r) ∧ ((∀ r, P r → r ∈ l) ∨ n < l.length) := by
    intro n
    induction n with
    | zero =>
      refine ⟨[root], .single root, by simp, rfl, ?_, Or.inr (by simp)⟩
      intro r hr
      rw [List.mem_singleton] at hr
      rw [hr]; exact hroot
    | succ n ih =>
      obtain ⟨l, hch, hnd, hhead, hrows, hor⟩ := ih
      by_cases hall' : ∀ r, P r → r ∈ l
      · exact ⟨l, hch, hnd, hhead, hrows, Or.inl hall'⟩
      · have hlen : n < l.length := hor.resolve_left hall'
        have hmiss : ∃ r, P r ∧ r ∉ l := by
          apply Classical.byContradiction
          intro hno
          apply hall'
          intro r hr
          apply Classical.byContradiction
          intro hrl
          exact hno ⟨r, hr, hrl⟩
        obtain ⟨r', hr', hr'l⟩ := hmiss
        have hrootl : root ∈ l := by
          cases l with
          | nil => simp at hhead
          | cons a l =>
            simp only [List.head?_cons, Option.some.injEq] at hhead
            rw [hhead]; exact List.mem_cons_self ..
        obtain ⟨e, p, he, hel, hp, hov⟩ := hext l hrootl hrows r' hr' hr'l
        refine ⟨l ++ [e], .snoc hch hp hov, ?_, ?_, ?_, Or.inr ?_⟩
        · refine List.nodup_append.mpr ⟨hnd, by simp, ?_⟩
          intro a ha b hb
          rw [List.mem_singleton] at hb
          rw [hb]
          rintro rfl
          exact hel ha
        · cases l with
          | nil => simp at hhead
          | cons a l => exact hhead
        · intro r hr
          rcases List.mem_append.mp hr with h | h
          · exact hrows r h
          · rw [List.mem_singleton] at h; rw [h]; exact he
        · simp only [List.length_append, List.length_singleton]; omega
  obtain ⟨l, hch, hnd, hhead, hrows, hor⟩ := key all.length
  refine ⟨l, hch, hnd, hhead, fun r => ⟨hrows r, ?_⟩⟩
  rcases hor with h | h
  · exact h r
  · exfalso
    have := length_le_of_nodup hnd all (fun r hr => hall r (hrows r hr))
    omega

/-- **A chain order of all rows.** The rows of a region can be listed without repetition,
starting with any given row, so that every other row overlaps some earlier row. -/
theorem exists_chainOrder {R : Cell → Prop} (hR : IsRegion R) {root : Row}
    (hroot : IsRowOf R root) :
    ∃ l, ChainOrder l ∧ l.Nodup ∧ l.head? = some root ∧ ∀ r, r ∈ l ↔ IsRowOf R r := by
  obtain ⟨_, hfin, hconn, _⟩ := hR
  obtain ⟨all, _, hall⟩ := exists_rows_list hfin
  apply exists_chainOrder_of_extend (IsRowOf R) all (fun r hr => (hall r).mpr hr) hroot
  intro l hrootl hrows r' hr' hr'l
  -- a path from the root to the missing row leaves the rows of the list
  have hrm : root.Mem (root.x0, root.y) := ⟨rfl, Int.le_refl _, hroot.1⟩
  have hr'm : r'.Mem (r'.x0, r'.y) := ⟨rfl, Int.le_refl _, hr'.1⟩
  have hc' : ¬ cover l (r'.x0, r'.y) := by
    rintro ⟨s, hs, hsm⟩
    have := (hrows s hs).eq_of_mem hr' hsm hr'm
    rw [this] at hs
    exact hr'l hs
  have hpath := hconn _ _ (hroot.mem hrm) (hr'.mem hr'm)
  obtain ⟨d, e, hd, he, hRe, hadj⟩ :=
    Joined.exists_frontier (cover l) hpath ⟨root, hrootl, hrm⟩ hc'
  obtain ⟨p, hp, hdp⟩ := hd
  obtain ⟨r'', hr'', her''⟩ := exists_row hfin hRe
  have hr''l : r'' ∉ l := fun h => he ⟨r'', h, her''⟩
  rcases (hrows p hp).eq_or_overlap hr'' hdp her'' hadj with heq | hov
  · rw [heq] at hp; exact absurd hp hr''l
  · exact ⟨r'', p, hr'', hr''l, hp, hov.symm⟩

/-- **A chain order of rows of a region is a tree order.** The rows before a row `r` form a
connected set that avoids `r`, and `r` separates the rows that overlap it. -/
theorem ChainOrder.treeOrder {R : Cell → Prop} (hR : IsRegion R) {l : List Row}
    (h : ChainOrder l) (hnd : l.Nodup) (hrows : ∀ r, r ∈ l → IsRowOf R r) : TreeOrder l := by
  induction h with
  | single r => exact .single r
  | @snoc l r p h hp hov ih =>
    have hnd' := List.nodup_append.mp hnd
    have hrows' : ∀ s, s ∈ l → IsRowOf R s := fun s hs => hrows s (List.mem_append_left _ hs)
    have hr : IsRowOf R r := hrows r (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have hrl : r ∉ l := fun hrl => hnd'.2.2 r hrl r (List.mem_singleton.mpr rfl) rfl
    refine .snoc (ih hnd'.1 hrows') hp hov ?_
    intro t ht hovt
    apply Classical.byContradiction
    intro hne
    have hconn := h.connected (fun s hs => (hrows' s hs).1)
    have hpR := hrows' p hp
    have htR := hrows' t ht
    have ha : p.Mem (p.x0, p.y) := ⟨rfl, Int.le_refl _, hpR.1⟩
    have hb : t.Mem (t.x0, t.y) := ⟨rfl, Int.le_refl _, htR.1⟩
    have hj := hconn _ _ ⟨p, hp, ha⟩ ⟨t, ht, hb⟩
    have hj' : Joined (fun c => R c ∧ ¬ r.Mem c) (p.x0, p.y) (t.x0, t.y) := by
      apply hj.mono
      rintro c ⟨s, hs, hc⟩
      refine ⟨(hrows' s hs).mem hc, fun hcr => ?_⟩
      have := (hrows' s hs).eq_of_mem hr hc hcr
      rw [this] at hs
      exact hrl hs
    exact rows_separated hR hr hpR htR hov hovt (fun e => hne e.symm) ha hb hj'

/-! ## The tree of rows and the tree of columns -/

/-- **The rows of a region form a tree.** The rows of a region can be listed without
repetition, starting with any given row, so that every other row overlaps exactly one earlier
row. -/
theorem exists_rowOrder {R : Cell → Prop} (hR : IsRegion R) {root : Row}
    (hroot : IsRowOf R root) : ∃ rows, rows.head? = some root ∧ IsRowOrder R rows := by
  obtain ⟨l, hch, hnd, hhead, hrows⟩ := exists_chainOrder hR hroot
  exact ⟨l, hhead, hnd, hrows, hch.treeOrder hR hnd (fun r hr => (hrows r).mp hr)⟩

/-- A region has a tree order of its rows. -/
theorem exists_rowOrder' {R : Cell → Prop} (hR : IsRegion R) : ∃ rows, IsRowOrder R rows := by
  obtain ⟨c, hc⟩ := hR.1
  obtain ⟨root, hroot, _⟩ := exists_row hR.2.1 hc
  obtain ⟨rows, _, h⟩ := exists_rowOrder hR hroot
  exact ⟨rows, h⟩

/-- **The columns of a region form a tree.** The columns of a region, which are the rows of
the transposed region, can be listed without repetition, starting with any given column, so
that every other column overlaps exactly one earlier column. -/
theorem exists_columnOrder {R : Cell → Prop} (hR : IsRegion R) {root : Row}
    (hroot : IsColumnOf R root) :
    ∃ cols, cols.head? = some root ∧ IsRowOrder (transpose R) cols :=
  exists_rowOrder (isRegion_transpose hR) hroot

/-! ## Consequences of a tree order -/

/-- The rows of a tree order of a finite set cover the set exactly. -/
theorem IsRowOrder.cover_iff {S : Cell → Prop} {rows : List Row} (h : IsRowOrder S rows)
    (hfin : ∃ cells : List Cell, ∀ c, S c → c ∈ cells) (c : Cell) : cover rows c ↔ S c := by
  constructor
  · rintro ⟨r, hr, hc⟩
    exact ((h.2.1 r).mp hr).mem hc
  · intro hc
    obtain ⟨r, hr, hcr⟩ := exists_row hfin hc
    exact ⟨r, (h.2.1 r).mpr hr, hcr⟩

/-- In a tree order of the rows of a set, the row at a position `i > 0` overlaps exactly one
row at an earlier position. -/
theorem IsRowOrder.exists_parent {S : Cell → Prop} {rows : List Row} (h : IsRowOrder S rows)
    (i : Nat) (hi : i < rows.length) (h0 : 0 < i) :
    ∃ j, ∃ hj : j < i, Overlap rows[i] rows[j] ∧
      ∀ k (hk : k < i), Overlap rows[i] rows[k] → k = j := by
  obtain ⟨j, hj, h1, h2⟩ := h.2.2.exists_parent i hi h0
  refine ⟨j, hj, h1, fun k hk hov => ?_⟩
  have e := h2 k hk hov
  exact h.1.eq_of_getElem_eq (by omega) (by omega) e

end Tiling.Topo
