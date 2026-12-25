module

public import Tiling.Rect2.Basic
import Lean.Elab.Tactic.Omega

/-!
# Components of a set of cells

The component of a cell `c` in a set `S` consists of the cells of `S` that are joined to `c`
within `S`. This file proves:

* `isRegion_comp`: if `S` is finite and its complement is connected, every component of `S` is
  a region. The proof walks north from a cell of another component until it leaves `S`; so
  every other component is joined to the complement of `S`.
* `isRegion_comp_diff`: if `D` is a region and `Q` is a connected set with a cell adjacent to a
  cell outside `D`, the components of `D` minus `Q` are regions (the lemma on removing a
  connected set that touches the outside).
* `tileable_iff_comp`: a finite set has a tiling exactly if each of its components has one,
  because a rectangle is connected and therefore lies in one component.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-- The component of the cell `c` in the set `S`: the cells joined to `c` within `S`, provided
that `c` belongs to `S` (otherwise the component is empty). -/
def comp (S : Cell → Prop) (c : Cell) (d : Cell) : Prop := S c ∧ Joined S c d

theorem comp_mem {S : Cell → Prop} {c d : Cell} (h : comp S c d) : S d :=
  h.2.mem h.1

theorem comp_self {S : Cell → Prop} {c : Cell} (h : S c) : comp S c c := ⟨h, .refl c⟩

theorem comp_symm {S : Cell → Prop} {c d : Cell} (h : comp S c d) : comp S d c :=
  ⟨comp_mem h, h.2.symm h.1⟩

theorem comp_trans {S : Cell → Prop} {c d e : Cell} (h₁ : comp S c d) (h₂ : comp S d e) :
    comp S c e :=
  ⟨h₁.1, h₁.2.trans h₂.2⟩

/-- Two cells of one component have the same component. -/
theorem comp_eq {S : Cell → Prop} {c d : Cell} (h : comp S c d) (e : Cell) :
    comp S c e ↔ comp S d e :=
  ⟨fun h' => comp_trans (comp_symm h) h', fun h' => comp_trans h h'⟩

/-- A cell of `S` adjacent to a cell of a component belongs to the component. -/
theorem comp_adj {S : Cell → Prop} {c d e : Cell} (h : comp S c d) (hadj : Adjacent d e)
    (he : S e) : comp S c e :=
  ⟨h.1, .step h.2 hadj he⟩

/-- A path within `S` from a cell of a component stays in the component. -/
theorem comp_of_joined {S : Cell → Prop} {c d e : Cell} (h : comp S c d) (hj : Joined S d e) :
    comp S c e := by
  induction hj with
  | refl => exact h
  | step _ adj mem ih => exact comp_adj ih adj mem

theorem joined_comp {S : Cell → Prop} {c d e : Cell} (hd : comp S c d) (hj : Joined S d e) :
    Joined (comp S c) d e := by
  induction hj with
  | refl => exact .refl _
  | @step x y _ adj mem ih => exact .step ih adj (comp_adj (comp_of_joined hd ‹_›) adj mem)

theorem connected_comp (S : Cell → Prop) (c : Cell) : Connected (comp S c) := by
  intro d e hd he
  exact joined_comp hd ((comp_symm hd).2.trans he.2)

/-! ### Finite sets and first exits -/

/-- A set of cells is finite: it is contained in the set of elements of a list. -/
def IsFinite (S : Cell → Prop) : Prop := ∃ cells : List Cell, ∀ c, S c → c ∈ cells

/-- An upper bound of the second coordinates of the cells of a list. -/
def yMax (cells : List Cell) : Int := cells.foldr (fun c m => max c.2 m) 0

theorem le_yMax {cells : List Cell} {c : Cell} (h : c ∈ cells) : c.2 ≤ yMax cells := by
  induction cells with
  | nil => simp at h
  | cons d l ih =>
    unfold yMax
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Int.le_max_left _ _
    · exact Int.le_trans (ih h) (Int.le_max_right _ _)

/-- The least natural number without a property, if there is one. -/
theorem exists_first (P : Nat → Prop) (h : ∃ k, ¬ P k) : ∃ k, ¬ P k ∧ ∀ j, j < k → P j := by
  obtain ⟨k, hk⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hall : ∀ j, j < k → P j
    · exact ⟨k, hk, hall⟩
    · have : ∃ j, j < k ∧ ¬ P j := by
        apply Classical.byContradiction
        intro hne
        apply hall
        intro j hj
        apply Classical.byContradiction
        intro hPj
        exact hne ⟨j, hj, hPj⟩
      obtain ⟨j, hj, hPj⟩ := this
      exact ih j hj hPj

/-- From a cell of a finite set, a walk to the north reaches a cell outside the set; the cells
before it belong to the set. -/
theorem exists_exit_north {S : Cell → Prop} (hfin : IsFinite S) (d : Cell) :
    ∃ k : Nat, ¬ S (d.1, d.2 + k) ∧ ∀ j : Nat, j < k → S (d.1, d.2 + j) := by
  obtain ⟨cells, hcells⟩ := hfin
  apply exists_first (fun k : Nat => S (d.1, d.2 + k))
  refine ⟨(yMax cells - d.2 + 1).toNat, fun hs => ?_⟩
  have := le_yMax (hcells _ hs)
  dsimp only at this
  omega

/-! ### Components are regions -/

/-- If `S` is finite and its complement is connected, every component of `S` is a region. -/
theorem isRegion_comp {S : Cell → Prop} (hfin : IsFinite S)
    (hconn : Connected (fun c => ¬ S c)) {c : Cell} (hc : S c) : IsRegion (comp S c) := by
  refine ⟨⟨c, comp_self hc⟩, ?_, connected_comp S c, ?_⟩
  · obtain ⟨cells, hcells⟩ := hfin
    exact ⟨cells, fun d hd => hcells d (comp_mem hd)⟩
  · -- every cell outside the component is joined to a cell outside `S`
    have key : ∀ d, ¬ comp S c d → ∃ e, ¬ S e ∧ Joined (fun x => ¬ comp S c x) d e := by
      intro d hd
      by_cases hdS : S d
      · obtain ⟨k, hk, hlt⟩ := exists_exit_north hfin d
        have hwalk := joined_south (fun x => ¬ comp S c x) d.1 d.2 k (by
          intro i h1 h2 hci
          by_cases hik : i = k
          · rw [hik] at hci; exact hk (comp_mem hci)
          · have hj := joined_south S d.1 d.2 i (fun i' _ h2' => hlt i' (by omega))
            have hpath : comp S d (d.1, d.2 + i) := ⟨hdS, hj⟩
            exact hd (comp_trans hci (comp_symm hpath)))
        exact ⟨(d.1, d.2 + k), hk, hwalk⟩
      · exact ⟨d, hdS, .refl d⟩
    intro d e hd he
    obtain ⟨d', hd', hdd'⟩ := key d hd
    obtain ⟨e', he', hee'⟩ := key e he
    have h1 : Joined (fun x => ¬ comp S c x) d' e' :=
      (hconn d' e' hd' he').mono (fun x hx hcx => hx (comp_mem hcx))
    exact (hdd'.trans h1).trans (hee'.symm he)

/-- The union of a connected set and a connected set that has a cell adjacent to one of its
cells is connected. -/
theorem connected_union {A B : Cell → Prop} (hA : Connected A) (hB : Connected B)
    {a b : Cell} (ha : A a) (hb : B b) (hab : Adjacent a b) :
    Connected (fun x => A x ∨ B x) := by
  have hAU : ∀ x y, Joined A x y → Joined (fun x => A x ∨ B x) x y :=
    fun x y h => h.mono (fun _ h => Or.inl h)
  have hBU : ∀ x y, Joined B x y → Joined (fun x => A x ∨ B x) x y :=
    fun x y h => h.mono (fun _ h => Or.inr h)
  have hab' : Joined (fun x => A x ∨ B x) a b := .step (.refl a) hab (Or.inr hb)
  have hba' : Joined (fun x => A x ∨ B x) b a := .step (.refl b) hab.symm (Or.inl ha)
  intro x y hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hAU _ _ (hA x y hx hy)
  · exact (hAU _ _ (hA x a hx ha)).trans (hab'.trans (hBU _ _ (hB b y hb hy)))
  · exact (hBU _ _ (hB x b hx hb)).trans (hba'.trans (hAU _ _ (hA a y ha hy)))
  · exact hBU _ _ (hB x y hx hy)

/-- **Removing a connected set that touches the outside.** Let `D` be a region and `Q` a
connected set with a cell adjacent to a cell outside `D`. Then every component of the cells of
`D` outside `Q` is a region. -/
theorem isRegion_comp_diff {D Q : Cell → Prop} (hD : IsRegion D) (hQ : Connected Q)
    {q o : Cell} (hq : Q q) (ho : ¬ D o) (hqo : Adjacent q o) {c : Cell}
    (hc : D c ∧ ¬ Q c) : IsRegion (comp (fun x => D x ∧ ¬ Q x) c) := by
  apply isRegion_comp _ _ hc
  · obtain ⟨cells, hcells⟩ := hD.2.1
    exact ⟨cells, fun x hx => hcells x hx.1⟩
  · have hu := connected_union hD.2.2.2 hQ ho hq hqo.symm
    intro x y hx hy
    have hx' : ¬ D x ∨ Q x := by
      by_cases h : D x
      · exact Or.inr (Classical.byContradiction fun hq => hx ⟨h, hq⟩)
      · exact Or.inl h
    have hy' : ¬ D y ∨ Q y := by
      by_cases h : D y
      · exact Or.inr (Classical.byContradiction fun hq => hy ⟨h, hq⟩)
      · exact Or.inl h
    exact (hu x y hx' hy').mono (fun z hz hz' => by
      rcases hz with hz | hz
      · exact hz hz'.1
      · exact hz'.2 hz)

/-! ### Tilings split along components -/

/-- A rectangle is connected. -/
theorem joined_rect (w h : Nat) (p c d : Cell) (hc : InRect w h p c) (hd : InRect w h p d) :
    Joined (InRect w h p) c d := by
  unfold InRect at hc hd
  -- walk along the row of `c` to the column of `d`, then along the column
  have row : Joined (InRect w h p) c (d.1, c.2) := by
    by_cases hle : c.1 ≤ d.1
    · have := joined_east (InRect w h p) c.1 c.2 (d.1 - c.1).toNat (by
        intro i h1 h2; unfold InRect; dsimp only; omega)
      have e : (c.1 + ((d.1 - c.1).toNat : Int), c.2) = (d.1, c.2) := by
        congr 1; omega
      rw [e] at this
      exact this
    · have := joined_west (InRect w h p) c.1 c.2 (c.1 - d.1).toNat (by
        intro i h1 h2; unfold InRect; dsimp only; omega)
      have e : (c.1 - ((c.1 - d.1).toNat : Int), c.2) = (d.1, c.2) := by
        congr 1; omega
      rw [e] at this
      exact this
  have col : Joined (InRect w h p) (d.1, c.2) d := by
    by_cases hle : c.2 ≤ d.2
    · have := joined_south (InRect w h p) d.1 c.2 (d.2 - c.2).toNat (by
        intro i h1 h2; unfold InRect; dsimp only; omega)
      have e : (d.1, c.2 + ((d.2 - c.2).toNat : Int)) = d := by
        ext <;> dsimp only <;> omega
      rw [e] at this
      exact this
    · have := joined_north (InRect w h p) d.1 c.2 (c.2 - d.2).toNat (by
        intro i h1 h2; unfold InRect; dsimp only; omega)
      have e : (d.1, c.2 - ((c.2 - d.2).toNat : Int)) = d := by
        ext <;> dsimp only <;> omega
      rw [e] at this
      exact this
  exact row.trans col

/-- A tile of a tiling of `S` that meets a component of `S` lies in it. -/
theorem comp_of_tile {sizes : List (Nat × Nat)} {S : Cell → Prop}
    {placed : List (Nat × Nat × Cell)} (h : IsRectTiling sizes S placed) {t : Nat × Nat × Cell}
    (ht : t ∈ placed) {c d e : Cell} (hd : comp S c d) (hdt : Covers t d) (het : Covers t e) :
    comp S c e := by
  have hj := joined_rect _ _ _ d e hdt het
  exact comp_of_joined hd (hj.mono (fun x hx => tiling_mem h ht hx))

/-- A tiling of a set restricts to a tiling of each component. -/
theorem tileable_comp {sizes : List (Nat × Nat)} {S : Cell → Prop} (h : Tileable sizes S)
    (c : Cell) : Tileable sizes (comp S c) := by
  classical
  obtain ⟨placed, hp⟩ := h
  refine ⟨_, tiling_congr (tiling_filter hp
    (fun t => decide (∃ d, Covers t d ∧ comp S c d))) (fun e => ?_)⟩
  constructor
  · rintro ⟨t, ht, hP, he⟩
    simp only [decide_eq_true_eq] at hP
    obtain ⟨d, hdt, hd⟩ := hP
    exact comp_of_tile hp ht hd hdt he
  · intro he
    obtain ⟨t, ht, het⟩ := tiling_cover hp (comp_mem he)
    exact ⟨t, ht, by simp only [decide_eq_true_eq]; exact ⟨e, het, he⟩, het⟩

/-- **Tilings split along components.** A finite set has a tiling exactly if each of its
components has one. -/
theorem tileable_iff_comp {sizes : List (Nat × Nat)} {S : Cell → Prop} (hfin : IsFinite S) :
    Tileable sizes S ↔ ∀ c, S c → Tileable sizes (comp S c) := by
  constructor
  · intro h c _
    exact tileable_comp h c
  · intro h
    obtain ⟨cells, hcells⟩ := hfin
    have key : ∀ l : List Cell, Tileable sizes (fun d => ∃ c, c ∈ l ∧ comp S c d) := by
      intro l
      induction l with
      | nil => exact tileable_of_empty _ _ (fun d ⟨_, hc, _⟩ => by simp at hc)
      | cons c l ih =>
        by_cases hin : ∃ c', c' ∈ l ∧ comp S c' c
        · refine ih.congr (fun d => ⟨fun ⟨c', hc', hd⟩ => ⟨c', List.mem_cons_of_mem _ hc', hd⟩,
            fun ⟨c'', hc'', hd⟩ => ?_⟩)
          rcases List.mem_cons.mp hc'' with rfl | hc''
          · obtain ⟨c', hc', hcc⟩ := hin
            exact ⟨c', hc', comp_trans hcc hd⟩
          · exact ⟨c'', hc'', hd⟩
        · by_cases hcS : S c
          · refine Tileable.union (h c hcS) ih ?_ ?_
            · intro d hd ⟨c', hc', hd'⟩
              exact hin ⟨c', hc', comp_trans hd' (comp_symm hd)⟩
            · intro d
              constructor
              · rintro ⟨c', hc', hd⟩
                rcases List.mem_cons.mp hc' with rfl | hc'
                · exact Or.inl hd
                · exact Or.inr ⟨c', hc', hd⟩
              · rintro (hd | ⟨c', hc', hd⟩)
                · exact ⟨c, List.mem_cons_self, hd⟩
                · exact ⟨c', List.mem_cons_of_mem _ hc', hd⟩
          · refine ih.congr (fun d => ⟨fun ⟨c', hc', hd⟩ =>
              ⟨c', List.mem_cons_of_mem _ hc', hd⟩, fun ⟨c'', hc'', hd⟩ => ?_⟩)
            rcases List.mem_cons.mp hc'' with rfl | hc''
            · exact absurd hd.1 hcS
            · exact ⟨c'', hc'', hd⟩
    refine (key cells).congr (fun d => ⟨fun ⟨c, _, hd⟩ => comp_mem hd, fun hd => ?_⟩)
    exact ⟨d, hcells d hd, comp_self hd⟩

end Tiling.Rect2
