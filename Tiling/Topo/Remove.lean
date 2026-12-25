module

public import Tiling.Topo.Rows
public import Tiling.Rect.Defs
import Lean.Elab.Tactic.Omega

/-!
# Removing a connected set that touches the outside

Let `D` be a region and `Q` a connected set of cells one of which is adjacent to a cell outside
`D`. Then every component of `D` without `Q` is a region (`isRegion_component_diff`), and a
rectangle that lies in `D` without `Q`, like every connected set, lies in one component
(`rect_subset_component`).

The reason: the complement of `D` without `Q` consists of the complement of `D` and of `Q`,
and it is connected because `Q` touches the outside. For a finite set with connected
complement every component is a region (`isRegion_component`): a cell of another component is
joined to the complement by a straight walk that stays in its own component until it leaves
the set.
-/

@[expose] public section

namespace Tiling.Topo

open Tiling

/-- The component of the cell `c` in the set `S`: the cells that are joined to `c` within `S`.
It is empty if `c` does not belong to `S`. -/
def Component (S : Cell → Prop) (c : Cell) : Cell → Prop := fun d => S c ∧ Joined S c d

section component

variable {S : Cell → Prop}

/-- The cells of a component of `S` belong to `S`. -/
theorem Component.mem {c d : Cell} (h : Component S c d) : S d := h.2.mem h.1

/-- A cell of `S` lies in its own component. -/
theorem component_self {c : Cell} (h : S c) : Component S c c := ⟨h, .refl c⟩

/-- Lying in the component of a cell is a symmetric relation. -/
theorem Component.symm {c d : Cell} (h : Component S c d) : Component S d c :=
  ⟨h.mem, h.2.symm h.1⟩

/-- Lying in the component of a cell is a transitive relation. -/
theorem Component.trans {c d e : Cell} (h₁ : Component S c d) (h₂ : Component S d e) :
    Component S c e := ⟨h₁.1, h₁.2.trans h₂.2⟩

/-- A cell of `S` adjacent to a cell of a component belongs to the component: cells of
different components are not adjacent. -/
theorem Component.adjacent {c d e : Cell} (h : Component S c d) (hadj : Adjacent d e)
    (he : S e) : Component S c e := ⟨h.1, .step h.2 hadj he⟩

/-- A component is connected. -/
theorem connected_component (S : Cell → Prop) (c : Cell) : Connected (Component S c) := by
  have key : ∀ d e, Component S c d → Joined S d e → Joined (Component S c) d e := by
    intro d e hd hj
    induction hj with
    | refl => exact .refl _
    | @step e' e'' path adj mem ih =>
      exact .step ih adj ⟨hd.1, (hd.2.trans path).step adj mem⟩
  intro d e hd he
  exact key d e hd ((hd.symm.trans he).2)

/-- **A connected set lies in one component.** If a connected subset of `S` has a cell in a
component of `S`, all its cells lie in this component. -/
theorem component_of_connected {T : Cell → Prop} (hT : Connected T) (hTS : ∀ d, T d → S d)
    {c d e : Cell} (hd : T d) (hcd : Component S c d) (he : T e) : Component S c e :=
  ⟨hcd.1, hcd.2.trans ((hT d e hd he).mono hTS)⟩

/-- From a cell of a finite set, a straight walk to the north leaves the set: there is a
first cell outside the set, and the cells before it belong to the set. -/
theorem exists_exit_north (hfin : ∃ cells : List Cell, ∀ c, S c → c ∈ cells) {d : Cell}
    (hd : S d) :
    ∃ k : Nat, ¬ S (d.1, d.2 - (k + 1 : Nat)) ∧ ∀ j : Nat, j ≤ k → S (d.1, d.2 - j) := by
  obtain ⟨cells, hcells⟩ := hfin
  obtain ⟨M, hM⟩ := exists_bound cells
  have hbd : ∀ e, S e → -M < e.2 := fun e he => (hM e (hcells e he)).2.2.1
  obtain ⟨k, hk, hk'⟩ := exists_last (fun i => ∀ j : Nat, j ≤ i → S (d.1, d.2 - j))
    (fun j hj => by
      have : j = 0 := by omega
      subst this
      simpa using hd)
    (d.2 + M).toNat (by
      intro h
      have h1 := hbd _ (h (d.2 + M).toNat (Nat.le_refl _))
      have h2 := hbd d hd
      dsimp only at h1
      omega)
  refine ⟨k, fun hs => hk' (fun j hj => ?_), hk⟩
  by_cases hjk : j ≤ k
  · exact hk j hjk
  · have : j = k + 1 := by omega
    rw [this]; exact hs

/-- **Components of a finite set with connected complement are regions.** -/
theorem isRegion_component (hfin : ∃ cells : List Cell, ∀ c, S c → c ∈ cells)
    (hcompl : Connected (fun c => ¬ S c)) {c : Cell} (hc : S c) : IsRegion (Component S c) := by
  refine ⟨⟨c, component_self hc⟩, ?_, connected_component S c, ?_⟩
  · obtain ⟨cells, hcells⟩ := hfin
    exact ⟨cells, fun d hd => hcells d hd.mem⟩
  · -- every cell outside the component is joined, outside the component, to a cell outside `S`
    have key : ∀ d, ¬ Component S c d →
        ∃ e, ¬ S e ∧ Joined (fun x => ¬ Component S c x) d e := by
      intro d hd
      by_cases hdS : S d
      · obtain ⟨k, hk, hlt⟩ := exists_exit_north hfin hdS
        refine ⟨_, hk, joined_north (fun x => ¬ Component S c x) d.1 d.2 (k + 1) ?_⟩
        intro i h1 h2 hci
        by_cases hik : i = k + 1
        · rw [hik] at hci; exact hk hci.mem
        · have hj := joined_north S d.1 d.2 i (fun i' _ h2' => hlt i' (by omega))
          exact hd (hci.trans (Component.symm ⟨hdS, hj⟩))
      · exact ⟨d, hdS, .refl d⟩
    intro d e hd he
    obtain ⟨d', hd', hdd'⟩ := key d hd
    obtain ⟨e', he', hee'⟩ := key e he
    have h1 : Joined (fun x => ¬ Component S c x) d' e' :=
      (hcompl d' e' hd' he').mono (fun x hx hcx => hx hcx.mem)
    exact (hdd'.trans h1).trans (hee'.symm he)

end component

/-- **Removing a connected set that touches the outside.** Let `D` be a region and `Q` a
connected set of cells one of which is adjacent to a cell outside `D`. Then every component of
the set of cells of `D` outside `Q` is a region. -/
theorem isRegion_component_diff {D Q : Cell → Prop} (hD : IsRegion D) (hQ : Connected Q)
    {q o : Cell} (hq : Q q) (ho : ¬ D o) (hqo : Adjacent q o) {c : Cell} (hc : D c ∧ ¬ Q c) :
    IsRegion (Component (fun x => D x ∧ ¬ Q x) c) := by
  apply isRegion_component _ _ hc
  · obtain ⟨cells, hcells⟩ := hD.2.1
    exact ⟨cells, fun x hx => hcells x hx.1⟩
  · have hu := connected_union hD.2.2.2 hQ ho hq hqo.symm
    refine connected_congr (fun x => ?_) hu
    constructor
    · rintro (h | h) ⟨h1, h2⟩
      · exact h h1
      · exact h2 h
    · intro h
      by_cases hx : D x
      · exact Or.inr (Classical.byContradiction fun hq' => h ⟨hx, hq'⟩)
      · exact Or.inl hx

/-- A rectangle is connected. -/
theorem connected_rect (w h : Nat) (p : Cell) : Connected (InRect w h p) := by
  intro c d hc hd
  unfold InRect at hc hd
  have h1 : Joined (InRect w h p) (c.1, c.2) (d.1, c.2) := by
    apply joined_row
    intro x hx1 hx2
    unfold InRect
    dsimp only
    omega
  have h2 : Joined (InRect w h p) (d.1, c.2) (d.1, d.2) := by
    apply joined_col
    intro y hy1 hy2
    unfold InRect
    dsimp only
    omega
  exact h1.trans h2

/-- **No rectangle lies in two components.** A rectangle that is contained in a set `S` and
has a cell in a component of `S` lies in this component. In particular this holds for the
components of a region without a connected set. -/
theorem rect_subset_component {S : Cell → Prop} {w h : Nat} {p : Cell}
    (hS : ∀ d, InRect w h p d → S d) {c d e : Cell} (hd : InRect w h p d)
    (hcd : Component S c d) (he : InRect w h p e) : Component S c e :=
  component_of_connected (connected_rect w h p) hS hd hcd he

end Tiling.Topo
