module

public import Tiling.Rect2.GenLabel
public import Tiling.Rect2.GenCoset
import Lean.Elab.Tactic.Omega

/-!
# Heights of the unit edges of a labeled tiling

Let `λ` be a labeling of a tiling of `D` in `G₁ = ⟨H, V | H^m = V^s = 1⟩`. Along an edge of the
tiling that leads from `p` to the east, `λ(p + (1, 0)) = λ(p) H`, so both ends lie in the coset
`λ(p)⟨H⟩`: this horizontal node of the tree of cosets is the *node of the edge*. In the same way
a vertical edge of the tiling has the vertical node `λ(p)⟨V⟩` of either end. The *height* of an
edge is the height of its node (`htE`, `htN`), for a root of the kind `ρ`.

* Along a straight run of edges of the tiling the labels are `λ(p) H^i` or `λ(p) V^j`
  (`IsLabeling.hrun`, `IsLabeling.vrun`), so all edges of the run have one node; the sides of a
  tile are such runs (`tEdgeE_bottom`, `tEdgeE_top`, `tEdgeN_left`, `tEdgeN_right`).
* At a point where a horizontal and a vertical edge of the tiling meet, for example at a corner
  of a tile, the two nodes contain `λ(p)` and are adjacent; their heights differ by one.
* An *exterior edge* has exactly one of its two cells in `D` (`ExtE`, `ExtN`); it is an edge of
  every tiling. A nonempty finite set has a point where an exterior horizontal edge and an
  exterior vertical edge meet, so some exterior edge has positive height (`exists_ext_pos`).
* The heights of horizontal edges are even and those of vertical edges odd for the root `⟨H⟩`
  (`htE_parity`, `htN_parity`); hence all exterior edges of the largest height have the same
  orientation.
* On a horizontal run whose node has positive height, the *low* abscissas, at which the label is
  the low element of the node, form one class modulo `m` (`isLow_run`).

The labeled tilings by `R = m × n` and `T = r × s` with a labeling in the first group are the
values of `LabTiling`.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-- A tiling of `D` by `R = m × n` and `T = r × s` together with a labeling in the first group
`G₁ = ⟨H, V | H^m = V^s = 1⟩`. -/
structure LabTiling (m n r s : Nat) (D : Cell → Prop) where
  /-- The tiles. -/
  placed : List (Nat × Nat × Cell)
  /-- The labels in the first group. -/
  lam : Cell → FP m s
  /-- The tiles form a tiling of `D`. -/
  tiling : IsRectTiling (genSizes m n r s) D placed
  /-- The labels form a labeling of the tiling. -/
  label : IsLabeling D placed lam

/-- The tiling with its labeling in the first group. -/
def GTiling.toLab {m n r s : Nat} {D : Cell → Prop} (T : GTiling m n r s D) :
    LabTiling m n r s D :=
  ⟨T.placed, T.lam₁, T.tiling, T.label₁⟩

/-- The east edge at `(x, y)` is an *exterior edge* of `D`: exactly one of the cells `(x, y)`
and `(x, y - 1)` belongs to `D`. -/
def ExtE (D : Cell → Prop) (x y : Int) : Prop :=
  (D (x, y) ∧ ¬ D (x, y - 1)) ∨ (¬ D (x, y) ∧ D (x, y - 1))

/-- The north edge at `(x, y)` is an *exterior edge* of `D`: exactly one of the cells `(x, y)`
and `(x - 1, y)` belongs to `D`. -/
def ExtN (D : Cell → Prop) (x y : Int) : Prop :=
  (D (x, y) ∧ ¬ D (x - 1, y)) ∨ (¬ D (x, y) ∧ D (x - 1, y))

/-- The height of the east edge at `(x, y)`: the height of the node `λ(x, y)⟨H⟩`. -/
def htE {m s : Nat} (ρ : Bool) (lam : Cell → FP m s) (x y : Int) : Nat :=
  height ρ (nodeOf true (lam (x, y)))

/-- The height of the north edge at `(x, y)`: the height of the node `λ(x, y)⟨V⟩`. -/
def htN {m s : Nat} (ρ : Bool) (lam : Cell → FP m s) (x y : Int) : Nat :=
  height ρ (nodeOf false (lam (x, y)))

variable {sizes : List (Nat × Nat)} {D : Cell → Prop} {placed : List (Nat × Nat × Cell)}

/-! ### Edges of a tiling -/

/-- Two cells of which one lies in a tile and the other does not are not in one tile. -/
theorem not_sameTile (hT : IsRectTiling sizes D placed) {t : Nat × Nat × Cell} (ht : t ∈ placed)
    {c c' : Cell} (hc : Covers t c) (hc' : ¬ Covers t c') : ¬ SameTile placed c c' := by
  rintro ⟨t', ht', h1, h2⟩
  have e := tiling_eq_of_covers hT ht' ht h1 hc
  rw [e] at h2
  exact hc' h2

theorem not_sameTile' (hT : IsRectTiling sizes D placed) {t : Nat × Nat × Cell} (ht : t ∈ placed)
    {c c' : Cell} (hc : ¬ Covers t c) (hc' : Covers t c') : ¬ SameTile placed c c' := by
  rintro ⟨t', ht', h1, h2⟩
  have e := tiling_eq_of_covers hT ht' ht h2 hc'
  rw [e] at h1
  exact hc h1

theorem tEdgeE_of_ext (hT : IsRectTiling sizes D placed) {x y : Int} (h : ExtE D x y) :
    TEdgeE D placed x y := by
  refine ⟨h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2), ?_⟩
  rintro ⟨t, ht, h1, h2⟩
  rcases h with h | h
  · exact h.2 (tiling_mem hT ht h2)
  · exact h.1 (tiling_mem hT ht h1)

theorem tEdgeN_of_ext (hT : IsRectTiling sizes D placed) {x y : Int} (h : ExtN D x y) :
    TEdgeN D placed x y := by
  refine ⟨h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2), ?_⟩
  rintro ⟨t, ht, h1, h2⟩
  rcases h with h | h
  · exact h.2 (tiling_mem hT ht h2)
  · exact h.1 (tiling_mem hT ht h1)

/-- The edges of the bottom side of a tile are edges of the tiling. -/
theorem tEdgeE_bottom (hT : IsRectTiling sizes D placed) {t : Nat × Nat × Cell} (ht : t ∈ placed)
    (hh : 0 < t.2.1) {x : Int} (h1 : t.2.2.1 ≤ x) (h2 : x < t.2.2.1 + t.1) :
    TEdgeE D placed x t.2.2.2 :=
  ⟨Or.inl (tiling_mem hT ht (by unfold Covers InRect; dsimp only; omega)),
    not_sameTile hT ht (by unfold Covers InRect; dsimp only; omega)
      (by unfold Covers InRect; dsimp only; omega)⟩

/-- The edges of the top side of a tile are edges of the tiling. -/
theorem tEdgeE_top (hT : IsRectTiling sizes D placed) {t : Nat × Nat × Cell} (ht : t ∈ placed)
    (hh : 0 < t.2.1) {x : Int} (h1 : t.2.2.1 ≤ x) (h2 : x < t.2.2.1 + t.1) :
    TEdgeE D placed x (t.2.2.2 + t.2.1) :=
  ⟨Or.inr (tiling_mem hT ht (by unfold Covers InRect; dsimp only; omega)),
    not_sameTile' hT ht (by unfold Covers InRect; dsimp only; omega)
      (by unfold Covers InRect; dsimp only; omega)⟩

/-- The edges of the left side of a tile are edges of the tiling. -/
theorem tEdgeN_left (hT : IsRectTiling sizes D placed) {t : Nat × Nat × Cell} (ht : t ∈ placed)
    (hw : 0 < t.1) {y : Int} (h1 : t.2.2.2 ≤ y) (h2 : y < t.2.2.2 + t.2.1) :
    TEdgeN D placed t.2.2.1 y :=
  ⟨Or.inl (tiling_mem hT ht (by unfold Covers InRect; dsimp only; omega)),
    not_sameTile hT ht (by unfold Covers InRect; dsimp only; omega)
      (by unfold Covers InRect; dsimp only; omega)⟩

/-- The edges of the right side of a tile are edges of the tiling. -/
theorem tEdgeN_right (hT : IsRectTiling sizes D placed) {t : Nat × Nat × Cell} (ht : t ∈ placed)
    (hw : 0 < t.1) {y : Int} (h1 : t.2.2.2 ≤ y) (h2 : y < t.2.2.2 + t.2.1) :
    TEdgeN D placed (t.2.2.1 + t.1) y :=
  ⟨Or.inr (tiling_mem hT ht (by unfold Covers InRect; dsimp only; omega)),
    not_sameTile' hT ht (by unfold Covers InRect; dsimp only; omega)
      (by unfold Covers InRect; dsimp only; omega)⟩

/-! ### Labels along runs -/

variable {a b : Nat} {lam : Cell → FP a b}

/-- The labels along a horizontal run of edges of the tiling. -/
theorem IsLabeling.hrun (hl : IsLabeling D placed lam) {y x₀ x₁ : Int}
    (h : ∀ x, x₀ ≤ x → x < x₁ → TEdgeE D placed x y) :
    ∀ x, x₀ ≤ x → x ≤ x₁ → lam (x, y) = (lam (x₀, y)).hz (x - x₀) := by
  have key : ∀ k : Nat, x₀ + k ≤ x₁ → lam (x₀ + k, y) = (lam (x₀, y)).hz k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [show x₀ + ((0 : Nat) : Int) = x₀ by omega, show ((0 : Nat) : Int) = 0 by rfl, FP.hz_zero]
    | succ k ih =>
      intro hk
      have h1 := hl.east (x₀ + k) y (h (x₀ + k) (by omega) (by omega))
      rw [ih (by omega), FP.hz_add] at h1
      rw [show x₀ + ((k + 1 : Nat) : Int) = x₀ + k + 1 by omega,
        show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega]
      exact h1
  intro x hx0 hx1
  have h2 := key (x - x₀).toNat (by omega)
  rw [show x₀ + (((x - x₀).toNat : Nat) : Int) = x by omega,
    show (((x - x₀).toNat : Nat) : Int) = x - x₀ by omega] at h2
  exact h2

/-- The labels along a vertical run of edges of the tiling. -/
theorem IsLabeling.vrun (hl : IsLabeling D placed lam) {x y₀ y₁ : Int}
    (h : ∀ y, y₀ ≤ y → y < y₁ → TEdgeN D placed x y) :
    ∀ y, y₀ ≤ y → y ≤ y₁ → lam (x, y) = (lam (x, y₀)).vz (y - y₀) := by
  have key : ∀ k : Nat, y₀ + k ≤ y₁ → lam (x, y₀ + k) = (lam (x, y₀)).vz k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [show y₀ + ((0 : Nat) : Int) = y₀ by omega, show ((0 : Nat) : Int) = 0 by rfl, FP.vz_zero]
    | succ k ih =>
      intro hk
      have h1 := hl.north x (y₀ + k) (h (y₀ + k) (by omega) (by omega))
      rw [ih (by omega), FP.vz_add] at h1
      rw [show y₀ + ((k + 1 : Nat) : Int) = y₀ + k + 1 by omega,
        show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega]
      exact h1
  intro y hy0 hy1
  have h2 := key (y - y₀).toNat (by omega)
  rw [show y₀ + (((y - y₀).toNat : Nat) : Int) = y by omega,
    show (((y - y₀).toNat : Nat) : Int) = y - y₀ by omega] at h2
  exact h2

/-- The two ends of a horizontal edge of the tiling have the same horizontal node. -/
theorem IsLabeling.nodeE (hl : IsLabeling D placed lam) {x y : Int} (h : TEdgeE D placed x y) :
    nodeOf true (lam (x + 1, y)) = nodeOf true (lam (x, y)) := by
  rw [hl.east x y h]; exact nodeOf_hz _ 1

/-- The two ends of a vertical edge of the tiling have the same vertical node. -/
theorem IsLabeling.nodeN (hl : IsLabeling D placed lam) {x y : Int} (h : TEdgeN D placed x y) :
    nodeOf false (lam (x, y + 1)) = nodeOf false (lam (x, y)) := by
  rw [hl.north x y h]; exact nodeOf_vz _ 1

/-! ### Exterior edges -/

open Classical in
/-- A nonempty finite set has a cell whose lower and left neighbors are not in the set: its
lowest cell, and among the lowest cells the leftmost one. -/
theorem exists_lowest_cell (hfin : ∃ cells : List Cell, ∀ c, D c → c ∈ cells)
    (hne : ∃ c, D c) : ∃ c, D c ∧ ¬ D (c.1, c.2 - 1) ∧ ¬ D (c.1 - 1, c.2) := by
  obtain ⟨cells, hcells⟩ := hfin
  obtain ⟨c₀, hc₀⟩ := hne
  let L := cells.filter (fun c => decide (D c))
  have hmem : ∀ c, D c → c ∈ c₀ :: L := fun c hc =>
    List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hcells c hc, decide_eq_true hc⟩)
  have hD : ∀ c, c ∈ c₀ :: L → D c := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hc₀
    · exact of_decide_eq_true (List.mem_filter.mp hc).2
  refine ⟨lowest c₀ L, hD _ (lowest_mem c₀ L), fun h => ?_, fun h => ?_⟩
  · exact not_before_lowest c₀ L _ (hmem _ h) (Or.inl (by dsimp only; omega))
  · exact not_before_lowest c₀ L _ (hmem _ h) (Or.inr ⟨rfl, by dsimp only; omega⟩)

/-- **Some exterior edge has positive height.** At the lower left corner of the lowest cell (the
leftmost among the lowest cells) an exterior horizontal edge and an exterior vertical edge meet;
their nodes contain the label of the corner and are adjacent, so one of them has positive
height. -/
theorem exists_ext_pos {m s : Nat} (ρ : Bool) (lam : Cell → FP m s)
    (hfin : ∃ cells : List Cell, ∀ c, D c → c ∈ cells) (hne : ∃ c, D c) :
    ∃ x y, (ExtE D x y ∧ 0 < htE ρ lam x y) ∨ (ExtN D x y ∧ 0 < htN ρ lam x y) := by
  obtain ⟨c, hc, h1, h2⟩ := exists_lowest_cell hfin hne
  refine ⟨c.1, c.2, ?_⟩
  rcases height_adj ρ true (lam (c.1, c.2)) with h | h
  · right
    refine ⟨Or.inl ⟨hc, h2⟩, ?_⟩
    unfold htN
    exact (show height ρ (nodeOf false (lam (c.1, c.2))) = _ from h) ▸ Nat.succ_pos _
  · left
    refine ⟨Or.inl ⟨hc, h1⟩, ?_⟩
    unfold htE
    unfold IsLow at h
    omega

/-! ### Parity -/

/-- For the root `⟨H⟩` (`ρ = true`) the horizontal edges have even heights; for the root `⟨V⟩`
they have odd heights. -/
theorem htE_parity {m s : Nat} (ρ : Bool) (lam : Cell → FP m s) (x y : Int) :
    htE ρ lam x y % 2 = if ρ = true then 0 else 1 := by
  unfold htE
  rw [height_parity]
  cases ρ <;> rfl

/-- For the root `⟨H⟩` (`ρ = true`) the vertical edges have odd heights; for the root `⟨V⟩`
they have even heights. -/
theorem htN_parity {m s : Nat} (ρ : Bool) (lam : Cell → FP m s) (x y : Int) :
    htN ρ lam x y % 2 = if ρ = true then 1 else 0 := by
  unfold htN
  rw [height_parity]
  cases ρ <;> rfl

/-- **All exterior edges of a given height have the same orientation.** -/
theorem not_htE_eq_htN {m s : Nat} (ρ : Bool) (lam : Cell → FP m s) (x y x' y' : Int) :
    htE ρ lam x y ≠ htN ρ lam x' y' := by
  intro e
  have h1 := htE_parity ρ lam x y
  have h2 := htN_parity ρ lam x' y'
  rw [e] at h1
  cases ρ <;> simp at h1 h2 <;> omega

/-! ### Low abscissas -/

/-- **Low abscissas.** Let the east edges at `(x, y)` for `x₀ ≤ x < x₁` be edges of the tiling,
and let their node have positive height. Then the abscissa `x` with `x₀ ≤ x ≤ x₁` is *low*, that
is `λ(x, y)` is the low element of the node, if and only if `x ≡ x₀ - e (mod m)`, where `H^e` is
the last syllable of `λ(x₀, y)` (`e = 0` if `λ(x₀, y)` does not end with `H`). -/
theorem isLow_run {m s : Nat} {lam : Cell → FP m s} (hl : IsLabeling D placed lam) {ρ : Bool}
    (hm : 0 < m) {y x₀ x₁ : Int} (h : ∀ x, x₀ ≤ x → x < x₁ → TEdgeE D placed x y)
    (hpos : 0 < htE ρ lam x₀ y) {x : Int} (h0 : x₀ ≤ x) (h1 : x ≤ x₁) :
    IsLow ρ true (lam (x, y)) ↔ (m : Int) ∣ x - x₀ + FP.lastExp true (lam (x₀, y)) := by
  rw [hl.hrun h x h0 h1]
  exact isLow_hz_iff_lastExp hm hpos (x - x₀)

/-- **Low ordinates.** Let the north edges at `(x, y)` for `y₀ ≤ y < y₁` be edges of the tiling,
and let their node have positive height. Then the ordinate `y` with `y₀ ≤ y ≤ y₁` is low, that is
`λ(x, y)` is the low element of the node, if and only if `y ≡ y₀ - e (mod s)`, where `V^e` is the
last syllable of `λ(x, y₀)` (`e = 0` if `λ(x, y₀)` does not end with `V`). -/
theorem isLow_vrun {m s : Nat} {lam : Cell → FP m s} (hl : IsLabeling D placed lam) {ρ : Bool}
    (hs : 0 < s) {x y₀ y₁ : Int} (h : ∀ y, y₀ ≤ y → y < y₁ → TEdgeN D placed x y)
    (hpos : 0 < htN ρ lam x y₀) {y : Int} (h0 : y₀ ≤ y) (h1 : y ≤ y₁) :
    IsLow ρ false (lam (x, y)) ↔ (s : Int) ∣ y - y₀ + FP.lastExp false (lam (x, y₀)) := by
  rw [hl.vrun h y h0 h1]
  exact isLow_vz_iff_lastExp hs hpos (y - y₀)

/-! ### Tiles of a labeled tiling -/

namespace LabTiling

variable {m n r s : Nat} (T : LabTiling m n r s D)

/-- Every tile is a copy of `R = m × n` or of `T = r × s`. -/
theorem tile_cases {t : Nat × Nat × Cell} (ht : t ∈ T.placed) :
    (t.1 = m ∧ t.2.1 = n) ∨ (t.1 = r ∧ t.2.1 = s) := by
  have := tiling_size T.tiling ht
  simp only [genSizes, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
  exact this

/-- The tile that contains a cell of `D`. -/
theorem cover {c : Cell} (hc : D c) : ∃ t, t ∈ T.placed ∧ Covers t c := tiling_cover T.tiling hc

end LabTiling

end Tiling.Rect2
