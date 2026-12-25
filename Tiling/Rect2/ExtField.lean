module

public import Tiling.Rect2.GenTiling
public import Tiling.Rect2.ExtWords
import Lean.Elab.Tactic.Omega

/-!
# The second group: normalized labels and readings on cell columns

Let `T` be a labeled tiling of a set `D` by `R = m × n` and `T = r × s` (`GTiling`), with the
second labeling `λ₂` in `G₂ = ⟨h, v | h^r = v^n = 1⟩` and the normalized second label
`P(x, y) = λ₂(x, y) h^(-x)` (`GTiling.norm₂`).

* Along a horizontal edge of the tiling `P` is constant (`norm₂_east`); along a vertical edge of
  the tiling at the abscissa `x` one step to the north multiplies it on the right by
  `Q_x = h^x v h^(-x)` (`norm₂_north`).
* The *reading* through a tile on a horizontal line `y` (`GTiling.tread`) is, for a tile `R`, the
  normalized label of its lower left corner (its top has the same value since `v^n = 1`), and for
  a tile `T`, the normalized label at the height `y` on its left side (its right side has the
  same value there since `h^r = 1`).
* The *reading* `p_y(q)` at the cell column `q` on the line `y` (`GTiling.pread`) is the reading
  through the tile of the cell `(q, y)`, or of the cell `(q, y - 1)` if `(q, y)` is not covered.
  The two choices agree: if both cells are covered by different tiles, the edge between them is
  a horizontal edge of the tiling and both readings are `P(q, y)` (`pread_below`).

Two consequences:

* *vertical travel* (`vtravel`): going up the column `q` from the line `Y` to the line
  `Y + s L`, the reading is multiplied by nothing inside a tile `R` and by `Q_c` per unit inside a
  tile `T` of color `c`; a complete tile `T` gives `Z_c = Q_c^s`. The result is a possible partial
  tile `T` straddling the line `Y`, at most `L` complete tiles `T`, and a possible partial tile
  `T` straddling the line `Y + s L`; if there are `L` complete tiles, there are no partial tiles and
  the complete tiles are stacked from `Y`.
* *horizontal travel* (`htravel`): along the line `y`, supported by a row of cells on one side of
  the line, the reading changes only at walls of the row (abscissas that no tile of the row
  crosses), and there by a power of `Q_x`.

Finally `row_sum`: between two walls of a row whose cells are all in `D`, the distance is
`m α + r β`.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling FP

/-- No tile of `placed` crosses the vertical line at the abscissa `x` in the row of cells `y`. -/
def NoCross (placed : List (Nat × Nat × Cell)) (x y : Int) : Prop :=
  ¬ ∃ t, t ∈ placed ∧ Covers t (x - 1, y) ∧ Covers t (x, y)

/-- No tile of `placed` straddles the horizontal line `y` at the cell column `q`. -/
def NoStraddle (placed : List (Nat × Nat × Cell)) (q y : Int) : Prop :=
  ¬ ∃ t, t ∈ placed ∧ Covers t (q, y - 1) ∧ Covers t (q, y)

theorem covers_mk {w h : Nat} {a b x y : Int} (h1 : a ≤ x) (h2 : x < a + w) (h3 : b ≤ y)
    (h4 : y < b + h) : Covers (w, h, (a, b)) (x, y) := ⟨h1, h2, h3, h4⟩

theorem covers_d {w h : Nat} {a b x y : Int} (hc : Covers (w, h, (a, b)) (x, y)) :
    a ≤ x ∧ x < a + w ∧ b ≤ y ∧ y < b + h := hc

namespace GTiling

variable {m n r s : Nat} {D : Cell → Prop} (T : GTiling m n r s D)

/-! ### Tiles -/

theorem mem_D {t : Nat × Nat × Cell} (ht : t ∈ T.placed) {c : Cell} (hc : Covers t c) : D c :=
  tiling_mem T.tiling ht hc

theorem tile_eq {t t' : Nat × Nat × Cell} (ht : t ∈ T.placed) (ht' : t' ∈ T.placed) {c : Cell}
    (hc : Covers t c) (hc' : Covers t' c) : t = t' :=
  tiling_eq_of_covers T.tiling ht ht' hc hc'

theorem exists_tile {c : Cell} (hc : D c) : ∃ t, t ∈ T.placed ∧ Covers t c :=
  tiling_cover T.tiling hc

theorem size {t : Nat × Nat × Cell} (ht : t ∈ T.placed) :
    (t.1 = m ∧ t.2.1 = n) ∨ (t.1 = r ∧ t.2.1 = s) := by
  have := tiling_size T.tiling ht
  simp only [genSizes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  exact this

/-- A tile of the tiling, written with its four parameters. -/
theorem tile_cases {t : Nat × Nat × Cell} (ht : t ∈ T.placed) :
    ∃ a b : Int, (t = (m, n, (a, b)) ∨ t = (r, s, (a, b))) := by
  obtain ⟨w, h, a, b⟩ := t
  refine ⟨a, b, ?_⟩
  rcases T.size ht with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · left; dsimp only at e1 e2; rw [e1, e2]
  · right; dsimp only at e1 e2; rw [e1, e2]

/-! ### Edges of the tiling along the sides of a tile -/

theorem edgeE_bottom {w h : Nat} {a b : Int} (ht : (w, h, (a, b)) ∈ T.placed) (hh : 0 < h)
    {x : Int} (h1 : a ≤ x) (h2 : x < a + w) : TEdgeE D T.placed x b := by
  refine ⟨Or.inl (T.mem_D ht (covers_mk h1 h2 (Int.le_refl b) (by omega))), ?_⟩
  rintro ⟨t', ht', hc1, hc2⟩
  have := T.tile_eq ht ht' (covers_mk h1 h2 (Int.le_refl b) (by omega)) hc1
  subst this
  have := covers_d hc2
  omega

theorem edgeE_top {w h : Nat} {a b : Int} (ht : (w, h, (a, b)) ∈ T.placed) (hh : 0 < h)
    {x : Int} (h1 : a ≤ x) (h2 : x < a + w) : TEdgeE D T.placed x (b + h) := by
  refine ⟨Or.inr (T.mem_D ht (covers_mk h1 h2 (by omega) (by omega))), ?_⟩
  rintro ⟨t', ht', hc1, hc2⟩
  have := T.tile_eq ht ht' (covers_mk h1 h2 (by omega) (by omega)) hc2
  subst this
  have := covers_d hc1
  omega

theorem edgeN_left {w h : Nat} {a b : Int} (ht : (w, h, (a, b)) ∈ T.placed) (hw : 0 < w)
    {y : Int} (h1 : b ≤ y) (h2 : y < b + h) : TEdgeN D T.placed a y := by
  refine ⟨Or.inl (T.mem_D ht (covers_mk (Int.le_refl a) (by omega) h1 h2)), ?_⟩
  rintro ⟨t', ht', hc1, hc2⟩
  have := T.tile_eq ht ht' (covers_mk (Int.le_refl a) (by omega) h1 h2) hc1
  subst this
  have := covers_d hc2
  omega

theorem edgeN_right {w h : Nat} {a b : Int} (ht : (w, h, (a, b)) ∈ T.placed) (hw : 0 < w)
    {y : Int} (h1 : b ≤ y) (h2 : y < b + h) : TEdgeN D T.placed (a + w) y := by
  refine ⟨Or.inr (T.mem_D ht (covers_mk (by omega) (by omega) h1 h2)), ?_⟩
  rintro ⟨t', ht', hc1, hc2⟩
  have := T.tile_eq ht ht' (covers_mk (x := a + w - 1) (y := y) (by omega) (by omega) h1 h2) hc2
  subst this
  have := covers_d hc1
  omega

/-! ### The normalized second label -/

theorem norm₂_east {x y : Int} (h : TEdgeE D T.placed x y) : T.norm₂ (x + 1) y = T.norm₂ x y := by
  unfold norm₂
  rw [T.label₂.east x y h, hz_add]
  congr 1
  omega

theorem norm₂_north {x y : Int} (h : TEdgeN D T.placed x y) :
    T.norm₂ x (y + 1) = (T.norm₂ x y).qz x 1 := by
  unfold norm₂ qz
  rw [T.label₂.north x y h, hz_add, Int.add_left_neg, hz_zero]

/-- `P` is constant along a horizontal segment of edges of the tiling. -/
theorem norm₂_row {y : Int} : ∀ (d : Nat) (x : Int), (∀ x', x ≤ x' → x' < x + d →
    TEdgeE D T.placed x' y) → T.norm₂ (x + d) y = T.norm₂ x y := by
  intro d
  induction d with
  | zero => intro x _; rw [Int.natCast_zero, Int.add_zero]
  | succ d ih =>
    intro x h
    rw [show x + ((d + 1 : Nat) : Int) = (x + d) + 1 by omega, T.norm₂_east (h _ (by omega)
      (by omega)), ih x (fun x' h1 h2 => h x' h1 (by omega))]

/-- Along a vertical segment of edges of the tiling at the abscissa `x`, `P` is multiplied by
`Q_x` per unit. -/
theorem norm₂_col {x : Int} : ∀ (d : Nat) (y : Int), (∀ y', y ≤ y' → y' < y + d →
    TEdgeN D T.placed x y') → T.norm₂ x (y + d) = (T.norm₂ x y).qz x d := by
  intro d
  induction d with
  | zero => intro y _; rw [Int.natCast_zero, Int.add_zero, qz_zero]
  | succ d ih =>
    intro y h
    rw [show y + ((d + 1 : Nat) : Int) = (y + d) + 1 by omega, T.norm₂_north (h _ (by omega)
      (by omega)), ih y (fun y' h1 h2 => h y' h1 (by omega)), qz_add]
    congr 1

theorem norm₂_bottom {w h : Nat} {a b : Int} (ht : (w, h, (a, b)) ∈ T.placed) (hh : 0 < h)
    {x : Int} (h1 : a ≤ x) (h2 : x ≤ a + w) : T.norm₂ x b = T.norm₂ a b := by
  have := T.norm₂_row (y := b) (x - a).toNat a (fun x' h3 h4 => T.edgeE_bottom ht hh h3 (by omega))
  rw [show a + ((x - a).toNat : Int) = x by omega] at this
  exact this

theorem norm₂_top {w h : Nat} {a b : Int} (ht : (w, h, (a, b)) ∈ T.placed) (hh : 0 < h)
    {x : Int} (h1 : a ≤ x) (h2 : x ≤ a + w) : T.norm₂ x (b + h) = T.norm₂ a (b + h) := by
  have := T.norm₂_row (y := b + h) (x - a).toNat a
    (fun x' h3 h4 => T.edgeE_top ht hh h3 (by omega))
  rw [show a + ((x - a).toNat : Int) = x by omega] at this
  exact this

theorem norm₂_left {w h : Nat} {a b : Int} (ht : (w, h, (a, b)) ∈ T.placed) (hw : 0 < w)
    {y : Int} (h1 : b ≤ y) (h2 : y ≤ b + h) : T.norm₂ a y = (T.norm₂ a b).qz a (y - b) := by
  have := T.norm₂_col (x := a) (y - b).toNat b (fun y' h3 h4 => T.edgeN_left ht hw h3 (by omega))
  rw [show b + ((y - b).toNat : Int) = y by omega, show (((y - b).toNat : Nat) : Int) = y - b by
    omega] at this
  exact this

theorem norm₂_right {w h : Nat} {a b : Int} (ht : (w, h, (a, b)) ∈ T.placed) (hw : 0 < w)
    {y : Int} (h1 : b ≤ y) (h2 : y ≤ b + h) :
    T.norm₂ (a + w) y = (T.norm₂ (a + w) b).qz (a + w) (y - b) := by
  have := T.norm₂_col (x := a + w) (y - b).toNat b
    (fun y' h3 h4 => T.edgeN_right ht hw h3 (by omega))
  rw [show b + ((y - b).toNat : Int) = y by omega, show (((y - b).toNat : Nat) : Int) = y - b by
    omega] at this
  exact this

/-! ### Readings -/

/-- The reading through the placed tile `t` on the horizontal line `y`: the normalized label of
the lower left corner for a tile of width different from `r`, and the normalized label at the
height `y` on the left side for a tile of width `r`. -/
def tread (t : Nat × Nat × Cell) (y : Int) : FP r n :=
  if t.1 = r then (T.norm₂ t.2.2.1 t.2.2.2).qz t.2.2.1 (y - t.2.2.2) else T.norm₂ t.2.2.1 t.2.2.2

open Classical in
/-- The reading `p_y(q)` at the cell column `q` on the horizontal line `y`: the reading through the
tile of the cell `(q, y)`, or through the tile of the cell `(q, y - 1)` if the first cell is not
covered. -/
noncomputable def pread (q y : Int) : FP r n :=
  if h : ∃ t, t ∈ T.placed ∧ Covers t (q, y) then T.tread (Classical.choose h) y
  else if h' : ∃ t, t ∈ T.placed ∧ Covers t (q, y - 1) then T.tread (Classical.choose h') y
  else FP.one

theorem tread_R (a b y : Int) (hmr : m ≠ r) : T.tread (m, n, (a, b)) y = T.norm₂ a b := by
  unfold tread
  exact ite_eq_right hmr

theorem tread_T (a b y : Int) : T.tread (r, s, (a, b)) y = (T.norm₂ a b).qz a (y - b) := by
  unfold tread
  exact ite_eq_left rfl

theorem pread_above {t : Nat × Nat × Cell} (ht : t ∈ T.placed) {q y : Int}
    (hc : Covers t (q, y)) : T.pread q y = T.tread t y := by
  have h : ∃ t, t ∈ T.placed ∧ Covers t (q, y) := ⟨t, ht, hc⟩
  unfold pread
  rw [dite_eq_left h]
  have := Classical.choose_spec h
  rw [T.tile_eq this.1 ht this.2 hc]

/-- The reading through a tile at its bottom side is `P` there. -/
theorem tread_bottom (hmr : m ≠ r) (hn : 0 < n) (hs : 0 < s) {t : Nat × Nat × Cell}
    (ht : t ∈ T.placed) {x : Int} (h1 : t.2.2.1 ≤ x) (h2 : x ≤ t.2.2.1 + t.1) :
    T.tread t t.2.2.2 = T.norm₂ x t.2.2.2 := by
  obtain ⟨a, b, rfl | rfl⟩ := T.tile_cases ht
  · rw [tread_R T a b _ hmr]
    dsimp only at h1 h2 ⊢
    exact (T.norm₂_bottom ht hn h1 h2).symm
  · rw [tread_T, Int.sub_self, qz_zero]
    dsimp only at h1 h2 ⊢
    exact (T.norm₂_bottom ht hs h1 h2).symm

/-- The reading through a tile at its top side is `P` there. -/
theorem tread_top (hmr : m ≠ r) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    {t : Nat × Nat × Cell} (ht : t ∈ T.placed) {x : Int}
    (h1 : t.2.2.1 ≤ x) (h2 : x ≤ t.2.2.1 + t.1) :
    T.tread t (t.2.2.2 + t.2.1) = T.norm₂ x (t.2.2.2 + t.2.1) := by
  obtain ⟨a, b, rfl | rfl⟩ := T.tile_cases ht
  · rw [tread_R T a b _ hmr]
    dsimp only at h1 h2 ⊢
    rw [T.norm₂_top ht hn h1 h2, T.norm₂_left ht hm (by omega) (Int.le_refl _),
      show b + (n : Int) - b = n by omega, qz_of_dvd _ _ (Int.dvd_refl _)]
  · rw [tread_T]
    dsimp only at h1 h2 ⊢
    rw [T.norm₂_top ht hs h1 h2, T.norm₂_left ht hr (by omega) (Int.le_refl _)]

theorem pread_below (hmr : m ≠ r) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    {t : Nat × Nat × Cell} (ht : t ∈ T.placed) {q y : Int} (hc : Covers t (q, y - 1)) :
    T.pread q y = T.tread t y := by
  by_cases h : ∃ t, t ∈ T.placed ∧ Covers t (q, y)
  · obtain ⟨t', ht', hc'⟩ := h
    rw [T.pread_above ht' hc']
    by_cases e : t' = t
    · rw [e]
    · -- the two tiles meet along the line `y`
      have hn1 : ¬ Covers t (q, y) := fun h' => e (T.tile_eq ht' ht hc' h')
      have hn2 : ¬ Covers t' (q, y - 1) := fun h' => e (T.tile_eq ht' ht h' hc)
      obtain ⟨w, h, a, b⟩ := t
      obtain ⟨w', h', a', b'⟩ := t'
      have c1 := covers_d hc
      have c2 := covers_d hc'
      have hb : b + h = y := by
        apply Classical.byContradiction
        intro hne
        exact hn1 (covers_mk c1.1 c1.2.1 (by omega) (by omega))
      have hb' : b' = y := by
        apply Classical.byContradiction
        intro hne
        exact hn2 (covers_mk c2.1 c2.2.1 (by omega) (by omega))
      have e1 : T.tread (w', h', a', b') y = T.norm₂ q y := by
        rw [← hb']
        exact T.tread_bottom hmr hn hs ht' (x := q) (by dsimp only; omega) (by dsimp only; omega)
      have e2 : T.tread (w, h, a, b) y = T.norm₂ q y := by
        rw [← hb]
        exact T.tread_top hmr hm hn hr hs ht (x := q) (by dsimp only; omega)
          (by dsimp only; omega)
      rw [e1, e2]
  · unfold pread
    rw [dite_eq_right h, dite_eq_left ⟨t, ht, hc⟩]
    have := Classical.choose_spec (⟨t, ht, hc⟩ : ∃ t, t ∈ T.placed ∧ Covers t (q, y - 1))
    rw [T.tile_eq this.1 ht this.2 hc]

/-- The reading through a tile on a line that meets it, expressed by `P` on one of its vertical
sides at the abscissa `x`. -/
theorem tread_side (hmr : m ≠ r) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    {t : Nat × Nat × Cell}
    (ht : t ∈ T.placed) {x y : Int} (hx : x = t.2.2.1 ∨ x = t.2.2.1 + t.1)
    (h1 : t.2.2.2 ≤ y) (h2 : y ≤ t.2.2.2 + t.2.1) :
    ∃ e : Int, T.tread t y = (T.norm₂ x y).qz x e := by
  obtain ⟨a, b, rfl | rfl⟩ := T.tile_cases ht
  · rw [tread_R T a b _ hmr]
    dsimp only at hx h1 h2
    refine ⟨-(y - b), ?_⟩
    rcases hx with rfl | rfl
    · rw [T.norm₂_left ht hm h1 h2, qz_neg]
    · rw [T.norm₂_right ht hm h1 h2, qz_neg, T.norm₂_bottom ht hn (by omega) (Int.le_refl _)]
  · rw [tread_T]
    dsimp only at hx h1 h2
    refine ⟨0, ?_⟩
    rw [qz_zero]
    rcases hx with rfl | rfl
    · rw [T.norm₂_left ht hr h1 h2]
    · rw [T.norm₂_right ht hr h1 h2, T.norm₂_bottom ht hs (by omega) (Int.le_refl _)]
      exact qz_congr_c _ (by rw [Int.add_emod_right]) _

/-- One step of horizontal travel along the line `y`, supported by the row of cells `y'`. -/
theorem hstep (hmr : m ≠ r) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    {x y y' : Int} (hy : y' = y ∨ y' = y - 1) (h1 : D (x - 1, y')) (h2 : D (x, y')) :
    T.pread x y = T.pread (x - 1) y ∨
      (NoCross T.placed x y' ∧ ∃ e, T.pread x y = (T.pread (x - 1) y).qz x e) := by
  obtain ⟨t₁, ht₁, hc₁⟩ := T.exists_tile h1
  obtain ⟨t₂, ht₂, hc₂⟩ := T.exists_tile h2
  have hp : ∀ {t} (ht : t ∈ T.placed) {q : Int} (hc : Covers t (q, y')),
      T.pread q y = T.tread t y := by
    intro t ht q hc
    rcases hy with rfl | rfl
    · exact T.pread_above ht hc
    · exact T.pread_below hmr hm hn hr hs ht hc
  by_cases e : t₁ = t₂
  · subst e
    left
    rw [hp ht₁ hc₂, hp ht₁ hc₁]
  · right
    have hnc : NoCross T.placed x y' := by
      rintro ⟨t, ht, c1, c2⟩
      exact e ((T.tile_eq ht₁ ht hc₁ c1).trans (T.tile_eq ht ht₂ c2 hc₂))
    refine ⟨hnc, ?_⟩
    obtain ⟨w₁, h₁, a₁, b₁⟩ := t₁
    obtain ⟨w₂, h₂, a₂, b₂⟩ := t₂
    have c1 := covers_d hc₁
    have c2 := covers_d hc₂
    have hr1 : a₁ + w₁ = x := by
      apply Classical.byContradiction
      intro hne
      exact hnc ⟨_, ht₁, hc₁, covers_mk (by omega) (by omega) c1.2.2.1 c1.2.2.2⟩
    have hl2 : a₂ = x := by
      apply Classical.byContradiction
      intro hne
      exact hnc ⟨_, ht₂, covers_mk (by omega) (by omega) c2.2.2.1 c2.2.2.2, hc₂⟩
    have hb1 : b₁ ≤ y ∧ y ≤ b₁ + h₁ := by rcases hy with h | h <;> omega
    have hb2 : b₂ ≤ y ∧ y ≤ b₂ + h₂ := by rcases hy with h | h <;> omega
    obtain ⟨e₁, he₁⟩ := T.tread_side hmr hm hn hr hs ht₁ (x := x) (y := y) (Or.inr hr1.symm)
      hb1.1 hb1.2
    obtain ⟨e₂, he₂⟩ := T.tread_side hmr hm hn hr hs ht₂ (x := x) (y := y) (Or.inl hl2.symm)
      hb2.1 hb2.2
    refine ⟨e₂ - e₁, ?_⟩
    rw [hp ht₂ hc₂, hp ht₁ hc₁, he₁, he₂, qz_add]
    congr 1
    omega

/-- Horizontal travel to the east along the line `y`, supported by the row of cells `y'`: the
reading changes only at walls of the row, by powers of `Q_x`. -/
theorem htravel (hmr : m ≠ r) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    {y y' : Int} (hy : y' = y ∨ y' = y - 1) (x₁ : Int) :
    ∀ (d : Nat), (∀ x, x₁ ≤ x → x ≤ x₁ + d → D (x, y')) →
      ∃ w : List (Int × Int), T.pread (x₁ + d) y = (T.pread x₁ y).qw w ∧
        (w.map (·.1)).Pairwise (· < ·) ∧
        ∀ ℓ, ℓ ∈ w → x₁ < ℓ.1 ∧ ℓ.1 ≤ x₁ + d ∧ NoCross T.placed ℓ.1 y' := by
  intro d
  induction d with
  | zero =>
    intro _
    exact ⟨[], by rw [Int.natCast_zero, Int.add_zero]; rfl, List.Pairwise.nil,
      fun ℓ h => absurd h List.not_mem_nil⟩
  | succ d ih =>
    intro hrow
    obtain ⟨w, hw1, hw2, hw3⟩ := ih (fun x h1 h2 => hrow x h1 (by omega))
    have e : x₁ + ((d + 1 : Nat) : Int) - 1 = x₁ + d := by omega
    have hD1 : D (x₁ + ((d + 1 : Nat) : Int) - 1, y') := by
      rw [e]; exact hrow _ (by omega) (by omega)
    have hD2 : D (x₁ + ((d + 1 : Nat) : Int), y') := hrow _ (by omega) (Int.le_refl _)
    rcases T.hstep hmr hm hn hr hs hy hD1 hD2 with h | ⟨hnc, e', he'⟩
    · refine ⟨w, by rw [h, e, hw1], hw2, fun ℓ hℓ => ?_⟩
      have := hw3 ℓ hℓ
      exact ⟨this.1, by omega, this.2.2⟩
    · refine ⟨w ++ [(x₁ + ((d + 1 : Nat) : Int), e')], ?_, ?_, ?_⟩
      · rw [he', e, hw1, qw_append, qw_singleton]
      · rw [List.map_append, List.pairwise_append]
        refine ⟨hw2, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb
        rw [List.map_cons, List.map_nil, List.mem_singleton] at hb
        rw [hb]
        obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp ha
        have := hw3 ℓ hℓ
        dsimp only
        omega
      · intro ℓ hℓ
        rcases List.mem_append.mp hℓ with hℓ | hℓ
        · have := hw3 ℓ hℓ
          exact ⟨this.1, by omega, this.2.2⟩
        · rw [List.mem_singleton] at hℓ
          rw [hℓ]
          exact ⟨by dsimp only; omega, Int.le_refl _, hnc⟩

/-- Horizontal travel to the west: the inverse of `htravel`. -/
theorem htravel_west (hmr : m ≠ r) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    {y y' : Int} (hy : y' = y ∨ y' = y - 1) (x₁ : Int) (d : Nat)
    (hrow : ∀ x, x₁ ≤ x → x ≤ x₁ + d → D (x, y')) :
    ∃ w : List (Int × Int), T.pread x₁ y = (T.pread (x₁ + d) y).qw w ∧
      (w.map (·.1)).Pairwise (· > ·) ∧
      ∀ ℓ, ℓ ∈ w → x₁ < ℓ.1 ∧ ℓ.1 ≤ x₁ + d ∧ NoCross T.placed ℓ.1 y' := by
  obtain ⟨w, hw1, hw2, hw3⟩ := T.htravel hmr hm hn hr hs hy x₁ d hrow
  refine ⟨qinv w, eq_qw_qinv hw1, ?_, ?_⟩
  · have e : (qinv w).map (·.1) = (w.map (·.1)).reverse := by
      unfold qinv
      rw [List.map_reverse, List.map_map]
      rfl
    rw [e, List.pairwise_reverse]
    exact hw2
  · intro ℓ hℓ
    unfold qinv at hℓ
    rw [List.mem_reverse] at hℓ
    obtain ⟨ℓ', hℓ', rfl⟩ := List.mem_map.mp hℓ
    exact hw3 ℓ' hℓ'

/-! ### Rows of tiles between two walls -/

/-- Between two walls of a row whose cells all belong to `D`, the distance is `m α + r β`. -/
theorem row_sum {y : Int} : ∀ (d : Nat) (x₁ : Int), NoCross T.placed x₁ y →
    NoCross T.placed (x₁ + d) y → (∀ x, x₁ ≤ x → x < x₁ + d → D (x, y)) →
    ∃ α β : Nat, (d : Int) = m * α + r * β := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro x₁ h1 h2 hrow
    by_cases hd : d = 0
    · exact ⟨0, 0, by rw [hd]; omega⟩
    obtain ⟨t, ht, hc⟩ := T.exists_tile (hrow x₁ (Int.le_refl _) (by omega))
    obtain ⟨a, b, et | et⟩ := T.tile_cases ht <;> subst et
    all_goals
      have c := covers_d hc
      have ha : a = x₁ := by
        apply Classical.byContradiction
        intro hne
        exact h1 ⟨_, ht, covers_mk (by omega) (by omega) c.2.2.1 c.2.2.2, hc⟩
      subst ha
    · have hw : (m : Int) ≤ d := by
        apply Classical.byContradiction
        intro hne
        exact h2 ⟨_, ht, covers_mk (by omega) (by omega) c.2.2.1 c.2.2.2,
          covers_mk (by omega) (by omega) c.2.2.1 c.2.2.2⟩
      have hnc : NoCross T.placed (a + m) y := by
        rintro ⟨t', ht', c1, c2⟩
        have := T.tile_eq ht ht' (covers_mk (by omega) (by omega) c.2.2.1 c.2.2.2) c1
        subst this
        have := covers_d c2
        omega
      obtain ⟨α, β, e⟩ := ih (d - m) (by have := c.2.1; omega) (a + m) hnc
        (by rw [show a + (m : Int) + ((d - m : Nat) : Int) = a + d by omega]; exact h2)
        (fun x hx1 hx2 => hrow x (by omega) (by omega))
      exact ⟨α + 1, β, by rw [Int.natCast_add, Int.mul_add]; omega⟩
    · have hw : (r : Int) ≤ d := by
        apply Classical.byContradiction
        intro hne
        exact h2 ⟨_, ht, covers_mk (by omega) (by omega) c.2.2.1 c.2.2.2,
          covers_mk (by omega) (by omega) c.2.2.1 c.2.2.2⟩
      have hnc : NoCross T.placed (a + r) y := by
        rintro ⟨t', ht', c1, c2⟩
        have := T.tile_eq ht ht' (covers_mk (by omega) (by omega) c.2.2.1 c.2.2.2) c1
        subst this
        have := covers_d c2
        omega
      obtain ⟨α, β, e⟩ := ih (d - r) (by have := c.2.1; omega) (a + r) hnc
        (by rw [show a + (r : Int) + ((d - r : Nat) : Int) = a + d by omega]; exact h2)
        (fun x hx1 hx2 => hrow x (by omega) (by omega))
      exact ⟨α, β + 1, by rw [Int.natCast_add, Int.mul_add]; omega⟩

end GTiling

end Tiling.Rect2
