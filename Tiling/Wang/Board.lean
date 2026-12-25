module

public import Tiling.Wang.Rows
import Lean.Elab.Tactic.Omega

/-!
# Boards

A board describes a framed region by its columns. Time is the first coordinate of a cell. The
column of every time consists of at most two intervals of wires, the main part and a side
part, each with a signal at its north and at its south end. A cap prescribes the color of an
edge between a cell of the board and a cell outside it, to the west or to the east.

A tiling of the board by the five tiles is the same as a function that gives a bit on every
west edge such that every column satisfies its condition and every cap is respected. The file
also says when a binary word describes a board, and relates the tiling problem for such a word
to the board.
-/

@[expose] public section

namespace Tiling

/-- A column of a board: the main interval of wires `lo, …, hi - 1` with the signals `α` and
`β`, and the side interval `slo, …, shi - 1` with the signals `sα` and `sβ`. -/
structure Col where
  lo : Nat
  hi : Nat
  α : Bool
  β : Bool
  slo : Nat
  shi : Nat
  sα : Bool
  sβ : Bool

/-- The wire `Y` belongs to the column. -/
def Col.In (c : Col) (Y : Nat) : Prop := (c.lo ≤ Y ∧ Y < c.hi) ∨ (c.slo ≤ Y ∧ Y < c.shi)

/-- A board: the time of its first column, its columns, and its caps. The cap `(T, Y, b)`
prescribes the color `b` on the west edge of the cell `(T, Y)`. -/
structure Board where
  X₀ : Nat
  cols : List Col
  caps : List (Nat × Nat × Bool)

/-- The column of the time `X`. -/
def Board.colAt (B : Board) (X : Nat) : Option Col :=
  if B.X₀ ≤ X then B.cols[X - B.X₀]? else none

/-- The cell `(X, Y)` belongs to the board. -/
def Board.cell (B : Board) (X Y : Nat) : Prop := ∃ c, B.colAt X = some c ∧ c.In Y

/-- The set of cells of the board. -/
def Board.S (B : Board) (p : Cell) : Prop := 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ B.cell p.1.toNat p.2.toNat

/-- The conditions of the two parts of a column. -/
def RowKs (h : Nat → Nat → Bool) (X : Nat) (c : Col) : Prop :=
  (c.lo < c.hi → RowK h X c.lo c.hi c.α c.β) ∧ (c.slo < c.shi → RowK h X c.slo c.shi c.sα c.sβ)

/-- The edge bits `h` satisfy the board: every column satisfies its condition, and every cap
on an edge between a cell of the board and a cell outside it is respected. -/
def Board.Sat (B : Board) (h : Nat → Nat → Bool) : Prop :=
  (∀ X c, B.colAt X = some c → RowKs h X c) ∧
  (∀ T Y b, (T, Y, b) ∈ B.caps → ¬ (B.cell (T - 1) Y ↔ B.cell T Y) → h T Y = b)

/-- A well-formed board: it starts at a positive time, its wires have positive numbers, the two
parts of a column are separated by a wire that does not belong to the column, and every edge
between a cell of the board and a cell outside it to the west or east has a cap. -/
structure Board.WF (B : Board) : Prop where
  x0 : 1 ≤ B.X₀
  low : ∀ X c, B.colAt X = some c → 1 ≤ c.lo ∧ (c.slo < c.shi → 1 ≤ c.slo)
  sep : ∀ X c, B.colAt X = some c → c.lo < c.hi → c.slo < c.shi → c.shi < c.lo ∨ c.hi < c.slo
  capAll : ∀ T Y, ¬ (B.cell (T - 1) Y ↔ B.cell T Y) → ∃ b, (T, Y, b) ∈ B.caps

theorem Board.cell_pos (B : Board) (hWF : B.WF) {X Y : Nat} (h : B.cell X Y) : 1 ≤ X ∧ 1 ≤ Y := by
  obtain ⟨c, hc, hin⟩ := h
  have hlow := hWF.low X c hc
  have hx : B.X₀ ≤ X := by
    unfold Board.colAt at hc
    by_cases hx : B.X₀ ≤ X
    · exact hx
    · rw [ite_eq_right hx] at hc; simp at hc
  have := hWF.x0
  unfold Col.In at hin
  omega

theorem Board.S_cast (B : Board) (X Y : Nat) : B.S ((X : Int), (Y : Int)) ↔ B.cell X Y := by
  simp [Board.S]

theorem nbr_east (X Y : Nat) :
    neighbor ((X : Int), (Y : Int)) .east = (((X + 1 : Nat) : Int), (Y : Int)) := by
  simp [neighbor]

theorem nbr_south (X Y : Nat) :
    neighbor ((X : Int), (Y : Int)) .south = ((X : Int), ((Y + 1 : Nat) : Int)) := by
  simp [neighbor]

theorem nbr_north (X Y : Nat) (hY : 1 ≤ Y) :
    neighbor ((X : Int), (Y : Int)) .north = ((X : Int), ((Y - 1 : Nat) : Int)) := by
  simp only [neighbor, Prod.mk.injEq, true_and]
  omega

theorem nbr_west (X Y : Nat) (hX : 1 ≤ X) :
    neighbor ((X : Int), (Y : Int)) .west = (((X - 1 : Nat) : Int), (Y : Int)) := by
  simp only [neighbor, Prod.mk.injEq, and_true]
  omega

theorem toNat_inj {b b' : Bool} (h : b.toNat = b'.toNat) : b = b' := by
  cases b <;> cases b' <;> simp_all

/-! ## The frame of a board -/

/-- The color of the frame on the north side of a cell of the board. -/
def Board.frameN (B : Board) (X Y : Nat) : Nat :=
  match B.colAt X with
  | some c => if c.lo ≤ Y ∧ Y < c.hi then c.α.toNat else c.sα.toNat
  | none => 0

/-- The color of the frame on the south side of a cell of the board. -/
def Board.frameS (B : Board) (X Y : Nat) : Nat :=
  match B.colAt X with
  | some c => if c.lo ≤ Y ∧ Y < c.hi then c.β.toNat else c.sβ.toNat
  | none => 0

/-- A frame agrees with the board: with the signals at the ends of the parts of the columns,
and with the caps. -/
structure Board.FrameOK (B : Board) (frame : Cell → Side → Nat) : Prop where
  north : ∀ X Y, B.cell X Y → ¬ B.cell X (Y - 1) →
    frame ((X : Int), (Y : Int)) .north = B.frameN X Y
  south : ∀ X Y, B.cell X Y → ¬ B.cell X (Y + 1) →
    frame ((X : Int), (Y : Int)) .south = B.frameS X Y
  west : ∀ T Y b, (T, Y, b) ∈ B.caps → B.cell T Y → ¬ B.cell (T - 1) Y →
    frame ((T : Int), (Y : Int)) .west = b.toNat
  east : ∀ T Y b, (T, Y, b) ∈ B.caps → B.cell (T - 1) Y → ¬ B.cell T Y →
    frame (((T - 1 : Nat) : Int), (Y : Int)) .east = b.toNat

/-! ## From a tiling to edge bits -/

open Classical in
/-- The edge bits of a tiling: the color on the west side of the tile of a cell of the board,
or else the color on the east side of the tile to the west. -/
noncomputable def Board.hOf (B : Board) (tile : Cell → WangTile) (T Y : Nat) : Bool :=
  if B.cell T Y then decide ((tile ((T : Int), (Y : Int))).west = 1)
  else decide ((tile (((T - 1 : Nat) : Int), (Y : Int))).east = 1)

theorem Board.hOf_cell (B : Board) (tile : Cell → WangTile) {T Y : Nat} (h : B.cell T Y) :
    B.hOf tile T Y = decide ((tile ((T : Int), (Y : Int))).west = 1) := by
  simp [Board.hOf, h]

theorem Board.hOf_not_cell (B : Board) (tile : Cell → WangTile) {T Y : Nat} (h : ¬ B.cell T Y) :
    B.hOf tile T Y = decide ((tile (((T - 1 : Nat) : Int), (Y : Int))).east = 1) := by
  simp [Board.hOf, h]

theorem Board.cell_iff_in (B : Board) {X : Nat} {c : Col} (hc : B.colAt X = some c) (Y : Nat) :
    B.cell X Y ↔ c.In Y := by
  constructor
  · rintro ⟨c', hc', hin⟩
    rw [hc] at hc'
    cases hc'
    exact hin
  · intro hin; exact ⟨c, hc, hin⟩

/-- **The edge bits of a tiling satisfy the board.** -/
theorem Board.sat_of_tiling (B : Board) (hWF : B.WF) (frame : Cell → Side → Nat)
    (hfr : B.FrameOK frame) (tile : Cell → WangTile)
    (ht : IsWangTiling fiveTiles B.S frame tile) : B.Sat (B.hOf tile) := by
  -- the tile of a cell and its edge bits
  have key : ∀ X Y, B.cell X Y → ∃ a x y a', tile ((X : Int), (Y : Int)) =
      ⟨a.toNat, y.toNat, a'.toNat, x.toNat⟩ ∧ tileOK a x y a' ∧ B.hOf tile X Y = x ∧
      B.hOf tile (X + 1) Y = y ∧ flipAt (B.hOf tile) X Y = a := by
    intro X Y hc
    obtain ⟨hmem, hside⟩ := ht _ ((B.S_cast X Y).mpr hc)
    obtain ⟨a, x, y, a', heq, hok⟩ := five_cases _ hmem
    have hx : B.hOf tile X Y = x := by
      rw [B.hOf_cell tile hc, heq]; cases x <;> rfl
    have hy : B.hOf tile (X + 1) Y = y := by
      by_cases hc' : B.cell (X + 1) Y
      · have := (hside .east).1 (by rw [nbr_east]; exact (B.S_cast _ _).mpr hc')
        rw [nbr_east, heq] at this
        simp only [WangTile.color, Side.opposite] at this
        rw [B.hOf_cell tile hc', ← this]
        cases y <;> rfl
      · rw [B.hOf_not_cell tile hc', Nat.add_sub_cancel, heq]; cases y <;> rfl
    refine ⟨a, x, y, a', heq, hok, hx, hy, ?_⟩
    simp only [flipAt]
    rw [hx, hy, hok.1]
    cases x <;> cases a <;> rfl
  -- a part of a column
  have part : ∀ X lo hi α β, lo < hi → 1 ≤ lo → (∀ Y, lo ≤ Y → Y < hi → B.cell X Y) →
      ¬ B.cell X (lo - 1) → ¬ B.cell X hi → B.frameN X lo = α.toNat →
      B.frameS X (hi - 1) = β.toNat → RowK (B.hOf tile) X lo hi α β := by
    intro X lo hi α β hlt hlo hcells hnorth hsouth hfN hfS
    constructor
    · obtain ⟨a, x, y, a', heq, hok, hx, hy, hf⟩ := key X lo (hcells lo (Nat.le_refl _) hlt)
      have hs := (ht _ ((B.S_cast X lo).mpr (hcells lo (Nat.le_refl _) hlt))).2 .north
      have h1 := hs.2 (by rw [nbr_north X lo hlo, B.S_cast]; exact hnorth)
      rw [hfr.north X lo (hcells lo (Nat.le_refl _) hlt) hnorth, hfN, heq] at h1
      rw [hf]
      exact toNat_inj h1
    · intro Y hY1 hY2
      obtain ⟨a, x, y, a', heq, hok, hx, hy, hf⟩ := key X Y (hcells Y hY1 hY2)
      have hs := (ht _ ((B.S_cast X Y).mpr (hcells Y hY1 hY2))).2 .south
      have hout : outAt (B.hOf tile) X hi β Y = a' := by
        unfold outAt
        by_cases hY3 : Y + 1 < hi
        · rw [ite_eq_left hY3]
          obtain ⟨a₂, x₂, y₂, a₂', heq₂, _, _, _, hf₂⟩ := key X (Y + 1) (hcells (Y + 1) (by omega) hY3)
          have h1 := hs.1 (by rw [nbr_south, B.S_cast]; exact hcells (Y + 1) (by omega) hY3)
          rw [nbr_south, heq, heq₂] at h1
          rw [hf₂]
          exact (toNat_inj h1).symm
        · rw [ite_eq_right hY3]
          have hYhi : Y + 1 = hi := by omega
          have hns : ¬ B.cell X (Y + 1) := by rw [hYhi]; exact hsouth
          have h1 := hs.2 (by rw [nbr_south, B.S_cast]; exact hns)
          rw [hfr.south X Y (hcells Y hY1 hY2) hns, show Y = hi - 1 by omega, hfS,
            show hi - 1 = Y by omega, heq] at h1
          exact (toNat_inj h1).symm
      rw [hf, hout, hx]
      exact ⟨hok.2.1, hok.2.2⟩
  constructor
  · intro X c hc
    have hlow := hWF.low X c hc
    have hsep := hWF.sep X c hc
    have hcell := B.cell_iff_in hc
    constructor
    · intro hlt
      refine part X c.lo c.hi c.α c.β hlt hlow.1 (fun Y h1 h2 => (hcell Y).mpr (Or.inl ⟨h1, h2⟩))
        ?_ ?_ ?_ ?_
      · rw [hcell]; unfold Col.In
        by_cases hs : c.slo < c.shi
        · have := hsep hlt hs; omega
        · omega
      · rw [hcell]; unfold Col.In
        by_cases hs : c.slo < c.shi
        · have := hsep hlt hs; omega
        · omega
      · unfold Board.frameN
        rw [hc]
        simp only
        rw [ite_eq_left (⟨Nat.le_refl _, hlt⟩ : c.lo ≤ c.lo ∧ c.lo < c.hi)]
      · unfold Board.frameS
        rw [hc]
        simp only
        rw [ite_eq_left (by omega : c.lo ≤ c.hi - 1 ∧ c.hi - 1 < c.hi)]
    · intro hlt
      have hnm : ∀ Y, c.slo ≤ Y → Y < c.shi → ¬ (c.lo ≤ Y ∧ Y < c.hi) := by
        intro Y h1 h2 h3
        have := hsep (by omega) hlt
        omega
      refine part X c.slo c.shi c.sα c.sβ hlt (hlow.2 hlt)
        (fun Y h1 h2 => (hcell Y).mpr (Or.inr ⟨h1, h2⟩)) ?_ ?_ ?_ ?_
      · rw [hcell]; unfold Col.In
        by_cases hs : c.lo < c.hi
        · have := hsep hs hlt; omega
        · omega
      · rw [hcell]; unfold Col.In
        by_cases hs : c.lo < c.hi
        · have := hsep hs hlt; omega
        · omega
      · unfold Board.frameN
        rw [hc]
        simp only
        rw [ite_eq_right (hnm c.slo (Nat.le_refl _) hlt)]
      · unfold Board.frameS
        rw [hc]
        simp only
        rw [ite_eq_right (hnm (c.shi - 1) (by omega) (by omega))]
  · intro T Y b hcap hx
    by_cases hc : B.cell T Y
    · have hprev : ¬ B.cell (T - 1) Y := fun h' => hx ⟨fun _ => hc, fun _ => h'⟩
      have hT := (B.cell_pos hWF hc).1
      obtain ⟨a, x, y, a', heq, hok, hx', hy, hf⟩ := key T Y hc
      have hs := (ht _ ((B.S_cast T Y).mpr hc)).2 .west
      have h1 := hs.2 (by rw [nbr_west T Y hT, B.S_cast]; exact hprev)
      rw [hfr.west T Y b hcap hc hprev, heq] at h1
      rw [hx']
      exact toNat_inj h1
    · have hprev : B.cell (T - 1) Y := by
        apply Classical.byContradiction
        intro h'
        exact hx ⟨fun h'' => absurd h'' h', fun h'' => absurd h'' hc⟩
      have hT : 1 ≤ T := by
        rcases Nat.eq_zero_or_pos T with h0 | h0
        · subst h0; exact absurd hprev hc
        · exact h0
      obtain ⟨a, x, y, a', heq, hok, hx', hy, hf⟩ := key (T - 1) Y hprev
      rw [show T - 1 + 1 = T by omega] at hy
      have hs := (ht _ ((B.S_cast (T - 1) Y).mpr hprev)).2 .east
      have h1 := hs.2 (by
        rw [nbr_east, B.S_cast, show T - 1 + 1 = T by omega]; exact hc)
      rw [hfr.east T Y b hcap hprev hc, heq] at h1
      rw [hy]
      exact toNat_inj h1

/-! ## From edge bits to a tiling -/

/-- The tile of a cell for edge bits that satisfy the board. -/
def Board.tileOf (B : Board) (h : Nat → Nat → Bool) (p : Cell) : WangTile :=
  match B.colAt p.1.toNat with
  | some c =>
    ⟨(flipAt h p.1.toNat p.2.toNat).toNat, (h (p.1.toNat + 1) p.2.toNat).toNat,
      (if c.lo ≤ p.2.toNat ∧ p.2.toNat < c.hi then outAt h p.1.toNat c.hi c.β p.2.toNat
        else outAt h p.1.toNat c.shi c.sβ p.2.toNat).toNat, (h p.1.toNat p.2.toNat).toNat⟩
  | none => ⟨0, 0, 0, 0⟩

theorem Board.tileOf_eq (B : Board) (h : Nat → Nat → Bool) {X Y : Nat} {c : Col}
    (hc : B.colAt X = some c) : B.tileOf h ((X : Int), (Y : Int)) =
      ⟨(flipAt h X Y).toNat, (h (X + 1) Y).toNat,
        (if c.lo ≤ Y ∧ Y < c.hi then outAt h X c.hi c.β Y else outAt h X c.shi c.sβ Y).toNat,
        (h X Y).toNat⟩ := by
  simp [Board.tileOf, hc]

/-- **Edge bits that satisfy the board give a tiling.** -/
theorem Board.tiling_of_sat (B : Board) (hWF : B.WF) (frame : Cell → Side → Nat)
    (hfr : B.FrameOK frame) (h : Nat → Nat → Bool) (hsat : B.Sat h) :
    IsWangTiling fiveTiles B.S frame (B.tileOf h) := by
  rintro ⟨x, y⟩ ⟨hx, hy, hcell⟩
  obtain ⟨X, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  obtain ⟨Y, rfl⟩ := Int.eq_ofNat_of_zero_le hy
  simp only [Int.toNat_natCast] at hcell
  obtain ⟨c, hc, hin⟩ := hcell
  have hcellX := B.cell_iff_in hc
  have hpos := B.cell_pos hWF ((hcellX Y).mpr hin)
  have hlow := hWF.low X c hc
  have hsep := hWF.sep X c hc
  have hrows := hsat.1 X c hc
  rw [B.tileOf_eq h hc]
  -- the signal to the south and the conditions of the tile
  have htile : tileOK (flipAt h X Y) (h X Y) (h (X + 1) Y)
      (if c.lo ≤ Y ∧ Y < c.hi then outAt h X c.hi c.β Y else outAt h X c.shi c.sβ Y) := by
    refine ⟨by simp only [flipAt]; cases h X Y <;> cases h (X + 1) Y <;> rfl, ?_⟩
    by_cases hm : c.lo ≤ Y ∧ Y < c.hi
    · rw [ite_eq_left hm]
      exact (hrows.1 (by omega)).2 Y hm.1 hm.2
    · rw [ite_eq_right hm]
      have hs : c.slo ≤ Y ∧ Y < c.shi := by
        rcases hin with h' | h'
        · exact absurd h' hm
        · exact h'
      exact (hrows.2 (by omega)).2 Y hs.1 hs.2
  refine ⟨(tile_mem_five _ _ _ _).mpr htile, ?_⟩
  intro d
  cases d with
  | north =>
    rw [nbr_north X Y hpos.2, B.S_cast, hcellX]
    constructor
    · intro hn
      rw [B.tileOf_eq h hc]
      simp only [WangTile.color, Side.opposite]
      congr 1
      by_cases hm : c.lo ≤ Y ∧ Y < c.hi
      · have hm' : c.lo ≤ Y - 1 ∧ Y - 1 < c.hi := by
          unfold Col.In at hn
          by_cases hs : c.slo < c.shi
          · have := hsep (by omega) hs; omega
          · omega
        rw [ite_eq_left hm']
        simp only [outAt]
        rw [ite_eq_left (by omega : Y - 1 + 1 < c.hi), show Y - 1 + 1 = Y by omega]
      · have hs : c.slo ≤ Y ∧ Y < c.shi := by
          rcases hin with h' | h'
          · exact absurd h' hm
          · exact h'
        have hm' : ¬ (c.lo ≤ Y - 1 ∧ Y - 1 < c.hi) := by
          unfold Col.In at hn
          intro h'
          have := hsep (by omega) (by omega); omega
        have hs' : c.slo ≤ Y - 1 := by
          unfold Col.In at hn; omega
        rw [ite_eq_right hm']
        simp only [outAt]
        rw [ite_eq_left (by omega : Y - 1 + 1 < c.shi), show Y - 1 + 1 = Y by omega]
    · intro hn
      rw [hfr.north X Y ((hcellX Y).mpr hin) (by rw [hcellX]; exact hn)]
      simp only [WangTile.color]
      unfold Board.frameN
      rw [hc]
      simp only
      unfold Col.In at hn
      by_cases hm : c.lo ≤ Y ∧ Y < c.hi
      · rw [ite_eq_left hm]
        have hY : Y = c.lo := by omega
        rw [hY, (hrows.1 (by omega)).1]
      · rw [ite_eq_right hm]
        have hs : c.slo ≤ Y ∧ Y < c.shi := by
          rcases hin with h' | h'
          · exact absurd h' hm
          · exact h'
        have hY : Y = c.slo := by
          have := hlow.2 (by omega); omega
        rw [hY, (hrows.2 (by omega)).1]
  | south =>
    rw [nbr_south, B.S_cast, hcellX]
    constructor
    · intro hn
      rw [B.tileOf_eq h hc]
      simp only [WangTile.color, Side.opposite]
      congr 1
      by_cases hm : c.lo ≤ Y ∧ Y < c.hi
      · rw [ite_eq_left hm]
        have : Y + 1 < c.hi := by
          unfold Col.In at hn
          by_cases hs : c.slo < c.shi
          · have := hsep (by omega) hs; omega
          · omega
        simp only [outAt]
        rw [ite_eq_left this]
      · rw [ite_eq_right hm]
        have hs : c.slo ≤ Y ∧ Y < c.shi := by
          rcases hin with h' | h'
          · exact absurd h' hm
          · exact h'
        have : Y + 1 < c.shi := by
          unfold Col.In at hn
          by_cases hmm : c.lo < c.hi
          · have := hsep hmm (by omega); omega
          · omega
        simp only [outAt]
        rw [ite_eq_left this]
    · intro hn
      rw [hfr.south X Y ((hcellX Y).mpr hin) (by rw [hcellX]; exact hn)]
      simp only [WangTile.color]
      unfold Board.frameS
      rw [hc]
      simp only
      unfold Col.In at hn
      congr 1
      by_cases hm : c.lo ≤ Y ∧ Y < c.hi
      · rw [ite_eq_left hm, ite_eq_left hm]
        simp only [outAt]
        rw [ite_eq_right (by omega : ¬ Y + 1 < c.hi)]
      · rw [ite_eq_right hm, ite_eq_right hm]
        have hs : c.slo ≤ Y ∧ Y < c.shi := by
          rcases hin with h' | h'
          · exact absurd h' hm
          · exact h'
        simp only [outAt]
        rw [ite_eq_right (by omega : ¬ Y + 1 < c.shi)]
  | east =>
    rw [nbr_east, B.S_cast]
    constructor
    · rintro ⟨c', hc', _⟩
      rw [B.tileOf_eq h hc']
      rfl
    · intro hn
      have hx : ¬ (B.cell (X + 1 - 1) Y ↔ B.cell (X + 1) Y) := by
        rw [Nat.add_sub_cancel]
        intro h'
        exact hn (h'.mp ((hcellX Y).mpr hin))
      obtain ⟨b, hb⟩ := hWF.capAll (X + 1) Y hx
      have h1 := hsat.2 (X + 1) Y b hb hx
      have h2 := hfr.east (X + 1) Y b hb (by rw [Nat.add_sub_cancel]; exact (hcellX Y).mpr hin) hn
      rw [Nat.add_sub_cancel] at h2
      rw [h2, ← h1]
      rfl
  | west =>
    rw [nbr_west X Y hpos.1, B.S_cast]
    constructor
    · rintro ⟨c', hc', _⟩
      rw [B.tileOf_eq h hc', show X - 1 + 1 = X by omega]
      rfl
    · intro hn
      have hx : ¬ (B.cell (X - 1) Y ↔ B.cell X Y) := by
        intro h'
        exact hn (h'.mpr ((hcellX Y).mpr hin))
      obtain ⟨b, hb⟩ := hWF.capAll X Y hx
      have h1 := hsat.2 X Y b hb hx
      rw [hfr.west X Y b hb ((hcellX Y).mpr hin) hn, ← h1]
      rfl

/-! ## Words that describe a board -/

/-- The marks of a board: the signals at the ends of the parts of its columns, on the north
and south sides, and the colors of its caps, on the west and east sides. -/
def Board.Mark (B : Board) (X Y : Nat) : Side → Nat → Prop
  | .north, k => ∃ c, B.colAt X = some c ∧
      ((c.lo < c.hi ∧ Y = c.lo ∧ k = c.α.toNat) ∨ (c.slo < c.shi ∧ Y = c.slo ∧ k = c.sα.toNat))
  | .south, k => ∃ c, B.colAt X = some c ∧
      ((c.lo < c.hi ∧ Y + 1 = c.hi ∧ k = c.β.toNat) ∨
        (c.slo < c.shi ∧ Y + 1 = c.shi ∧ k = c.sβ.toNat))
  | .west, k => ∃ b, (X, Y, b) ∈ B.caps ∧ k = b.toNat
  | .east, k => ∃ b, (X + 1, Y, b) ∈ B.caps ∧ k = b.toNat

/-- The word `u` describes the board: its even positions give the cells and its odd positions
the marks. -/
structure Encodes (u : List Bool) (B : Board) : Prop where
  cells : ∀ X Y, u[2 * pair X Y]? = some true ↔ B.cell X Y
  marks : ∀ X Y d k, u[2 * pair (pair X Y) (pair d.index k) + 1]? = some true ↔ B.Mark X Y d k

theorem Encodes.wordCells_eq {u : List Bool} {B : Board} (henc : Encodes u B) (hWF : B.WF) :
    wordCells u = B.S := by
  funext p
  apply propext
  unfold wordCells Board.S
  rw [henc.cells]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have := B.cell_pos hWF h3
    exact ⟨by omega, by omega, h3⟩

/-- **The tiling problem for a word that describes a board.** The word belongs to the tiling
problem of the five tiles exactly if the cells of the board form a region and some edge bits
satisfy the board. -/
theorem Encodes.wangTiling_iff {u : List Bool} {B : Board} (henc : Encodes u B) (hWF : B.WF) :
    WangTiling fiveTiles u ↔ IsRegion B.S ∧ ∃ h, B.Sat h := by
  unfold WangTiling
  rw [henc.wordCells_eq hWF]
  -- the marks of a boundary edge
  have hmark : ∀ (X Y : Nat) (d : Side) (k : Nat),
      wordMarks u ((X : Int), (Y : Int)) d k ↔ B.Mark X Y d k := by
    intro X Y d k
    unfold wordMarks
    simp only [Int.toNat_natCast]
    exact henc.marks X Y d k
  constructor
  · rintro ⟨hreg, frame, hfo, tile, ht⟩
    refine ⟨hreg, _, B.sat_of_tiling hWF frame ?_ tile ht⟩
    constructor
    · intro X Y hc hn
      obtain ⟨c, hcol, hin⟩ := hc
      have hpos := B.cell_pos hWF ⟨c, hcol, hin⟩
      have hf := hfo ((X : Int), (Y : Int)) .north ((B.S_cast X Y).mpr ⟨c, hcol, hin⟩)
        (by rw [nbr_north X Y hpos.2, B.S_cast]; exact hn) (B.frameN X Y)
      rw [hmark] at hf
      refine (hf.mp ?_).symm
      rw [B.cell_iff_in hcol] at hn
      unfold Col.In at hn hin
      unfold Board.frameN
      rw [hcol]
      simp only
      refine ⟨c, hcol, ?_⟩
      by_cases hm : c.lo ≤ Y ∧ Y < c.hi
      · rw [ite_eq_left hm]
        exact Or.inl ⟨by omega, by omega, rfl⟩
      · rw [ite_eq_right hm]
        have hlow := hWF.low X c hcol
        exact Or.inr ⟨by omega, by have := hlow.2 (by omega); omega, rfl⟩
    · intro X Y hc hn
      obtain ⟨c, hcol, hin⟩ := hc
      have hf := hfo ((X : Int), (Y : Int)) .south ((B.S_cast X Y).mpr ⟨c, hcol, hin⟩)
        (by rw [nbr_south, B.S_cast]; exact hn) (B.frameS X Y)
      rw [hmark] at hf
      refine (hf.mp ?_).symm
      rw [B.cell_iff_in hcol] at hn
      unfold Col.In at hn hin
      unfold Board.frameS
      rw [hcol]
      simp only
      refine ⟨c, hcol, ?_⟩
      by_cases hm : c.lo ≤ Y ∧ Y < c.hi
      · rw [ite_eq_left hm]
        exact Or.inl ⟨by omega, by omega, rfl⟩
      · rw [ite_eq_right hm]
        exact Or.inr ⟨by omega, by omega, rfl⟩
    · intro T Y b hcap hc hn
      have hpos := B.cell_pos hWF hc
      have hf := hfo ((T : Int), (Y : Int)) .west ((B.S_cast T Y).mpr hc)
        (by rw [nbr_west T Y hpos.1, B.S_cast]; exact hn) b.toNat
      rw [hmark] at hf
      exact (hf.mp ⟨b, hcap, rfl⟩).symm
    · intro T Y b hcap hc hn
      have hT : 1 ≤ T := by
        rcases Nat.eq_zero_or_pos T with h0 | h0
        · subst h0; exact absurd hc hn
        · exact h0
      have hf := hfo (((T - 1 : Nat) : Int), (Y : Int)) .east ((B.S_cast (T - 1) Y).mpr hc)
        (by rw [nbr_east, B.S_cast, show T - 1 + 1 = T by omega]; exact hn) b.toNat
      rw [hmark] at hf
      exact (hf.mp ⟨b, by rw [show T - 1 + 1 = T by omega]; exact hcap, rfl⟩).symm
  · rintro ⟨hreg, h, hsat⟩
    let frame : Cell → Side → Nat := fun p d =>
      match d with
      | .north => B.frameN p.1.toNat p.2.toNat
      | .south => B.frameS p.1.toNat p.2.toNat
      | .west => (h p.1.toNat p.2.toNat).toNat
      | .east => (h (p.1.toNat + 1) p.2.toNat).toNat
    have hfr : B.FrameOK frame := by
      constructor
      · intro X Y _ _; simp [frame]
      · intro X Y _ _; simp [frame]
      · intro T Y b hcap hc hn
        have := hsat.2 T Y b hcap (fun h' => hn (h'.mpr hc))
        simp [frame, this]
      · intro T Y b hcap hc hn
        have hT : 1 ≤ T := by
          rcases Nat.eq_zero_or_pos T with h0 | h0
          · subst h0; exact absurd hc hn
          · exact h0
        have := hsat.2 T Y b hcap (fun h' => hn (h'.mp hc))
        simp only [frame, Int.toNat_natCast]
        rw [show T - 1 + 1 = T by omega, this]
    refine ⟨hreg, frame, ?_, B.tileOf h, B.tiling_of_sat hWF frame hfr h hsat⟩
    rintro ⟨x, y⟩ d ⟨hx, hy, hcell⟩ hn k
    obtain ⟨X, rfl⟩ := Int.eq_ofNat_of_zero_le hx
    obtain ⟨Y, rfl⟩ := Int.eq_ofNat_of_zero_le hy
    simp only [Int.toNat_natCast] at hcell
    rw [hmark]
    obtain ⟨c, hcol, hin⟩ := hcell
    have hcellX := B.cell_iff_in hcol
    have hpos := B.cell_pos hWF ((hcellX Y).mpr hin)
    have hlow := hWF.low X c hcol
    have hsep := hWF.sep X c hcol
    unfold Col.In at hin
    cases d with
    | north =>
      rw [nbr_north X Y hpos.2, B.S_cast, hcellX] at hn
      unfold Col.In at hn
      simp only [frame, Int.toNat_natCast, Board.Mark, Board.frameN]
      rw [hcol]
      simp only
      constructor
      · rintro ⟨c', hc', h'⟩
        cases hc'
        rcases h' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · rw [ite_eq_left (by omega : c.lo ≤ Y ∧ Y < c.hi)]; exact h3
        · have hm : ¬ (c.lo ≤ Y ∧ Y < c.hi) := by
            intro hm
            have := hsep (by omega) h1; omega
          rw [ite_eq_right hm]; exact h3
      · intro hk
        refine ⟨c, rfl, ?_⟩
        by_cases hm : c.lo ≤ Y ∧ Y < c.hi
        · rw [ite_eq_left hm] at hk
          exact Or.inl ⟨by omega, by omega, hk⟩
        · rw [ite_eq_right hm] at hk
          exact Or.inr ⟨by omega, by have := hlow.2 (by omega); omega, hk⟩
    | south =>
      rw [nbr_south, B.S_cast, hcellX] at hn
      unfold Col.In at hn
      simp only [frame, Int.toNat_natCast, Board.Mark, Board.frameS]
      rw [hcol]
      simp only
      constructor
      · rintro ⟨c', hc', h'⟩
        cases hc'
        rcases h' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · rw [ite_eq_left (by omega : c.lo ≤ Y ∧ Y < c.hi)]; exact h3
        · have hm : ¬ (c.lo ≤ Y ∧ Y < c.hi) := by
            intro hm
            have := hsep (by omega) h1; omega
          rw [ite_eq_right hm]; exact h3
      · intro hk
        refine ⟨c, rfl, ?_⟩
        by_cases hm : c.lo ≤ Y ∧ Y < c.hi
        · rw [ite_eq_left hm] at hk
          exact Or.inl ⟨by omega, by omega, hk⟩
        · rw [ite_eq_right hm] at hk
          exact Or.inr ⟨by omega, by omega, hk⟩
    | west =>
      rw [nbr_west X Y hpos.1, B.S_cast] at hn
      have hx : ¬ (B.cell (X - 1) Y ↔ B.cell X Y) := fun h' => hn (h'.mpr ⟨c, hcol, hin⟩)
      simp only [frame, Int.toNat_natCast, Board.Mark]
      constructor
      · rintro ⟨b, hb, rfl⟩
        rw [hsat.2 X Y b hb hx]
      · intro hk
        obtain ⟨b, hb⟩ := hWF.capAll X Y hx
        exact ⟨b, hb, by rw [hk, hsat.2 X Y b hb hx]⟩
    | east =>
      rw [nbr_east, B.S_cast] at hn
      have hx : ¬ (B.cell (X + 1 - 1) Y ↔ B.cell (X + 1) Y) := by
        rw [Nat.add_sub_cancel]
        exact fun h' => hn (h'.mp ⟨c, hcol, hin⟩)
      simp only [frame, Int.toNat_natCast, Board.Mark]
      constructor
      · rintro ⟨b, hb, rfl⟩
        rw [hsat.2 (X + 1) Y b hb hx]
      · intro hk
        obtain ⟨b, hb⟩ := hWF.capAll (X + 1) Y hx
        exact ⟨b, hb, by rw [hk, hsat.2 (X + 1) Y b hb hx]⟩

end Tiling
