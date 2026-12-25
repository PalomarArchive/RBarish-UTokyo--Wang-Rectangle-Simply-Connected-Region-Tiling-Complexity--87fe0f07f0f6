module

public import Tiling.Topo.Potential
public import Tiling.Wang4.Basic
import Lean.Elab.Tactic.Omega

/-!
# Colors read from an integer function on the corners

For some palettes of binary tiles, a tiling is the same as an integer function `H` on the
corners of the cells from which the colors are read as differences. A *reader* says how: the
color of the horizontal edge from the point `p` to its east neighbor is
`± (H (p + (1, 0)) - H p) + o`, and the color of the vertical edge from `p` to its south
neighbor is `± (H p - H (p + (0, 1))) + o'`, where the signs and the offsets depend only on the
parities of the coordinates of `p` (`Reader`, `scol`). An edge receives the same color from
both cells that it bounds (`scol_neighbor`).

* `isWangTiling_of_cellOK`: if at every cell the four colors read from `H` lie in `{0, 1}`,
  agree with the frame, and satisfy some extra difference conditions, and if these local
  conditions describe the tiles of the palette (`LocalSpec`), the colors read from `H` form a
  tiling.
* `exists_cellOK`: conversely, a tiling of a region gives such a function `H`, provided that
  the numbers by which `H` grows along the edges are flat for the tiles of the palette
  (`FlatSpec`): the potential of the region (`exists_int_potential`) is the function.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo

/-! ## Parities -/

/-- The parity of an integer as a Boolean: `true` for odd integers. -/
def pb (z : Int) : Bool := decide (z % 2 = 1)

theorem pb_add_one (z : Int) : pb (z + 1) = !pb z := by
  unfold pb
  by_cases h : z % 2 = 1
  · have : ¬ (z + 1) % 2 = 1 := by omega
    simp [h, this]
  · have : (z + 1) % 2 = 1 := by omega
    simp [h, this]

theorem pb_sub_one (z : Int) : pb (z - 1) = !pb z := by
  unfold pb
  by_cases h : z % 2 = 1
  · have : ¬ (z - 1) % 2 = 1 := by omega
    simp [h, this]
  · have : (z - 1) % 2 = 1 := by omega
    simp [h, this]

/-! ## Readers -/

/-- A reader of colors from an integer function on the points. For a point whose coordinates
have the parities `(px, py)` (`true` for odd), the horizontal edge from the point to the east
has the color `H (p + (1, 0)) - H p + ho px py` if `hs px py`, and `H p - H (p + (1, 0)) +
ho px py` otherwise; the vertical edge from the point to the south has the color
`H p - H (p + (0, 1)) + vo px py` if `vs px py`, and `H (p + (0, 1)) - H p + vo px py`
otherwise. -/
structure Reader where
  /-- The sign on horizontal edges. -/
  hs : Bool → Bool → Bool
  /-- The offset on horizontal edges. -/
  ho : Bool → Bool → Int
  /-- The sign on vertical edges. -/
  vs : Bool → Bool → Bool
  /-- The offset on vertical edges. -/
  vo : Bool → Bool → Int

/-- The corners of a cell: `0` north-west, `1` north-east, `2` south-east, `3` south-west. -/
def corner (c : Cell) : Fin 4 → Point
  | 0 => c
  | 1 => (c.1 + 1, c.2)
  | 2 => (c.1 + 1, c.2 + 1)
  | 3 => (c.1, c.2 + 1)

/-- How a side of a cell with the parities `(px, py)` is read: the color is the value at the
first corner minus the value at the second corner plus the offset. -/
def sideData (R : Reader) (px py : Bool) : Side → Fin 4 × Fin 4 × Int
  | .north => if R.hs px py then (1, 0, R.ho px py) else (0, 1, R.ho px py)
  | .south => if R.hs px (!py) then (2, 3, R.ho px (!py)) else (3, 2, R.ho px (!py))
  | .west => if R.vs px py then (0, 3, R.vo px py) else (3, 0, R.vo px py)
  | .east => if R.vs (!px) py then (1, 2, R.vo (!px) py) else (2, 1, R.vo (!px) py)

/-- The color of a side, read from the values `h` at the four corners of a cell with the
parities `(px, py)`. -/
def lcol (R : Reader) (px py : Bool) (h : Fin 4 → Int) (d : Side) : Int :=
  h (sideData R px py d).1 - h (sideData R px py d).2.1 + (sideData R px py d).2.2

/-- The tile read from the values at the four corners of a cell. -/
def ltile (R : Reader) (px py : Bool) (h : Fin 4 → Int) : WangTile :=
  ⟨(lcol R px py h .north).toNat, (lcol R px py h .east).toNat,
    (lcol R px py h .south).toNat, (lcol R px py h .west).toNat⟩

/-- The values of `H` at the corners of the cell `c`. -/
def cval (H : Point → Int) (c : Cell) : Fin 4 → Int := fun i => H (corner c i)

/-- The color read from `H` on the side `d` of the cell `c`. -/
def scol (R : Reader) (H : Point → Int) (c : Cell) (d : Side) : Int :=
  lcol R (pb c.1) (pb c.2) (cval H c) d

/-- The tile read from `H` at the cell `c`. -/
def rtile (R : Reader) (H : Point → Int) (c : Cell) : WangTile :=
  ltile R (pb c.1) (pb c.2) (cval H c)

theorem color_ltile (R : Reader) (px py : Bool) (h : Fin 4 → Int) (d : Side) :
    (ltile R px py h).color d = (lcol R px py h d).toNat := by
  cases d <;> rfl

theorem color_rtile (R : Reader) (H : Point → Int) (c : Cell) (d : Side) :
    (rtile R H c).color d = (scol R H c d).toNat :=
  color_ltile R _ _ _ d

theorem lcol_north (R : Reader) (px py : Bool) (h : Fin 4 → Int) :
    lcol R px py h .north = (if R.hs px py then h 1 - h 0 else h 0 - h 1) + R.ho px py := by
  simp only [lcol, sideData]
  split <;> rfl

theorem lcol_south (R : Reader) (px py : Bool) (h : Fin 4 → Int) :
    lcol R px py h .south =
      (if R.hs px (!py) then h 2 - h 3 else h 3 - h 2) + R.ho px (!py) := by
  simp only [lcol, sideData]
  split <;> rfl

theorem lcol_west (R : Reader) (px py : Bool) (h : Fin 4 → Int) :
    lcol R px py h .west = (if R.vs px py then h 0 - h 3 else h 3 - h 0) + R.vo px py := by
  simp only [lcol, sideData]
  split <;> rfl

theorem lcol_east (R : Reader) (px py : Bool) (h : Fin 4 → Int) :
    lcol R px py h .east =
      (if R.vs (!px) py then h 1 - h 2 else h 2 - h 1) + R.vo (!px) py := by
  simp only [lcol, sideData]
  split <;> rfl

/-- **An edge has one color.** The two cells on the two sides of an edge read the same color
on it. -/
theorem scol_neighbor (R : Reader) (H : Point → Int) (c : Cell) (d : Side) :
    scol R H (neighbor c d) d.opposite = scol R H c d := by
  obtain ⟨x, y⟩ := c
  cases d <;>
    simp only [scol, lcol_north, lcol_south, lcol_east, lcol_west, cval, corner, neighbor,
      Side.opposite, pb_add_one, pb_sub_one, Bool.not_not, Int.sub_add_cancel]

/-! ## The conditions at a cell -/

/-- The extra conditions of a cell with the parities `(px, py)`: for every triple `(i, j, k)`
of the list `ex px py`, the value at the corner `i` minus the value at the corner `j` is at
most `k`. -/
def ExOK (ex : Bool → Bool → List (Fin 4 × Fin 4 × Int)) (px py : Bool) (h : Fin 4 → Int) :
    Prop :=
  ∀ e ∈ ex px py, h e.1 - h e.2.1 ≤ e.2.2

/-- The conditions on `H` at the cell `c`: the four colors read from `H` lie in `{0, 1}`, they
agree with the frame on the boundary, and the extra conditions hold. -/
def CellOK (R : Reader) (ex : Bool → Bool → List (Fin 4 × Fin 4 × Int)) (S : Cell → Prop)
    (frame : Cell → Side → Nat) (H : Point → Int) (c : Cell) : Prop :=
  (∀ d, 0 ≤ scol R H c d ∧ scol R H c d ≤ 1) ∧
  (∀ d, ¬ S (neighbor c d) → scol R H c d = (frame c d : Int)) ∧
  ExOK ex (pb c.1) (pb c.2) (cval H c)

/-- The local conditions describe the tiles of `T`: if the four colors read from the values
at the corners lie in `{0, 1}`, the extra conditions hold exactly if the tile read belongs to
`T`. -/
def LocalSpec (R : Reader) (ex : Bool → Bool → List (Fin 4 × Fin 4 × Int))
    (T : List WangTile) : Prop :=
  ∀ px py (h : Fin 4 → Int), (∀ d, 0 ≤ lcol R px py h d ∧ lcol R px py h d ≤ 1) →
    (ExOK ex px py h ↔ ltile R px py h ∈ T)

/-- The number by which a potential grows from west to east along a horizontal edge of
color `k` whose west end has the parities `(px, py)`. -/
def hwt (R : Reader) (px py : Bool) (k : Nat) : Int :=
  if R.hs px py then (k : Int) - R.ho px py else R.ho px py - k

/-- The number by which a potential grows from north to south along a vertical edge of
color `k` whose north end has the parities `(px, py)`. -/
def vwt (R : Reader) (px py : Bool) (k : Nat) : Int :=
  if R.vs px py then R.vo px py - k else (k : Int) - R.vo px py

/-- The numbers of the edges are flat for the tiles of `T`: around a cell with the parities
`(px, py)` and a tile of `T`, the two ways from the north-west corner to the south-east corner
grow by the same amount. -/
def FlatSpec (R : Reader) (T : List WangTile) : Prop :=
  ∀ px py, ∀ t ∈ T,
    hwt R px py t.north + vwt R (!px) py t.east = vwt R px py t.west + hwt R px (!py) t.south

/-! ## From a function on the corners to a tiling -/

/-- **A function that satisfies the conditions at every cell gives a tiling**: the tiles read
from it. -/
theorem isWangTiling_of_cellOK {R : Reader} {ex : Bool → Bool → List (Fin 4 × Fin 4 × Int)}
    {T : List WangTile} (hloc : LocalSpec R ex T) {S : Cell → Prop}
    {frame : Cell → Side → Nat} {H : Point → Int} (h : ∀ c, S c → CellOK R ex S frame H c) :
    IsWangTiling T S frame (rtile R H) := by
  intro c hc
  obtain ⟨hr, hf, he⟩ := h c hc
  refine ⟨(hloc _ _ _ hr).mp he, fun d => ⟨fun _ => ?_, fun hn => ?_⟩⟩
  · rw [color_rtile, color_rtile, scol_neighbor]
  · rw [color_rtile, hf d hn]
    rfl

/-! ## From a tiling to a function on the corners -/

section tiling

open Classical

variable {S : Cell → Prop} {T : List WangTile} {frame : Cell → Side → Nat}
  {tile : Cell → WangTile}

/-- The color of the horizontal edge from the point `p` to the east in a tiling. -/
noncomputable def colH (S : Cell → Prop) (tile : Cell → WangTile) (p : Point) : Nat :=
  if S p then (tile p).north else (tile (p.1, p.2 - 1)).south

/-- The color of the vertical edge from the point `p` to the south in a tiling. -/
noncomputable def colV (S : Cell → Prop) (tile : Cell → WangTile) (p : Point) : Nat :=
  if S p then (tile p).west else (tile (p.1 - 1, p.2)).east

theorem colH_north (c : Cell) (hc : S c) : colH S tile c = (tile c).north := by
  unfold colH
  rw [ite_eq_left hc]

theorem colV_west (c : Cell) (hc : S c) : colV S tile c = (tile c).west := by
  unfold colV
  rw [ite_eq_left hc]

theorem colH_south (ht : IsWangTiling T S frame tile) (c : Cell) (hc : S c) :
    colH S tile (c.1, c.2 + 1) = (tile c).south := by
  unfold colH
  by_cases hs : S (c.1, c.2 + 1)
  · rw [ite_eq_left hs]
    exact ((ht c hc).2 .south).1 hs |>.symm
  · rw [ite_eq_right hs]
    simp only [Int.add_sub_cancel]

theorem colV_east (ht : IsWangTiling T S frame tile) (c : Cell) (hc : S c) :
    colV S tile (c.1 + 1, c.2) = (tile c).east := by
  unfold colV
  by_cases hs : S (c.1 + 1, c.2)
  · rw [ite_eq_left hs]
    exact ((ht c hc).2 .east).1 hs |>.symm
  · rw [ite_eq_right hs]
    simp only [Int.add_sub_cancel]

/-- **A tiling gives a function on the corners.** If the numbers of the edges are flat for the
tiles of `T`, every tiling of a region by `T` comes from an integer function on the points that
satisfies the conditions at every cell. -/
theorem exists_cellOK {R : Reader} {ex : Bool → Bool → List (Fin 4 × Fin 4 × Int)}
    (hloc : LocalSpec R ex T) (hflat : FlatSpec R T) (hbin : ∀ t ∈ T, IsBinary t)
    (hR : IsRegion S) (ht : IsWangTiling T S frame tile) :
    ∃ H : Point → Int, ∀ c, S c → CellOK R ex S frame H c := by
  let hw : Point → Int := fun p => hwt R (pb p.1) (pb p.2) (colH S tile p)
  let vw : Point → Int := fun p => vwt R (pb p.1) (pb p.2) (colV S tile p)
  have hflat' : ∀ c, S c → hw c + vw (c.1 + 1, c.2) = vw c + hw (c.1, c.2 + 1) := by
    intro c hc
    show hwt R (pb c.1) (pb c.2) (colH S tile c) +
        vwt R (pb (c.1 + 1)) (pb c.2) (colV S tile (c.1 + 1, c.2)) =
      vwt R (pb c.1) (pb c.2) (colV S tile c) +
        hwt R (pb c.1) (pb (c.2 + 1)) (colH S tile (c.1, c.2 + 1))
    rw [colH_north c hc, colV_east ht c hc, colV_west c hc, colH_south ht c hc, pb_add_one,
      pb_add_one]
    exact hflat _ _ _ (ht c hc).1
  obtain ⟨H, hH⟩ := exists_int_potential hR hw vw hflat'
  -- the colors read from `H` are those of the tiling
  have hcol : ∀ c, S c → ∀ d, scol R H c d = ((tile c).color d : Int) := by
    intro c hc d
    obtain ⟨e1, e2, e3, e4⟩ := hH c hc
    have n1 : hw c = hwt R (pb c.1) (pb c.2) (tile c).north := by
      show hwt R _ _ (colH S tile c) = _
      rw [colH_north c hc]
    have n2 : vw c = vwt R (pb c.1) (pb c.2) (tile c).west := by
      show vwt R _ _ (colV S tile c) = _
      rw [colV_west c hc]
    have n3 : hw (c.1, c.2 + 1) = hwt R (pb c.1) (!pb c.2) (tile c).south := by
      show hwt R _ _ (colH S tile (c.1, c.2 + 1)) = _
      rw [colH_south ht c hc, pb_add_one]
    have n4 : vw (c.1 + 1, c.2) = vwt R (!pb c.1) (pb c.2) (tile c).east := by
      show vwt R _ _ (colV S tile (c.1 + 1, c.2)) = _
      rw [colV_east ht c hc, pb_add_one]
    rw [n1] at e1
    rw [n2] at e2
    rw [n3] at e3
    rw [n4] at e4
    simp only [hwt, vwt] at e1 e2 e3 e4
    cases d
    · simp only [scol, lcol_north, cval, corner, WangTile.color]
      cases hh : R.hs (pb c.1) (pb c.2) <;>
        simp only [hh, Bool.false_eq_true, ↓reduceIte] at e1 ⊢ <;> omega
    · simp only [scol, lcol_east, cval, corner, WangTile.color]
      cases hh : R.vs (!pb c.1) (pb c.2) <;>
        simp only [hh, Bool.false_eq_true, ↓reduceIte] at e4 ⊢ <;> omega
    · simp only [scol, lcol_south, cval, corner, WangTile.color]
      cases hh : R.hs (pb c.1) (!pb c.2) <;>
        simp only [hh, Bool.false_eq_true, ↓reduceIte] at e3 ⊢ <;> omega
    · simp only [scol, lcol_west, cval, corner, WangTile.color]
      cases hh : R.vs (pb c.1) (pb c.2) <;>
        simp only [hh, Bool.false_eq_true, ↓reduceIte] at e2 ⊢ <;> omega
  refine ⟨H, fun c hc => ⟨fun d => ?_, fun d hn => ?_, ?_⟩⟩
  · rw [hcol c hc d]
    obtain ⟨b1, b2, b3, b4⟩ := hbin _ (ht c hc).1
    cases d <;> simp only [WangTile.color] <;> omega
  · rw [hcol c hc d, ((ht c hc).2 d).2 hn]
  · have hr : ∀ d, 0 ≤ lcol R (pb c.1) (pb c.2) (cval H c) d ∧
        lcol R (pb c.1) (pb c.2) (cval H c) d ≤ 1 := by
      intro d
      have := hcol c hc d
      unfold scol at this
      rw [this]
      obtain ⟨b1, b2, b3, b4⟩ := hbin _ (ht c hc).1
      cases d <;> simp only [WangTile.color] <;> omega
    have htile : ltile R (pb c.1) (pb c.2) (cval H c) = tile c := by
      have h1 := hcol c hc .north
      have h2 := hcol c hc .east
      have h3 := hcol c hc .south
      have h4 := hcol c hc .west
      unfold scol at h1 h2 h3 h4
      unfold ltile
      rw [h1, h2, h3, h4]
      rfl
    exact (hloc _ _ _ hr).mpr (htile ▸ (ht c hc).1)

end tiling

end Tiling.Wang4
