module

public import Tiling.Wang4.Basic
import Lean.Elab.Tactic.Omega

/-!
# Symmetries of tiling problems

The colors on north and south sides are only ever compared with each other, and so are the
colors on east and west sides; we call them the vertical and the horizontal colors. A symmetry
of a tiling problem is a symmetry of the grid, applied to the tiles, the set of cells and the
frame at once, followed by a renaming of the vertical and of the horizontal colors.

* A *grid map* (`GridMap`) is a bijection of the cells together with a bijection of the sides
  such that the neighbor of a cell on a side is mapped to the neighbor of the image of the
  cell on the image of the side. The eight symmetries of the square (`Sym8`), composed with a
  translation, are grid maps (`Sym8.toGridMap`); with the offset `L + 1` they map the box
  `[1, L] × [1, L]` to itself (`Sym8.cell_mem_box`).
* A *color map* (`ColorMap`) renames the vertical and the horizontal colors separately. Where
  the grid map exchanges the two axes, the colors of the image on north and south sides are
  renamed by the vertical renaming, whatever axis they came from.

Main results: a framed set has a tiling by `T` exactly if its image has a tiling by the image
of `T`, for renamings that are injective (`exists_wangTiling_iff_img`); regions map to regions
(`isRegion_img_iff`). The image of an instance is given by three bijections, of cells, of sides
and of colors, so that it is easy to compute.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling

/-! ## Grid maps -/

/-- A symmetry of the grid: a bijection of the cells and a bijection of the sides such that the
neighbor of a cell on a side is mapped to the neighbor of the image of the cell on the image of
the side. -/
structure GridMap where
  /-- The image of a cell. -/
  cell : Cell → Cell
  /-- The inverse map of cells. -/
  cellInv : Cell → Cell
  /-- The image of a side. -/
  side : Side → Side
  /-- The inverse map of sides. -/
  sideInv : Side → Side
  cellInv_cell : ∀ c, cellInv (cell c) = c
  cell_cellInv : ∀ c, cell (cellInv c) = c
  sideInv_side : ∀ d, sideInv (side d) = d
  side_sideInv : ∀ d, side (sideInv d) = d
  cell_neighbor : ∀ c d, cell (neighbor c d) = neighbor (cell c) (side d)
  side_opposite : ∀ d, side d.opposite = (side d).opposite

namespace GridMap

variable (σ : GridMap)

theorem sideInv_opposite (d : Side) : σ.sideInv d.opposite = (σ.sideInv d).opposite := by
  have h := σ.side_opposite (σ.sideInv d)
  rw [σ.side_sideInv] at h
  rw [← h, σ.sideInv_side]

theorem cellInv_neighbor (c : Cell) (d : Side) :
    σ.cellInv (neighbor c d) = neighbor (σ.cellInv c) (σ.sideInv d) := by
  have h := σ.cell_neighbor (σ.cellInv c) (σ.sideInv d)
  rw [σ.cell_cellInv, σ.side_sideInv] at h
  rw [← h, σ.cellInv_cell]

theorem side_injective {d e : Side} (h : σ.side d = σ.side e) : d = e := by
  rw [← σ.sideInv_side d, h, σ.sideInv_side]

theorem cell_injective {c e : Cell} (h : σ.cell c = σ.cell e) : c = e := by
  rw [← σ.cellInv_cell c, h, σ.cellInv_cell]

/-- The inverse of a grid map. -/
def inv : GridMap where
  cell := σ.cellInv
  cellInv := σ.cell
  side := σ.sideInv
  sideInv := σ.side
  cellInv_cell := σ.cell_cellInv
  cell_cellInv := σ.cellInv_cell
  sideInv_side := σ.side_sideInv
  side_sideInv := σ.sideInv_side
  cell_neighbor := σ.cellInv_neighbor
  side_opposite := σ.sideInv_opposite

/-- The identity grid map. -/
def id : GridMap where
  cell := fun c => c
  cellInv := fun c => c
  side := fun d => d
  sideInv := fun d => d
  cellInv_cell := fun _ => rfl
  cell_cellInv := fun _ => rfl
  sideInv_side := fun _ => rfl
  side_sideInv := fun _ => rfl
  cell_neighbor := fun _ _ => rfl
  side_opposite := fun _ => rfl

end GridMap

/-! ## Color maps -/

/-- A renaming of colors: one map for the vertical colors (north and south sides) and one for
the horizontal colors (east and west sides). -/
structure ColorMap where
  /-- The renaming of the vertical colors. -/
  vert : Nat → Nat
  /-- The renaming of the horizontal colors. -/
  horiz : Nat → Nat

namespace ColorMap

/-- The renaming that applies to the colors on the side `d`. -/
def on (κ : ColorMap) (d : Side) : Nat → Nat := if isVertical d then κ.vert else κ.horiz

/-- Both renamings are injective. -/
def Injective (κ : ColorMap) : Prop :=
  (∀ a b, κ.vert a = κ.vert b → a = b) ∧ (∀ a b, κ.horiz a = κ.horiz b → a = b)

/-- The renaming that keeps all colors. -/
def id : ColorMap := ⟨fun k => k, fun k => k⟩

theorem on_opposite (κ : ColorMap) (d : Side) : κ.on d.opposite = κ.on d := by
  unfold on; rw [isVertical_opposite]

theorem on_injective {κ : ColorMap} (hκ : κ.Injective) (d : Side) {a b : Nat}
    (h : κ.on d a = κ.on d b) : a = b := by
  unfold on at h
  cases hv : isVertical d
  · rw [hv] at h; exact hκ.2 a b h
  · rw [hv] at h; exact hκ.1 a b h

theorem on_of_isVertical_eq (κ : ColorMap) {d e : Side} (h : isVertical d = isVertical e) :
    κ.on d = κ.on e := by
  unfold on; rw [h]

theorem id_injective : ColorMap.id.Injective := ⟨fun _ _ h => h, fun _ _ h => h⟩

@[simp] theorem id_on (d : Side) (k : Nat) : ColorMap.id.on d k = k := by
  unfold on id; cases isVertical d <;> rfl

end ColorMap

/-- The exchange of the colors `0` and `1`, keeping all other colors. -/
def swap01 (k : Nat) : Nat := if k = 0 then 1 else if k = 1 then 0 else k

theorem swap01_swap01 (k : Nat) : swap01 (swap01 k) = k := by
  unfold swap01
  by_cases h0 : k = 0
  · subst h0; rfl
  · by_cases h1 : k = 1
    · subst h1; rfl
    · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h0, ite_eq_right h1]

theorem swap01_injective {a b : Nat} (h : swap01 a = swap01 b) : a = b := by
  rw [← swap01_swap01 a, h, swap01_swap01]

/-- The renaming that exchanges the colors `0` and `1` on the vertical axis if `fv` holds, and
on the horizontal axis if `fh` holds. -/
def ColorMap.flips (fv fh : Bool) : ColorMap :=
  ⟨fun k => if fv then swap01 k else k, fun k => if fh then swap01 k else k⟩

theorem ColorMap.flips_injective (fv fh : Bool) : (ColorMap.flips fv fh).Injective := by
  constructor
  · intro a b h; cases fv
    · exact h
    · exact swap01_injective h
  · intro a b h; cases fh
    · exact h
    · exact swap01_injective h

/-- The renaming that maps the color `a` to `0`, the color `b` to `1`, and every other color
`k` to `k + 2`. -/
def toBinary (a b : Nat) (k : Nat) : Nat := if k = a then 0 else if k = b then 1 else k + 2

theorem toBinary_injective {a b : Nat} {k l : Nat}
    (h : toBinary a b k = toBinary a b l) : k = l := by
  unfold toBinary at h
  by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hla : l = a <;>
    by_cases hlb : l = b <;> simp_all <;> omega

theorem toBinary_le {a b k : Nat} (h : k = a ∨ k = b) : toBinary a b k ≤ 1 := by
  unfold toBinary
  by_cases ha : k = a
  · rw [ite_eq_left ha]; omega
  · rw [ite_eq_right ha, ite_eq_left (h.resolve_left ha)]; omega

/-! ## Images of tiles and of instances -/

/-- The image of a tile under a map of sides, given by its inverse `back`, followed by a
renaming of colors: the image has on the side `d` the renamed color of the tile on the side
`back d`. -/
def tileImg (back : Side → Side) (κ : ColorMap) (t : WangTile) : WangTile :=
  ⟨κ.vert (t.color (back .north)), κ.horiz (t.color (back .east)),
    κ.vert (t.color (back .south)), κ.horiz (t.color (back .west))⟩

theorem color_tileImg (back : Side → Side) (κ : ColorMap) (t : WangTile) (d : Side) :
    (tileImg back κ t).color d = κ.on d (t.color (back d)) := by
  cases d <;> rfl

theorem color_tileImg_side (σ : GridMap) (κ : ColorMap) (t : WangTile) (d : Side) :
    (tileImg σ.sideInv κ t).color (σ.side d) = κ.on (σ.side d) (t.color d) := by
  rw [color_tileImg, σ.sideInv_side]

theorem tileImg_injective (σ : GridMap) {κ : ColorMap} (hκ : κ.Injective) {t u : WangTile}
    (h : tileImg σ.sideInv κ t = tileImg σ.sideInv κ u) : t = u := by
  apply WangTile.ext_color
  intro d
  have := congrArg (fun v => v.color (σ.side d)) h
  simp only [color_tileImg_side] at this
  exact ColorMap.on_injective hκ _ this

/-- The image of a set of cells. -/
def setImg (σ : GridMap) (S : Cell → Prop) : Cell → Prop := fun c => S (σ.cellInv c)

/-- The image of a frame: the frame edge on the side `d` of the cell `c` of the image gets
the renamed color of the corresponding edge. -/
def frameImg (σ : GridMap) (κ : ColorMap) (frame : Cell → Side → Nat) : Cell → Side → Nat :=
  fun c d => κ.on d (frame (σ.cellInv c) (σ.sideInv d))

/-- The image of a placement of tiles. -/
def tilingImg (σ : GridMap) (κ : ColorMap) (tile : Cell → WangTile) : Cell → WangTile :=
  fun c => tileImg σ.sideInv κ (tile (σ.cellInv c))

/-- The image of a set of tiles. -/
def tilesImg (σ : GridMap) (κ : ColorMap) (T : List WangTile) : List WangTile :=
  T.map (tileImg σ.sideInv κ)

theorem setImg_neighbor (σ : GridMap) (S : Cell → Prop) (c : Cell) (d : Side) :
    setImg σ S (neighbor c d) ↔ S (neighbor (σ.cellInv c) (σ.sideInv d)) := by
  unfold setImg; rw [σ.cellInv_neighbor]

/-- **A symmetry maps tilings to tilings.** -/
theorem isWangTiling_img (σ : GridMap) (κ : ColorMap) {T : List WangTile} {S : Cell → Prop}
    {frame : Cell → Side → Nat} {tile : Cell → WangTile} (h : IsWangTiling T S frame tile) :
    IsWangTiling (tilesImg σ κ T) (setImg σ S) (frameImg σ κ frame) (tilingImg σ κ tile) := by
  intro c hc
  obtain ⟨hmem, hsides⟩ := h (σ.cellInv c) hc
  refine ⟨List.mem_map_of_mem hmem, fun d => ⟨fun hn => ?_, fun hn => ?_⟩⟩
  · rw [setImg_neighbor] at hn
    have e := (hsides (σ.sideInv d)).1 hn
    unfold tilingImg
    rw [color_tileImg, color_tileImg, σ.cellInv_neighbor, σ.sideInv_opposite,
      ColorMap.on_opposite, e]
  · rw [setImg_neighbor] at hn
    have e := (hsides (σ.sideInv d)).2 hn
    unfold tilingImg frameImg
    rw [color_tileImg, e]

/-- **A symmetry with injective renamings maps non-tilings to non-tilings**: a tiling of the
image comes from a tiling of the original instance. -/
theorem exists_wangTiling_of_img (σ : GridMap) {κ : ColorMap} (hκ : κ.Injective)
    {T : List WangTile} {S : Cell → Prop} {frame : Cell → Side → Nat} {tile' : Cell → WangTile}
    (h : IsWangTiling (tilesImg σ κ T) (setImg σ S) (frameImg σ κ frame) tile') :
    ∃ tile, IsWangTiling T S frame tile := by
  classical
  -- a preimage of the tile placed on the image of every cell
  have pre : ∀ c, S c → ∃ t ∈ T, tileImg σ.sideInv κ t = tile' (σ.cell c) := by
    intro c hc
    have hc' : setImg σ S (σ.cell c) := by unfold setImg; rw [σ.cellInv_cell]; exact hc
    exact List.mem_map.mp (h _ hc').1
  let tile : Cell → WangTile := fun c =>
    if hc : S c then Classical.choose (pre c hc) else default
  have htile : ∀ c (hc : S c), tile c ∈ T ∧ tileImg σ.sideInv κ (tile c) = tile' (σ.cell c) := by
    intro c hc
    have := Classical.choose_spec (pre c hc)
    simp only [tile, dite_eq_left hc]
    exact this
  refine ⟨tile, fun c hc => ⟨(htile c hc).1, fun d => ⟨fun hn => ?_, fun hn => ?_⟩⟩⟩
  · have hc' : setImg σ S (σ.cell c) := by unfold setImg; rw [σ.cellInv_cell]; exact hc
    have hn' : setImg σ S (neighbor (σ.cell c) (σ.side d)) := by
      rw [← σ.cell_neighbor]; unfold setImg; rw [σ.cellInv_cell]; exact hn
    have e := ((h _ hc').2 (σ.side d)).1 hn'
    rw [← σ.cell_neighbor, ← (htile c hc).2, ← (htile _ hn).2, ← σ.side_opposite,
      color_tileImg_side, color_tileImg_side, σ.side_opposite, ColorMap.on_opposite] at e
    exact ColorMap.on_injective hκ _ e
  · have hc' : setImg σ S (σ.cell c) := by unfold setImg; rw [σ.cellInv_cell]; exact hc
    have hn' : ¬ setImg σ S (neighbor (σ.cell c) (σ.side d)) := by
      rw [← σ.cell_neighbor]; unfold setImg; rw [σ.cellInv_cell]; exact hn
    have e := ((h _ hc').2 (σ.side d)).2 hn'
    rw [← (htile c hc).2, color_tileImg_side] at e
    unfold frameImg at e
    rw [σ.cellInv_cell, σ.sideInv_side] at e
    exact ColorMap.on_injective hκ _ e

/-- **A framed set has a tiling by `T` exactly if its image under a symmetry has a tiling by
the image of `T`** (for injective renamings of the colors). -/
theorem exists_wangTiling_iff_img (σ : GridMap) {κ : ColorMap} (hκ : κ.Injective)
    (T : List WangTile) (S : Cell → Prop) (frame : Cell → Side → Nat) :
    (∃ tile, IsWangTiling T S frame tile) ↔
      ∃ tile, IsWangTiling (tilesImg σ κ T) (setImg σ S) (frameImg σ κ frame) tile :=
  ⟨fun ⟨_, h⟩ => ⟨_, isWangTiling_img σ κ h⟩, fun ⟨_, h⟩ => exists_wangTiling_of_img σ hκ h⟩

/-! ## Regions map to regions -/

theorem adjacent_iff_neighbor (c e : Cell) : Adjacent c e ↔ ∃ d, e = neighbor c d := by
  obtain ⟨x, y⟩ := c
  obtain ⟨x', y'⟩ := e
  unfold Adjacent
  rw [exists_side]
  simp only [neighbor, Prod.mk.injEq]
  omega

theorem GridMap.adjacent_cell (σ : GridMap) {c e : Cell} (h : Adjacent c e) :
    Adjacent (σ.cell c) (σ.cell e) := by
  rw [adjacent_iff_neighbor] at h ⊢
  obtain ⟨d, rfl⟩ := h
  exact ⟨σ.side d, σ.cell_neighbor c d⟩

theorem joined_img (σ : GridMap) {S : Cell → Prop} {c e : Cell} (h : Joined S c e) :
    Joined (setImg σ S) (σ.cell c) (σ.cell e) := by
  induction h with
  | refl => exact Joined.refl _
  | step _ hadj hmem ih =>
    refine Joined.step ih (σ.adjacent_cell hadj) ?_
    unfold setImg; rw [σ.cellInv_cell]; exact hmem

theorem connected_img (σ : GridMap) {S : Cell → Prop} (h : Connected S) :
    Connected (setImg σ S) := by
  intro c e hc he
  have := joined_img σ (h _ _ hc he)
  rwa [σ.cell_cellInv, σ.cell_cellInv] at this

/-- **The image of a region under a grid map is a region.** -/
theorem isRegion_img (σ : GridMap) {S : Cell → Prop} (h : IsRegion S) : IsRegion (setImg σ S) := by
  obtain ⟨⟨c, hc⟩, ⟨cells, hcells⟩, hconn, hconn'⟩ := h
  refine ⟨⟨σ.cell c, ?_⟩, ⟨cells.map σ.cell, ?_⟩, connected_img σ hconn, ?_⟩
  · unfold setImg; rw [σ.cellInv_cell]; exact hc
  · intro e he
    rw [← σ.cell_cellInv e]
    exact List.mem_map_of_mem (hcells _ he)
  · exact connected_img σ (S := fun c => ¬ S c) hconn'

theorem setImg_inv (σ : GridMap) (S : Cell → Prop) (c : Cell) :
    setImg σ.inv (setImg σ S) c ↔ S c := by
  unfold setImg GridMap.inv; simp only; rw [σ.cellInv_cell]

/-- A set is a region exactly if its image under a grid map is a region. -/
theorem isRegion_img_iff (σ : GridMap) (S : Cell → Prop) : IsRegion (setImg σ S) ↔ IsRegion S := by
  constructor
  · intro h
    have := isRegion_img σ.inv h
    have e : setImg σ.inv (setImg σ S) = S := funext fun c => propext (setImg_inv σ S c)
    rwa [e] at this
  · exact isRegion_img σ

/-! ## The eight symmetries of the square -/

/-- The eight symmetries of the square: an optional exchange of the two coordinates, followed
by an optional reflection of the first coordinate and an optional reflection of the second. -/
structure Sym8 where
  /-- Exchange the coordinates `x` and `y` first. -/
  swap : Bool
  /-- Then reflect the first coordinate. -/
  flipX : Bool
  /-- Then reflect the second coordinate. -/
  flipY : Bool
deriving DecidableEq

/-- The list of the eight symmetries of the square. -/
def Sym8.all : List Sym8 :=
  [⟨false, false, false⟩, ⟨false, false, true⟩, ⟨false, true, false⟩, ⟨false, true, true⟩,
   ⟨true, false, false⟩, ⟨true, false, true⟩, ⟨true, true, false⟩, ⟨true, true, true⟩]

theorem Sym8.mem_all (g : Sym8) : g ∈ Sym8.all := by
  rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> decide

/-- The exchange of the coordinates acts on sides: the transposition `(x, y) ↦ (y, x)` maps
the north neighbor of a cell to the west neighbor of its image, and the east neighbor to the
south neighbor. -/
def swapSide : Side → Side
  | .north => .west
  | .east => .south
  | .south => .east
  | .west => .north

/-- The reflection of the first coordinate exchanges east and west. -/
def flipXSide : Side → Side
  | .north => .north
  | .east => .west
  | .south => .south
  | .west => .east

/-- The reflection of the second coordinate exchanges north and south. -/
def flipYSide : Side → Side
  | .north => .south
  | .east => .east
  | .south => .north
  | .west => .west

/-- The action of a symmetry of the square on sides. -/
def Sym8.side (g : Sym8) (d : Side) : Side :=
  let d1 := if g.swap then swapSide d else d
  let d2 := if g.flipX then flipXSide d1 else d1
  if g.flipY then flipYSide d2 else d2

/-- The inverse symmetry. -/
def Sym8.inv (g : Sym8) : Sym8 := if g.swap then ⟨true, g.flipY, g.flipX⟩ else g

/-- The action of a symmetry of the square on cells, with the reflections `x ↦ o - x` and
`y ↦ o - y`. With `o = L + 1` it maps the box `[1, L] × [1, L]` to itself. -/
def Sym8.cell (g : Sym8) (o : Int) (c : Cell) : Cell :=
  let p : Cell := if g.swap then (c.2, c.1) else c
  (if g.flipX then o - p.1 else p.1, if g.flipY then o - p.2 else p.2)

/-- A symmetry of the square, with the offset `o`, as a grid map. -/
def Sym8.toGridMap (g : Sym8) (o : Int) : GridMap where
  cell := g.cell o
  cellInv := g.inv.cell o
  side := g.side
  sideInv := g.inv.side
  cellInv_cell := by
    intro c
    obtain ⟨x, y⟩ := c
    rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> simp [Sym8.cell, Sym8.inv] <;> omega
  cell_cellInv := by
    intro c
    obtain ⟨x, y⟩ := c
    rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> simp [Sym8.cell, Sym8.inv] <;> omega
  sideInv_side := by
    intro d; rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> cases d <;> rfl
  side_sideInv := by
    intro d; rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> cases d <;> rfl
  cell_neighbor := by
    intro c d
    obtain ⟨x, y⟩ := c
    rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> cases d <;>
      simp [Sym8.cell, Sym8.side, neighbor, swapSide, flipXSide, flipYSide] <;> omega
  side_opposite := by
    intro d; rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> cases d <;> rfl

@[simp] theorem Sym8.toGridMap_side (g : Sym8) (o : Int) : (g.toGridMap o).side = g.side := rfl
@[simp] theorem Sym8.toGridMap_sideInv (g : Sym8) (o : Int) :
    (g.toGridMap o).sideInv = g.inv.side := rfl
@[simp] theorem Sym8.toGridMap_cell (g : Sym8) (o : Int) : (g.toGridMap o).cell = g.cell o := rfl
@[simp] theorem Sym8.toGridMap_cellInv (g : Sym8) (o : Int) :
    (g.toGridMap o).cellInv = g.inv.cell o := rfl

/-- With the offset `L + 1`, a symmetry of the square maps the box `[1, L] × [1, L]` to
itself. -/
theorem Sym8.cell_mem_box (g : Sym8) (L : Int) (c : Cell) (h1 : 1 ≤ c.1) (h2 : c.1 ≤ L)
    (h3 : 1 ≤ c.2) (h4 : c.2 ≤ L) :
    1 ≤ (g.cell (L + 1) c).1 ∧ (g.cell (L + 1) c).1 ≤ L ∧
      1 ≤ (g.cell (L + 1) c).2 ∧ (g.cell (L + 1) c).2 ≤ L := by
  obtain ⟨x, y⟩ := c
  simp only at h1 h2 h3 h4
  rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> simp [Sym8.cell] <;> omega

theorem Sym8.inv_side_side (g : Sym8) (d : Side) : g.inv.side (g.side d) = d :=
  (g.toGridMap 0).sideInv_side d

theorem Sym8.side_inv_side (g : Sym8) (d : Side) : g.side (g.inv.side d) = d :=
  (g.toGridMap 0).side_sideInv d

end Tiling.Wang4
