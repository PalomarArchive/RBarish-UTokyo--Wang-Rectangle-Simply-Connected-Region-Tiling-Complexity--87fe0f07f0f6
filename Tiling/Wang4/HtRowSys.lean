module

public import Tiling.Wang4.HtPotSys
public import Tiling.Wang4.Table
import Lean.Elab.Tactic.Omega

/-!
# The palette `{1, 2, 4, 9}`: heights of rows

The palette `{1, 2, 4, 9}` is the set of binary words `nesw` with `e + s + w = 1` and
`n ≤ w`: every cell has the color `1` on exactly one of its east, south and west sides, and the
north side may have the color `1` only if the west side has it.

In a row of cells, the vertical edges are the *cuts*; the cut `(X, y)` is the east side of the
cell `(X, y)`. Integer *heights* `g` on the cuts describe a tiling: the south side of the cell
`(X, y)` has the color `g (X, y) - g (X - 1, y)`, and a cut `(X, y)` has the color of the parity
of `X - g (X, y)`. The conditions on the heights at a cell (`RowCellOK`) are:

* `a ≤ b ≤ a + 1` for the heights `a`, `b` of its west and east cuts, and `b = a + 1` only if
  `X - 1 - a` is even (a cell with south color `1` has west and east color `0`);
* the parities at the boundary edges on the west and east side agree with the frame, and
  `X - 1 - a` is odd if the north side is a boundary edge of color `1`;
* `b = a` if the south side is a boundary edge (whose frame color is then `0`);
* `d ≤ a + 1` and `b ≤ max a c` if there is a cell below, with the heights `c`, `d` of its west
  and east cuts.

Heights that satisfy the conditions at all cells give a tiling (`isWangTiling_of_rowOK`): the
tile at a cell is read from the heights, and its north side has the south color of the cell
above. The last condition guarantees that below a cell with south color `1` the west color is
`1`.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo

/-- The conditions on the heights `g` of the cuts at the cell `c`. -/
def RowCellOK (S : Cell → Prop) (frame : Cell → Side → Nat) (g : Cell → Int) (c : Cell) : Prop :=
  (g (c.1 - 1, c.2) ≤ g c ∧ g c ≤ g (c.1 - 1, c.2) + 1 ∧
    (g c = g (c.1 - 1, c.2) + 1 → (c.1 - 1 - g (c.1 - 1, c.2)) % 2 = 0)) ∧
  (¬ S (c.1 - 1, c.2) → (c.1 - 1 - g (c.1 - 1, c.2) - frame c .west) % 2 = 0) ∧
  (¬ S (c.1 + 1, c.2) → (c.1 - g c - frame c .east) % 2 = 0) ∧
  (¬ S (c.1, c.2 - 1) → frame c .north = 1 → (c.1 - 1 - g (c.1 - 1, c.2)) % 2 = 1) ∧
  (¬ S (c.1, c.2 + 1) → g c = g (c.1 - 1, c.2)) ∧
  (S (c.1, c.2 + 1) → g (c.1, c.2 + 1) ≤ g (c.1 - 1, c.2) + 1 ∧
    (g c ≤ g (c.1 - 1, c.2) ∨ g c ≤ g (c.1 - 1, c.2 + 1)))

/-- The color of the cut `(X, y)` read from the heights: the parity of `X - g (X, y)`. -/
def cutColor (g : Cell → Int) (X y : Int) : Nat := ((X - g (X, y)) % 2).toNat

open Classical in
/-- The tile read from the heights at the cell `c`. -/
noncomputable def rowTile (S : Cell → Prop) (frame : Cell → Side → Nat) (g : Cell → Int)
    (c : Cell) : WangTile :=
  ⟨if S (c.1, c.2 - 1) then (g (c.1, c.2 - 1) - g (c.1 - 1, c.2 - 1)).toNat else frame c .north,
    cutColor g c.1 c.2, (g c - g (c.1 - 1, c.2)).toNat, cutColor g (c.1 - 1) c.2⟩

theorem cutColor_le (g : Cell → Int) (X y : Int) : cutColor g X y ≤ 1 := by
  unfold cutColor
  omega

section

variable {S : Cell → Prop} {frame : Cell → Side → Nat} {g : Cell → Int}

theorem rowTile_north_in {X y : Int} (h : S (X, y - 1)) :
    (rowTile S frame g (X, y)).north = (g (X, y - 1) - g (X - 1, y - 1)).toNat := by
  unfold rowTile
  simp only [h, ↓reduceIte]

theorem rowTile_north_out {X y : Int} (h : ¬ S (X, y - 1)) :
    (rowTile S frame g (X, y)).north = frame (X, y) .north := by
  unfold rowTile
  simp only [h, ↓reduceIte]

/-- **Heights give a tiling.** If the heights satisfy the conditions at every cell of `S`, the
frame has the colors `0` and `1`, and the south sides of `S` on the boundary have the frame
color `0`, the tiles read from the heights form a tiling of `S` by `{1, 2, 4, 9}`. -/
theorem isWangTiling_of_rowOK (hbin : ∀ c, S c → FrameBin S frame c)
    (hsouth : ∀ c, S c → ¬ S (c.1, c.2 + 1) → frame c .south = 0)
    (h : ∀ c, S c → RowCellOK S frame g c) :
    IsWangTiling (paletteTiles [1, 2, 4, 9]) S frame (rowTile S frame g) := by
  intro c hc
  obtain ⟨X, y⟩ := c
  obtain ⟨⟨h1, h2, h3⟩, hw, he, hn, hs, hb⟩ := h _ hc
  simp only at h1 h2 h3 hw he hn hs hb
  have hcolor : ∀ d, (rowTile S frame g (X, y)).color d =
      match d with
      | .north => (rowTile S frame g (X, y)).north
      | .east => ((X - g (X, y)) % 2).toNat
      | .south => (g (X, y) - g (X - 1, y)).toNat
      | .west => ((X - 1 - g (X - 1, y)) % 2).toNat := by
    intro d
    cases d <;> rfl
  refine ⟨?_, fun d => ⟨fun hnb => ?_, fun hnb => ?_⟩⟩
  · -- the tile belongs to the palette
    rw [mem_palette_1_2_4_9]
    have hnorth : (rowTile S frame g (X, y)).north ≤ (((X - 1 - g (X - 1, y)) % 2).toNat) ∧
        (rowTile S frame g (X, y)).north ≤ 1 := by
      by_cases hup : S (X, y - 1)
      · rw [rowTile_north_in hup]
        obtain ⟨⟨u1, u2, u3⟩, -, -, -, -, ub⟩ := h _ hup
        simp only [Int.sub_add_cancel] at u1 u2 u3 ub
        obtain ⟨ub1, ub2⟩ := ub hc
        by_cases hm : g (X, y - 1) = g (X - 1, y - 1) + 1
        · have := u3 hm
          omega
        · omega
      · rw [rowTile_north_out hup]
        have hb1 := hbin _ hc .north hup
        by_cases hf : frame (X, y) .north = 1
        · have := hn hup hf
          omega
        · omega
    refine ⟨⟨hnorth.2, cutColor_le _ _ _, by simp only [rowTile]; omega,
      cutColor_le _ _ _⟩, ?_, ?_⟩
    · simp only [rowTile, cutColor]
      by_cases hm : g (X, y) = g (X - 1, y) + 1
      · have := h3 hm
        omega
      · omega
    · exact hnorth.1
  · -- the neighbors agree
    cases d with
    | north =>
      simp only [neighbor] at hnb ⊢
      rw [hcolor, rowTile_north_in hnb]
      simp only [Side.opposite, WangTile.color, rowTile]
    | south =>
      simp only [neighbor] at hnb ⊢
      have hup : S (X, y + 1 - 1) := by simp only [Int.add_sub_cancel]; exact hc
      simp only [Side.opposite, WangTile.color, rowTile_north_in hup, Int.add_sub_cancel]
      simp only [rowTile]
    | east =>
      simp only [neighbor, Side.opposite, WangTile.color, rowTile, Int.add_sub_cancel]
    | west =>
      simp only [neighbor, Side.opposite, WangTile.color, rowTile]
  · -- the frame
    have hb1 := hbin _ hc d hnb
    cases d with
    | north =>
      simp only [neighbor] at hnb
      simp only [WangTile.color, rowTile_north_out hnb]
    | south =>
      simp only [neighbor] at hnb hb1
      have := hs hnb
      have := hsouth _ hc hnb
      simp only [WangTile.color, rowTile]
      omega
    | east =>
      simp only [neighbor] at hnb hb1
      have := he hnb
      simp only [WangTile.color, rowTile, cutColor]
      omega
    | west =>
      simp only [neighbor] at hnb hb1
      have := hw hnb
      simp only [WangTile.color, rowTile, cutColor]
      omega

end

end Tiling.Wang4
