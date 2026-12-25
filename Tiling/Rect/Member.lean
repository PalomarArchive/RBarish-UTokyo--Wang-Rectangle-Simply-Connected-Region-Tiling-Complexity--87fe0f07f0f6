module

public import Tiling.Machines.RegionMember
public import Tiling.Rect.Check
import Lean.Elab.Tactic.Omega

/-!
# Tiling by a fixed set of rectangles is in NP

A certificate describes the region by a root, directions and ranks, and the tiling by the
anchor of every cell and the size at every anchor.
-/

@[expose] public section

namespace Tiling

open Complexity Complexity.Planar Complexity.Planar.Chk

/-- The verifier for tilings by the rectangles of `sizes`. -/
def rectV (sizes : List (Nat × Nat)) : Chk 16 :=
  .both (CellV.wfAllC sizes.length)
    (.both (CellV.regionC sizes.length) (CellV.rectC sizes.length sizes))

/-- **For every finite set of rectangles, the tiling problem is in NP.** -/
theorem rectTiling_inNP (sizes : List (Nat × Nat)) : InNP (RectTiling sizes) := by
  apply inNP_of_checks (S := 14) (CellV.certLen sizes.length) (CellV.certE sizes.length)
    (rectV sizes) (CellV.certE_eval sizes.length) (CellV.certLen_mono sizes.length)
    (7 * (sizes.length + 5)) 4 (CellV.certLen_le sizes.length)
  intro x
  constructor
  · rintro ⟨hreg, placed, htil⟩
    obtain ⟨ax, ay, ty, hb, hrect⟩ := exists_rectCert sizes (wordCells x) x.length (cellBit x)
      (wordCells_natCast x) (wordCells_bound x) placed htil
    let til : Nat → Nat → Nat → Nat := fun a b f =>
      if f = 4 then ax a b else if f = 5 then ay a b else ty a b
    have htil' : ∀ a b f, til a b f < CellV.width sizes.length x.length := by
      intro a b f
      have h1 := hb a b
      have hsq : x.length + 1 ≤ (x.length + 1) * (x.length + 1) := Nat.le_mul_self _
      simp only [til]
      unfold CellV.width
      split
      · omega
      · split <;> omega
    obtain ⟨val, hval, hfield, hwf, hregion⟩ :=
      CellV.holds_of_isRegion sizes.length x til htil' hreg
    refine ⟨CellV.certOf sizes.length x.length val, CellV.certOf_length _ _ _, ?_⟩
    unfold rectV
    rw [holds_both, holds_both, CellV.holds_wfAllC]
    refine ⟨hwf, hregion _ rfl, ?_⟩
    rw [CellV.holds_rectC sizes.length sizes _ _ x.length rfl hwf, CellV.cellBitV_eq]
    intro a b ha hb' hc
    exact RectCellOK.congr ha hb'
      (fun p q hp hq => ((hfield p q 4 hp hq (by omega)).trans (hval p q 4 (by omega))).trans rfl)
      (fun p q hp hq => ((hfield p q 5 hp hq (by omega)).trans (hval p q 5 (by omega))).trans rfl)
      (fun p q hp hq => ((hfield p q 6 hp hq (by omega)).trans (hval p q 6 (by omega))).trans rfl)
      (hrect a b ha hb' hc)
  · rintro ⟨w, _, hv⟩
    unfold rectV at hv
    rw [holds_both, holds_both, CellV.holds_wfAllC] at hv
    obtain ⟨hwf, hregion, hrect⟩ := hv
    have hwf' : CellV.AllWF sizes.length (pairWords x w) x.length := hwf
    refine ⟨CellV.isRegion_of_holds sizes.length x w _ rfl hwf' hregion, ?_⟩
    rw [CellV.holds_rectC sizes.length sizes _ _ x.length rfl hwf'] at hrect
    exact isRectTiling_of_cert sizes (wordCells x) x.length _ (CellV.wordCells_iff_cellBitV x w)
      (wordCells_bound x) _ _ _ hrect

end Tiling
