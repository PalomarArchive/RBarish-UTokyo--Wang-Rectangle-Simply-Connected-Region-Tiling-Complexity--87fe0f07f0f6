module

public import Tiling.Wang.Member
import Lean.Elab.Tactic.Omega

/-!
# Frames with the colors `0` and `1`

The tiling problem for a fixed set of Wang tiles stays in NP if the frames are restricted to
the colors `0` and `1`. The verifier tests in addition that every color that the word marks,
on any side of any cell, is one of these two colors. This test does not depend on the
certificate.
-/

@[expose] public section

namespace Tiling

open Complexity Complexity.Planar Complexity.Planar.Chk

namespace CellV

/-- Every color that the word marks on the side `d` of the current cell is `0` or `1`. -/
def binarySideC (d : Side) : C :=
  .all s11 (E sL) (caseMark d (E s11) (fun m => if m then reqLt (E s11) (k 2) else .ok))

theorem holds_binarySideC (u : List Bool) (ρ : Fin 16 → Nat) (d : Side) (L x y : Nat)
    (hL : ρ sL = L) (hx : ρ sx = x) (hy : ρ sy = y) :
    Holds u (binarySideC d) ρ ↔ ∀ c, c < L → markV u L x y d c = true → c < 2 := by
  subst hL hx hy
  have key : ∀ c, Holds u (caseMark d (E s11)
      (fun m => if m then reqLt (E s11) (k 2) else .ok)) (setSlot ρ s11 c) ↔
      (markV u (ρ sL) (ρ sx) (ρ sy) d c = true → c < 2) := by
    intro c
    have eL : (setSlot ρ s11 c) sL = ρ sL := setSlot_other ρ (by decide) c
    have ex : (setSlot ρ s11 c) sx = ρ sx := setSlot_other ρ (by decide) c
    have ey : (setSlot ρ s11 c) sy = ρ sy := setSlot_other ρ (by decide) c
    have ec : (E s11).eval (setSlot ρ s11 c) = c := setSlot_same ρ s11 c
    have ek : (k 2 : X).eval (setSlot ρ s11 c) = 2 := rfl
    rw [holds_caseMark, eL, ex, ey, ec]
    cases markV u (ρ sL) (ρ sx) (ρ sy) d c
    · simp
    · rw [ite_eq_left rfl, holds_reqLt, ec, ek]
      simp
  unfold binarySideC
  rw [holds_all]
  exact ⟨fun h c hc => (key c).mp (h c hc), fun h c hc => (key c).mpr (h c hc)⟩

/-- **The check for frames with the colors `0` and `1`.** -/
def binaryC : C :=
  allCells (.both (binarySideC .north) (.both (binarySideC .east)
    (.both (binarySideC .south) (binarySideC .west))))

theorem holds_binaryC (u : List Bool) (ρ : Fin 16 → Nat) (L : Nat) (hL : ρ sL = L) :
    Holds u binaryC ρ ↔
      ∀ x y, x ≤ L → y ≤ L → ∀ d c, c < L → markV u L x y d c = true → c < 2 := by
  subst hL
  have key : ∀ a b d, Holds u (binarySideC d) (setSlot (setSlot ρ sx a) sy b) ↔
      ∀ c, c < ρ sL → markV u (ρ sL) a b d c = true → c < 2 := fun a b d =>
    holds_binarySideC u _ d (ρ sL) a b (cellEnv_other ρ a b sL (by decide) (by decide))
      (cellEnv_x ρ a b) (cellEnv_y ρ a b)
  unfold binaryC
  rw [holds_allCells]
  simp only [holds_both, key]
  constructor
  · intro h x y hx hy d
    obtain ⟨h1, h2, h3, h4⟩ := h x y hx hy
    cases d <;> assumption
  · intro h a b ha hb
    exact ⟨h a b ha hb .north, h a b ha hb .east, h a b ha hb .south, h a b ha hb .west⟩

end CellV

/-- The marks of a word are the marks at cells with natural coordinates below its length. -/
theorem binaryFrame_iff (x : List Bool) :
    BinaryFrame x ↔ ∀ a b : Nat, a ≤ x.length → b ≤ x.length → ∀ d c, c < x.length →
      wordMarks x ((a : Int), (b : Int)) d c → c < 2 := by
  constructor
  · intro h a b _ _ d c _ hm
    have := h _ d c hm
    omega
  · intro h c d k hm
    have hm' : wordMarks x ((c.1.toNat : Int), (c.2.toNat : Int)) d k := by
      unfold wordMarks at hm ⊢
      simp only [Int.toNat_natCast]
      exact hm
    have hk := mark_bound x _ _ d k hm'
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hm
    have h1 := pair_ge (pair c.1.toNat c.2.toNat) (pair d.index k)
    have h2 := pair_ge c.1.toNat c.2.toNat
    have := h c.1.toNat c.2.toNat (by omega) (by omega) d k hk hm'
    omega

/-- The verifier for tilings by the Wang tiles of `T` with frames of the colors `0` and
`1`. -/
def wangBinaryV (T : List WangTile) : Chk 16 := .both CellV.binaryC (wangV T)

/-- **For every finite set of Wang tiles, the tiling problem for framed regions whose frames
have the colors `0` and `1` is in NP.** -/
theorem wangTilingBinary_inNP (T : List WangTile) : InNP (WangTilingBinary T) := by
  apply inNP_of_checks (S := 14) (CellV.certLen T.length) (CellV.certE T.length)
    (wangBinaryV T) (CellV.certE_eval T.length) (CellV.certLen_mono T.length)
    (7 * (T.length + 5)) 4 (CellV.certLen_le T.length)
  intro x
  have hbin : ∀ w : List Bool, Holds (pairWords x w) CellV.binaryC
      (fun t => if t = 0 then x.length else (pairWords x w).length) ↔ BinaryFrame x := by
    intro w
    rw [CellV.holds_binaryC _ _ x.length rfl, binaryFrame_iff]
    constructor
    · intro h a b ha hb d c hc hm
      exact h a b ha hb d c hc ((CellV.markV_pair x w a b d c).mpr hm)
    · intro h a b ha hb d c hc hm
      exact h a b ha hb d c hc ((CellV.markV_pair x w a b d c).mp hm)
  unfold WangTilingBinary wangBinaryV
  rw [wangV_spec T x]
  constructor
  · rintro ⟨hb, w, hw, hv⟩
    exact ⟨w, hw, (hbin w).mpr hb, hv⟩
  · rintro ⟨w, hw, hb, hv⟩
    exact ⟨(hbin w).mp hb, w, hw, hv⟩

end Tiling
