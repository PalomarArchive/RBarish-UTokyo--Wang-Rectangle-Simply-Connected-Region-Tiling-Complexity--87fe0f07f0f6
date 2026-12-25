module

public import Tiling.Machines.RegionCheck
public import Tiling.Rect.Cert
import Lean.Elab.Tactic.Omega

/-!
# The check for tilings by rectangles

The fields `4` and `5` of a cell hold the coordinates of its anchor, and the field `6` of an
anchor holds the index of the size of its rectangle. The check holds exactly if the local
condition `Tiling.RectCellOK` holds at every cell of the set.
-/

@[expose] public section

namespace Tiling

open Complexity Complexity.Planar Complexity.Planar.Chk

namespace CellV

variable (K : Nat)

/-- The cell `(s9 + s12, s10 + s13)` belongs to the set and names the anchor `(s9, s10)`. -/
def rectInnerC : C :=
  .both (reqCell (.add (E s9) (E s12)) (.add (E s10) (E s13)))
    (readG K (.add (E s9) (E s12)) (.add (E s10) (E s13)) 4 s14
      (readG K (.add (E s9) (E s12)) (.add (E s10) (E s13)) 5 s15
        (.both (reqEq (E s14) (E s9)) (reqEq (E s15) (E s10)))))

theorem holds_rectInnerC (u : List Bool) (ρ : Fin 16 → Nat) (L a b i j : Nat)
    (hL : ρ sL = L) (h9 : ρ s9 = a) (h10 : ρ s10 = b) (h12 : ρ s12 = i) (h13 : ρ s13 = j)
    (hwf : AllWF K u L) :
    Holds u (rectInnerC K) ρ ↔
      cellBitV u L (a + i) (b + j) = true ∧ a + i ≤ L ∧ b + j ≤ L ∧
        fieldU K u L (a + i) (b + j) 4 = a ∧ fieldU K u L (a + i) (b + j) 5 = b := by
  subst hL h9 h10 h12 h13
  have key1 : ∀ v w, Holds u (.both (reqEq (E s14) (E s9)) (reqEq (E s15) (E s10)))
      (setSlot (setSlot ρ s14 v) s15 w) ↔ v = ρ s9 ∧ w = ρ s10 := by
    intro v w
    rw [holds_both, holds_reqEq, holds_reqEq]
    have e1 : (E s14).eval (setSlot (setSlot ρ s14 v) s15 w) = v := by
      simp [E, setSlot, s14, s15]
    have e2 : (E s9).eval (setSlot (setSlot ρ s14 v) s15 w) = ρ s9 := by
      simp [E, setSlot, s9, s14, s15]
    have e3 : (E s15).eval (setSlot (setSlot ρ s14 v) s15 w) = w := by simp [E, setSlot]
    have e4 : (E s10).eval (setSlot (setSlot ρ s14 v) s15 w) = ρ s10 := by
      simp [E, setSlot, s10, s14, s15]
    rw [e1, e2, e3, e4]
  have key2 : ∀ v, Holds u (readG K (.add (E s9) (E s12)) (.add (E s10) (E s13)) 5 s15
      (.both (reqEq (E s14) (E s9)) (reqEq (E s15) (E s10)))) (setSlot ρ s14 v) ↔ _ := fun v =>
    holds_readG K u _ _ 5 s15 _ (setSlot ρ s14 v) (ρ sL) (ρ s9 + ρ s12) (ρ s10 + ρ s13)
      (setSlot_other ρ (by decide) v)
      (by simp [Ex.eval, E, setSlot, s9, s12, s14])
      (by simp [Ex.eval, E, setSlot, s10, s13, s14]) rfl rfl (by decide) (by omega) hwf
  unfold rectInnerC
  rw [holds_both, holds_reqCell' u _ _ ρ (ρ sL) (ρ s9 + ρ s12) (ρ s10 + ρ s13) rfl rfl rfl,
    holds_readG K u _ _ 4 s14 _ ρ (ρ sL) (ρ s9 + ρ s12) (ρ s10 + ρ s13) rfl rfl rfl rfl rfl
      (by decide) (by omega) hwf,
    key2, key1]
  constructor
  · rintro ⟨h1, h2, h3, _, _, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, h2, h3, h4, h5⟩

/-- The conditions of a rectangle of width `w` and height `h` with the anchor `(s9, s10)`. -/
def rectSizeC (w h : Nat) : C :=
  .both (reqLe (E s9) (E sx)) (.both (reqLt (E sx) (.add (E s9) (k w)))
    (.both (reqLe (E s10) (E sy)) (.both (reqLt (E sy) (.add (E s10) (k h)))
      (.all s12 (k w) (.all s13 (k h) (rectInnerC K))))))

theorem holds_rectSizeC (u : List Bool) (ρ : Fin 16 → Nat) (w h L x y a b : Nat)
    (hL : ρ sL = L) (hx : ρ sx = x) (hy : ρ sy = y) (h9 : ρ s9 = a) (h10 : ρ s10 = b)
    (hwf : AllWF K u L) :
    Holds u (rectSizeC K w h) ρ ↔
      RectAt L (cellBitV u L) (fun p q => fieldU K u L p q 4) (fun p q => fieldU K u L p q 5)
        w h a b x y := by
  subst hL hx hy h9 h10
  have key : ∀ i j, Holds u (rectInnerC K) (setSlot (setSlot ρ s12 i) s13 j) ↔ _ := fun i j =>
    holds_rectInnerC K u (setSlot (setSlot ρ s12 i) s13 j) (ρ sL) (ρ s9) (ρ s10) i j
      (by simp [setSlot, sL, s12, s13]) (by simp [setSlot, s9, s12, s13])
      (by simp [setSlot, s10, s12, s13]) (by simp [setSlot, s12, s13]) (by simp [setSlot]) hwf
  unfold rectSizeC RectAt
  simp only [holds_both, holds_reqLe, holds_reqLt, holds_all]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, fun i j hi hj => (key i j).mp (h5 i hi j hj)⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, fun i hi j hj => (key i j).mpr (h5 i j hi hj)⟩

/-- The index in the slot `s11` names a size of the list, and the conditions of a rectangle of
this size hold. -/
def rectTypeC (sizes : List (Nat × Nat)) : C :=
  .both (reqLt (E s11) (k sizes.length))
    (listCases s11 sizes 0 (fun p => rectSizeC K p.1 p.2))

theorem holds_rectTypeC (sizes : List (Nat × Nat)) (u : List Bool) (ρ : Fin 16 → Nat)
    (L x y a b t : Nat) (hL : ρ sL = L) (hx : ρ sx = x) (hy : ρ sy = y) (h9 : ρ s9 = a)
    (h10 : ρ s10 = b) (h11 : ρ s11 = t) (hwf : AllWF K u L) :
    Holds u (rectTypeC K sizes) ρ ↔
      ∃ w h, sizes[t]? = some (w, h) ∧
        RectAt L (cellBitV u L) (fun p q => fieldU K u L p q 4)
          (fun p q => fieldU K u L p q 5) w h a b x y := by
  unfold rectTypeC
  rw [holds_both, holds_reqLt, holds_listCases]
  constructor
  · rintro ⟨hlt, hall⟩
    have hlt' : t < sizes.length := by rw [← h11]; exact hlt
    refine ⟨sizes[t].1, sizes[t].2, List.getElem?_eq_getElem hlt', ?_⟩
    exact (holds_rectSizeC K u ρ _ _ L x y a b hL hx hy h9 h10 hwf).mp
      (hall t hlt' (by omega))
  · rintro ⟨w, h, hsz, hr⟩
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hsz
    refine ⟨by rw [← h11] at hlt; exact hlt, fun i hi heq => ?_⟩
    have hit : i = t := by omega
    subst hit
    rw [hget]
    exact (holds_rectSizeC K u ρ w h L x y a b hL hx hy h9 h10 hwf).mpr hr

/-- The local condition of a tiling by rectangles at the current cell. -/
def rectCellC (sizes : List (Nat × Nat)) : C :=
  readG K (E sx) (E sy) 4 s9 (readG K (E sx) (E sy) 5 s10
    (readG K (E s9) (E s10) 6 s11 (rectTypeC K sizes)))

theorem holds_rectCellC (sizes : List (Nat × Nat)) (u : List Bool) (ρ : Fin 16 → Nat)
    (L x y : Nat) (hL : ρ sL = L) (hx : ρ sx = x) (hy : ρ sy = y) (hwf : AllWF K u L) :
    Holds u (rectCellC K sizes) ρ ↔ x ≤ L ∧ y ≤ L ∧
      RectCellOK sizes L (cellBitV u L) (fun p q => fieldU K u L p q 4)
        (fun p q => fieldU K u L p q 5) (fun p q => fieldU K u L p q 6) x y := by
  subst hL hx hy
  have key1 : ∀ a b t, Holds u (rectTypeC K sizes)
      (setSlot (setSlot (setSlot ρ s9 a) s10 b) s11 t) ↔ _ := fun a b t =>
    holds_rectTypeC K sizes u (setSlot (setSlot (setSlot ρ s9 a) s10 b) s11 t) (ρ sL) (ρ sx)
      (ρ sy) a b t
      (by simp [setSlot, sL, s9, s10, s11]) (by simp [setSlot, sx, s9, s10, s11])
      (by simp [setSlot, sy, s9, s10, s11]) (by simp [setSlot, s9, s10, s11])
      (by simp [setSlot, s10, s11]) (by simp [setSlot]) hwf
  have key2 : ∀ a b, Holds u (readG K (E s9) (E s10) 6 s11 (rectTypeC K sizes))
      (setSlot (setSlot ρ s9 a) s10 b) ↔ _ := fun a b =>
    holds_readG K u (E s9) (E s10) 6 s11 _ (setSlot (setSlot ρ s9 a) s10 b) (ρ sL) a b
      (by simp [setSlot, sL, s9, s10]) (by simp [E, setSlot, s9, s10]) (by simp [E, setSlot])
      rfl rfl (by decide) (by omega) hwf
  have key3 : ∀ a, Holds u (readG K (E sx) (E sy) 5 s10
      (readG K (E s9) (E s10) 6 s11 (rectTypeC K sizes))) (setSlot ρ s9 a) ↔ _ := fun a =>
    holds_readG K u (E sx) (E sy) 5 s10 _ (setSlot ρ s9 a) (ρ sL) (ρ sx) (ρ sy)
      (setSlot_other ρ (by decide) a) (setSlot_other ρ (by decide) a)
      (setSlot_other ρ (by decide) a) rfl rfl (by decide) (by omega) hwf
  unfold rectCellC RectCellOK
  rw [holds_readG K u (E sx) (E sy) 4 s9 _ ρ (ρ sL) (ρ sx) (ρ sy) rfl rfl rfl rfl rfl
      (by decide) (by omega) hwf, key3, key2, key1]
  constructor
  · rintro ⟨h1, h2, _, _, h3, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h1, h2, h3, h4, h5⟩

/-- **The check for tilings by rectangles.** -/
def rectC (sizes : List (Nat × Nat)) : C :=
  allCells (caseCell (E sx) (E sy) (fun c => if c then rectCellC K sizes else .ok))

theorem holds_rectC (sizes : List (Nat × Nat)) (u : List Bool) (ρ : Fin 16 → Nat) (L : Nat)
    (hL : ρ sL = L) (hwf : AllWF K u L) :
    Holds u (rectC K sizes) ρ ↔
      ∀ x y, x ≤ L → y ≤ L → cellBitV u L x y = true →
        RectCellOK sizes L (cellBitV u L) (fun p q => fieldU K u L p q 4)
          (fun p q => fieldU K u L p q 5) (fun p q => fieldU K u L p q 6) x y := by
  subst hL
  have key : ∀ a b, Holds u (caseCell (E sx) (E sy)
      (fun c => if c then rectCellC K sizes else .ok)) (setSlot (setSlot ρ sx a) sy b) ↔
      (cellBitV u (ρ sL) a b = true → a ≤ ρ sL ∧ b ≤ ρ sL ∧
        RectCellOK sizes (ρ sL) (cellBitV u (ρ sL)) (fun p q => fieldU K u (ρ sL) p q 4)
          (fun p q => fieldU K u (ρ sL) p q 5) (fun p q => fieldU K u (ρ sL) p q 6) a b) := by
    intro a b
    have eL := cellEnv_other ρ a b sL (by decide) (by decide)
    have ex : (E sx).eval (setSlot (setSlot ρ sx a) sy b) = a := cellEnv_x ρ a b
    have ey : (E sy).eval (setSlot (setSlot ρ sx a) sy b) = b := cellEnv_y ρ a b
    rw [holds_caseCell, eL, ex, ey]
    cases hc : cellBitV u (ρ sL) a b
    · simp
    · rw [ite_eq_left rfl,
        holds_rectCellC K sizes u _ (ρ sL) a b eL (cellEnv_x ρ a b) (cellEnv_y ρ a b) hwf]
      simp
  unfold rectC
  rw [holds_allCells]
  constructor
  · intro h x y hx hy hc; exact ((key x y).mp (h x y hx hy) hc).2.2
  · intro h a b ha hb; exact (key a b).mpr (fun hc => ⟨ha, hb, h a b ha hb hc⟩)

end CellV

end Tiling
