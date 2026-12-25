module

public import Tiling.Machines.Cells
import Lean.Elab.Tactic.Omega

/-!
# The check for regions

The fields `0` and `1` of a cell hold its direction and its rank, and the fields `2` and `3`
of the cell `(0, 0)` hold the coordinates of the root. The check holds exactly if these
values are a certificate of a region in the sense of `Tiling.RegionCert`.
-/

@[expose] public section

namespace Tiling

open Complexity Complexity.Planar Complexity.Planar.Chk

namespace CellV

variable (K : Nat)

/-- The cell `(px, py)` lies in the box, is of the same kind as the current cell, and has a
smaller rank than the rank in the slot `s6`. -/
def parentC (px py : X) : C :=
  .both (sameCellC px py (E sx) (E sy)) (readG K px py 1 s8 (reqLt (E s8) (E s6)))

theorem holds_parentC (u : List Bool) (px py : X) (ρ : Fin 16 → Nat) (L x y r px' py' : Nat)
    (hL : ρ sL = L) (hx : ρ sx = x) (hy : ρ sy = y) (hr : ρ s6 = r)
    (hpx : px.eval ρ = px') (hpy : py.eval ρ = py')
    (hfx : px.fresh s8 = true) (hfy : py.fresh s8 = true) (hwf : AllWF K u L) :
    Holds u (parentC K px py) ρ ↔
      cellBitV u L px' py' = cellBitV u L x y ∧ px' ≤ L ∧ py' ≤ L ∧
        fieldU K u L px' py' 1 < r := by
  subst hL hx hy hr hpx hpy
  unfold parentC
  rw [holds_both, holds_sameCellC,
    holds_readG K u px py 1 s8 _ ρ _ _ _ rfl rfl rfl hfx hfy (by decide) (by omega) hwf,
    holds_reqLt]
  have e1 : ∀ v, (E s8).eval (setSlot ρ s8 v) = v := fun v => setSlot_same ρ s8 v
  have e2 : ∀ v, (E s6).eval (setSlot ρ s8 v) = ρ s6 := fun v => setSlot_other ρ (by decide) v
  rw [e1, e2]
  exact Iff.rfl

/-- The checks of the four directions, for the direction in the slot `s7`. -/
def dirCasesC : C :=
  .both (reqLe (E s7) (k 3))
    (.both (whenEq (E s7) (k 0)
        (.both (reqLe (k 1) (E sy)) (parentC K (E sx) (.sub (E sy) (k 1)))))
      (.both (whenEq (E s7) (k 1) (parentC K (.add (E sx) (k 1)) (E sy)))
        (.both (whenEq (E s7) (k 2) (parentC K (E sx) (.add (E sy) (k 1))))
          (whenEq (E s7) (k 3)
            (.both (reqLe (k 1) (E sx)) (parentC K (.sub (E sx) (k 1)) (E sy)))))))

theorem holds_dirCasesC (u : List Bool) (ρ : Fin 16 → Nat) (L x y r d : Nat)
    (hL : ρ sL = L) (hx : ρ sx = x) (hy : ρ sy = y) (hr : ρ s6 = r) (hd : ρ s7 = d)
    (hwf : AllWF K u L) :
    Holds u (dirCasesC K) ρ ↔
      d ≤ 3 ∧
      (d = 0 → 1 ≤ y ∧ (cellBitV u L x (y - 1) = cellBitV u L x y ∧ x ≤ L ∧ y - 1 ≤ L ∧
        fieldU K u L x (y - 1) 1 < r)) ∧
      (d = 1 → (cellBitV u L (x + 1) y = cellBitV u L x y ∧ x + 1 ≤ L ∧ y ≤ L ∧
        fieldU K u L (x + 1) y 1 < r)) ∧
      (d = 2 → (cellBitV u L x (y + 1) = cellBitV u L x y ∧ x ≤ L ∧ y + 1 ≤ L ∧
        fieldU K u L x (y + 1) 1 < r)) ∧
      (d = 3 → 1 ≤ x ∧ (cellBitV u L (x - 1) y = cellBitV u L x y ∧ x - 1 ≤ L ∧ y ≤ L ∧
        fieldU K u L (x - 1) y 1 < r)) := by
  unfold dirCasesC
  simp only [holds_both, holds_reqLe, holds_whenEq]
  rw [holds_parentC K u (E sx) (.sub (E sy) (k 1)) ρ L x y r x (y - 1) hL hx hy hr hx
      (by rw [← hy]; rfl) rfl rfl hwf,
    holds_parentC K u (.add (E sx) (k 1)) (E sy) ρ L x y r (x + 1) y hL hx hy hr
      (by rw [← hx]; rfl) hy rfl rfl hwf,
    holds_parentC K u (E sx) (.add (E sy) (k 1)) ρ L x y r x (y + 1) hL hx hy hr hx
      (by rw [← hy]; rfl) rfl rfl hwf,
    holds_parentC K u (.sub (E sx) (k 1)) (E sy) ρ L x y r (x - 1) y hL hx hy hr
      (by rw [← hx]; rfl) hy rfl rfl hwf]
  subst hx hy hd
  exact Iff.rfl

/-- The local condition of a certificate at the current cell. -/
def regionCellC : C :=
  readG K (E sx) (E sy) 1 s6 (readG K (E sx) (E sy) 0 s7 (dirCasesC K))

theorem holds_regionCellC (u : List Bool) (ρ : Fin 16 → Nat) (L x y : Nat)
    (hL : ρ sL = L) (hx : ρ sx = x) (hy : ρ sy = y) (hwf : AllWF K u L) :
    Holds u (regionCellC K) ρ ↔ x ≤ L ∧ y ≤ L ∧
      ParentOK L (cellBitV u L) (fun a b => fieldU K u L a b 0)
        (fun a b => fieldU K u L a b 1) x y := by
  have key1 : ∀ r d, Holds u (dirCasesC K) (setSlot (setSlot ρ s6 r) s7 d) ↔ _ := fun r d =>
    holds_dirCasesC K u (setSlot (setSlot ρ s6 r) s7 d) L x y r d
      (by rw [← hL]; simp [setSlot, sL, s6, s7]) (by rw [← hx]; simp [setSlot, sx, s6, s7])
      (by rw [← hy]; simp [setSlot, sy, s6, s7]) (by simp [setSlot, s6, s7])
      (by simp [setSlot]) hwf
  have key2 : ∀ r, Holds u (readG K (E sx) (E sy) 0 s7 (dirCasesC K)) (setSlot ρ s6 r) ↔ _ :=
    fun r => holds_readG K u (E sx) (E sy) 0 s7 _ (setSlot ρ s6 r) L x y
      (by rw [← hL]; exact setSlot_other ρ (by decide) r)
      (by rw [← hx]; exact setSlot_other ρ (by decide) r)
      (by rw [← hy]; exact setSlot_other ρ (by decide) r) rfl rfl (by decide) (by omega) hwf
  unfold regionCellC
  rw [holds_readG K u (E sx) (E sy) 1 s6 _ ρ L x y hL hx hy rfl rfl (by decide) (by omega) hwf,
    key2, key1, parentOK_iff]
  constructor
  · rintro ⟨h1, h2, _, _, h⟩; exact ⟨h1, h2, h⟩
  · rintro ⟨h1, h2, h⟩; exact ⟨h1, h2, h1, h2, h⟩

/-- The local condition at the current cell, unless it is the root or the corner. -/
def regionGuardC : C :=
  unlessBoth (E sx) (E s4) (E sy) (E s5) (unlessBoth (E sx) (k 0) (E sy) (k 0) (regionCellC K))

theorem holds_regionGuardC (u : List Bool) (ρ : Fin 16 → Nat) (L x y rx ry : Nat)
    (hL : ρ sL = L) (hx : ρ sx = x) (hy : ρ sy = y) (h4 : ρ s4 = rx) (h5 : ρ s5 = ry)
    (hwf : AllWF K u L) :
    Holds u (regionGuardC K) ρ ↔
      (¬ (x = rx ∧ y = ry) → ¬ (x = 0 ∧ y = 0) → x ≤ L ∧ y ≤ L ∧
        ParentOK L (cellBitV u L) (fun a b => fieldU K u L a b 0)
          (fun a b => fieldU K u L a b 1) x y) := by
  unfold regionGuardC
  rw [holds_unlessBoth, holds_unlessBoth, holds_regionCellC K u ρ L x y hL hx hy hwf]
  subst hx hy h4 h5
  exact Iff.rfl

/-- The root is a cell of the set, and the local condition holds at all other cells. -/
def regionBodyC : C := .both (reqCell (E s4) (E s5)) (allCells (regionGuardC K))

theorem holds_regionBodyC (u : List Bool) (ρ : Fin 16 → Nat) (L rx ry : Nat)
    (hL : ρ sL = L) (h4 : ρ s4 = rx) (h5 : ρ s5 = ry) (hwf : AllWF K u L) :
    Holds u (regionBodyC K) ρ ↔
      RegionCert L (cellBitV u L) rx ry (fun a b => fieldU K u L a b 0)
        (fun a b => fieldU K u L a b 1) := by
  have key : ∀ a b, Holds u (regionGuardC K) (setSlot (setSlot ρ sx a) sy b) ↔ _ := fun a b =>
    holds_regionGuardC K u (setSlot (setSlot ρ sx a) sy b) L a b rx ry
      (by rw [← hL]; exact cellEnv_other ρ a b sL (by decide) (by decide))
      (cellEnv_x ρ a b) (cellEnv_y ρ a b)
      (by rw [← h4]; exact cellEnv_other ρ a b s4 (by decide) (by decide))
      (by rw [← h5]; exact cellEnv_other ρ a b s5 (by decide) (by decide)) hwf
  unfold regionBodyC
  rw [holds_both, holds_reqCell' u (E s4) (E s5) ρ L rx ry hL h4 h5, holds_allCells, hL]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a b ha hb hroot h0 => ((key a b).mp (h2 a b ha hb) hroot h0).2.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a b ha hb => (key a b).mpr (fun hroot h0 => ⟨ha, hb, h2 a b ha hb hroot h0⟩)⟩

/-- **The check for regions.** -/
def regionC : C :=
  readG K (k 0) (k 0) 2 s4 (readG K (k 0) (k 0) 3 s5 (regionBodyC K))

theorem holds_regionC (u : List Bool) (ρ : Fin 16 → Nat) (L : Nat) (hL : ρ sL = L)
    (hwf : AllWF K u L) :
    Holds u (regionC K) ρ ↔
      RegionCert L (cellBitV u L) (fieldU K u L 0 0 2) (fieldU K u L 0 0 3)
        (fun a b => fieldU K u L a b 0) (fun a b => fieldU K u L a b 1) := by
  have key1 : ∀ rx ry, Holds u (regionBodyC K) (setSlot (setSlot ρ s4 rx) s5 ry) ↔ _ :=
    fun rx ry => holds_regionBodyC K u (setSlot (setSlot ρ s4 rx) s5 ry) L rx ry
      (by rw [← hL]; simp [setSlot, sL, s4, s5]) (by simp [setSlot, s4, s5])
      (by simp [setSlot]) hwf
  have key2 : ∀ rx, Holds u (readG K (k 0) (k 0) 3 s5 (regionBodyC K)) (setSlot ρ s4 rx) ↔ _ :=
    fun rx => holds_readG K u (k 0) (k 0) 3 s5 _ (setSlot ρ s4 rx) L 0 0
      (by rw [← hL]; exact setSlot_other ρ (by decide) rx) rfl rfl rfl rfl (by decide)
      (by omega) hwf
  unfold regionC
  rw [holds_readG K u (k 0) (k 0) 2 s4 _ ρ L 0 0 hL rfl rfl rfl rfl (by decide) (by omega) hwf,
    key2, key1]
  constructor
  · rintro ⟨_, _, _, _, h⟩; exact h
  · intro h; exact ⟨by omega, by omega, by omega, by omega, h⟩

end CellV

end Tiling
