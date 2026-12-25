module

public import Tiling.Machines.RegionCheck
import Lean.Elab.Tactic.Omega

/-!
# Certificates of regions as words

A word describes a region if and only if it has a certificate on which the check for regions
holds. The fields `4` to `6` of the cells are free; the verifiers for tilings use them.
-/

@[expose] public section

namespace Tiling

open Complexity Complexity.Planar Complexity.Planar.Chk

namespace CellV

/-- The values of a certificate: the fields `0` to `3` hold a certificate of a region, and
`til` gives the other fields. -/
def regionVal (rx ry : Nat) (dir rank : Nat → Nat → Nat) (til : Nat → Nat → Nat → Nat)
    (a b f : Nat) : Nat :=
  if f = 0 then dir a b else if f = 1 then rank a b else if f = 2 then rx
  else if f = 3 then ry else til a b f

theorem cellBitV_eq (x w : List Bool) : cellBitV (pairWords x w) x.length = cellBit x := by
  funext a b; exact cellBitV_pair x w a b

theorem wordCells_iff_cellBitV (x w : List Bool) (a b : Nat) :
    wordCells x ((a : Int), (b : Int)) ↔ cellBitV (pairWords x w) x.length a b = true := by
  rw [cellBitV_pair]; exact wordCells_natCast x a b

/-- A word on which the check for regions holds describes a region. -/
theorem isRegion_of_holds (K : Nat) (x w : List Bool) (ρ : Fin 16 → Nat)
    (hL : ρ sL = x.length) (hwf : AllWF K (pairWords x w) x.length)
    (h : Holds (pairWords x w) (regionC K) ρ) : IsRegion (wordCells x) :=
  isRegion_of_regionCert (wordCells x) x.length (cellBitV (pairWords x w) x.length)
    (wordCells_iff_cellBitV x w) (wordCells_bound x)
    ((holds_regionC K (pairWords x w) ρ x.length hL hwf).mp h)

/-- A word that describes a region has a certificate on which the check for regions holds,
whatever the fields `4` to `6` are. -/
theorem holds_of_isRegion (K : Nat) (x : List Bool) (til : Nat → Nat → Nat → Nat)
    (htil : ∀ a b f, til a b f < width K x.length) (h : IsRegion (wordCells x)) :
    ∃ val : Nat → Nat → Nat → Nat,
      (∀ a b f, 4 ≤ f → val a b f = til a b f) ∧
      (∀ a b f, a ≤ x.length → b ≤ x.length → f < 7 →
        fieldU K (pairWords x (certOf K x.length val)) x.length a b f = val a b f) ∧
      AllWF K (pairWords x (certOf K x.length val)) x.length ∧
      ∀ ρ : Fin 16 → Nat, ρ sL = x.length →
        Holds (pairWords x (certOf K x.length val)) (regionC K) ρ := by
  obtain ⟨rx, ry, dir, rank, hcert, hdir, hrank⟩ :=
    exists_regionCert (wordCells x) x.length (cellBit x) (wordCells_natCast x)
      (wordCells_bound x) h
  have hroot : rx < x.length ∧ ry < x.length := by
    have := wordCells_bound x _ ((wordCells_natCast x rx ry).mpr hcert.root)
    dsimp only at this
    omega
  have hsq : x.length + 1 ≤ (x.length + 1) * (x.length + 1) := Nat.le_mul_self _
  have hval : ∀ a b f, regionVal rx ry dir rank til a b f < width K x.length := by
    intro a b f
    unfold regionVal
    split
    · have := hdir a b; unfold width; omega
    · split
      · have := hrank a b; unfold width; omega
      · split
        · unfold width; omega
        · split
          · unfold width; omega
          · exact htil a b f
  have hfield := fun a b f (ha : a ≤ x.length) (hb : b ≤ x.length) (hf : f < 7) =>
    certOf_field K x (regionVal rx ry dir rank til) ha hb hf (hval a b f)
  have hwf : AllWF K (pairWords x (certOf K x.length (regionVal rx ry dir rank til)))
      x.length := fun a b f ha hb hf => (hfield a b f ha hb hf).2
  refine ⟨regionVal rx ry dir rank til, ?_, fun a b f ha hb hf => (hfield a b f ha hb hf).1,
    hwf, fun ρ hL => ?_⟩
  · intro a b f hf
    unfold regionVal
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  · rw [holds_regionC K _ ρ x.length hL hwf, cellBitV_eq,
      (hfield 0 0 2 (by omega) (by omega) (by omega)).1,
      (hfield 0 0 3 (by omega) (by omega) (by omega)).1]
    have e2 : regionVal rx ry dir rank til 0 0 2 = rx := rfl
    have e3 : regionVal rx ry dir rank til 0 0 3 = ry := rfl
    rw [e2, e3]
    exact hcert.congr (fun a b ha hb => (hfield a b 0 ha hb (by omega)).1.trans rfl)
      (fun a b ha hb => (hfield a b 1 ha hb (by omega)).1.trans rfl)

end CellV

end Tiling
