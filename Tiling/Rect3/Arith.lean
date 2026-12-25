module

public import Tiling.Rect.Defs
import Lean.Elab.Tactic.Omega

/-!
# Arithmetic of the three rectangles

The rectangles `97 × 3`, `98 × 2938` and `122 × 148` (width × height) are called `A`, `B` and
`C`. This file collects the arithmetic facts about their widths and heights on which the
reduction from rewriting programs rests.

* Short sums of the widths `97`, `98`, `122` can be read in only one way (`widths_bc`,
  `widths_one`).
* A stored bit consists of six stacks of `B`'s, its markers, and one stack of `C`'s, its
  storage stack. On the level `u` of a stored bit with origin `X`, the marker `q` ends on the
  line `u * 2938 + X + dq q`. The storage stack of class `κ` ends on the lines congruent to
  `X + 447 + 74 * κ` modulo `148`. The lemma `storage_marker` says on which levels the storage
  stack and a marker end on a common line.
* A signal is a stack of `A`'s; a signal of level `m` ends on the lines congruent to `m`
  modulo `3`. The lemma `signal_storage` describes the common lines of a signal and a storage
  stack, and `gap_L`, `gap_F`, `gap_R` say in which gap between two markers such a line lies.
-/

@[expose] public section

namespace Tiling.Rect3

/-! ## Widths -/

/-- **The lemma on widths, for stacks of `B`'s and `C`'s.** A sum of at most `24` widths `98`
and `122`, with at most three widths `122`, is a sum of widths `97`, `98` and `122` in only one
way. -/
theorem widths_bc (y z u v w : Nat) (h : 98 * y + 122 * z = 97 * u + 98 * v + 122 * w)
    (h1 : y + z ≤ 24) (h2 : z ≤ 3) : u = 0 ∧ v = y ∧ w = z := by
  have hle : u + v + w ≤ y + z := by omega
  have heq : u + v + w = y + z := by
    apply Nat.le_antisymm hle
    apply Nat.le_of_not_lt
    intro hlt
    have hw : 4 * (y + z - (u + v + w)) + z + 1 ≤ w := by omega
    omega
  have hu : u + 24 * z = 24 * w := by omega
  omega

/-- **The lemma on widths, for at most one rectangle of each kind.** A sum of the widths
`97`, `98` and `122` in which every width occurs at most once is a sum of such widths in only
one way. -/
theorem widths_one (x y z u v w : Nat)
    (h : 97 * x + 98 * y + 122 * z = 97 * u + 98 * v + 122 * w)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) : u = x ∧ v = y ∧ w = z := by
  have hle : u + v + w ≤ x + y + z := by omega
  have heq : u + v + w = x + y + z := by
    apply Nat.le_antisymm hle
    apply Nat.le_of_not_lt
    intro hlt
    omega
  omega

/-! ## Heights -/

/-- The congruences between the heights `3`, `2938` and `148`. -/
theorem heights : 2938 % 3 = 1 ∧ 37 * 2938 % 148 = 74 ∧ 3 * 148 = 444 ∧
    1356 % 3 = 0 ∧ 1356 % 148 = 24 := by decide

/-- The offsets of the lines of the six markers of a stored bit on a level. The value at `6`
is the offset of the bridge to the next stored bit. -/
def dq : Nat → Int
  | 0 => 0
  | 1 => 447
  | 2 => 669
  | 3 => 675
  | 4 => 897
  | 5 => 1344
  | _ => 1350

theorem dq_mod_three (q : Nat) : dq q % 3 = 0 := by
  unfold dq; split <;> rfl

theorem dq_bounds (q : Nat) : 0 ≤ dq q ∧ dq q ≤ 1350 := by
  unfold dq; split <;> decide

/-- **Storage stack and markers.** On the level `u`, the storage stack of class `κ` and the
marker `q` of the same stored bit end on a common line exactly if `(q, u - 37 κ mod 74)` is
one of `(1, 0)`, `(2, 37)`, `(3, 44)`, `(4, 7)`. In particular this never happens for the
outer markers `0` and `5` and for the bridge to the next stored bit. -/
theorem storage_marker (u κ : Int) (q : Nat) (hq : q ≤ 6) :
    (u * 2938 + dq q - 447 - 74 * κ) % 148 = 0 ↔
      (q = 1 ∧ (u - 37 * κ) % 74 = 0) ∨ (q = 2 ∧ (u - 37 * κ) % 74 = 37) ∨
      (q = 3 ∧ (u - 37 * κ) % 74 = 44) ∨ (q = 4 ∧ (u - 37 * κ) % 74 = 7) := by
  have hq' : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
  rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [dq, Nat.reduceEqDiff, true_and, false_and, or_false, false_or, iff_false] <;>
    omega

/-- The storage stack never ends on a line on which the bridge before its stored bit ends. -/
theorem storage_bridge (u κ : Int) :
    (u * 2938 - 6 - 447 - 74 * κ) % 148 ≠ 0 := by
  omega

/-! ## Signals and storage stacks -/

/-- **Signal and storage stack.** Let the line `u * 2938 + X + 447 + y` lie `y` rows below the
line of the marker `1` on the level `u` of a stored bit with origin `X` and class `κ`. It is a
line of the signals whose level is congruent to `u` modulo `3` and a line of the storage
stack exactly if `y = 6 z` for an integer `z` that is congruent to `53 (u - 37 κ)` modulo
`74`. -/
theorem signal_storage (u κ y : Int) :
    (y % 3 = 0 ∧ (u * 2938 + y - 74 * κ) % 148 = 0) ↔
      ∃ z, y = 6 * z ∧ (z - 53 * (u - 37 * κ)) % 74 = 0 := by
  constructor
  · rintro ⟨h3, h148⟩
    refine ⟨y / 6, by omega, by omega⟩
  · rintro ⟨z, rfl, hz⟩
    constructor <;> omega

/-- The residue `53 q mod 74` of a local level `q`: a signal passes the storage stack of a
stored bit on the local level `q` on a line that lies `6 z` rows below the line of the marker
`1`, where `z` is congruent to `rho q` modulo `74`. -/
def rho (q : Nat) : Nat := 53 * q % 74

/-- If the common line of a signal and the storage stack lies in the inner gap on the left,
between the lines of the markers `1` and `2`, then the residue is at most `37`. -/
theorem gap_L (z r : Int) (hr : 0 ≤ r ∧ r < 74) (hz : (z - r) % 74 = 0)
    (h : 0 ≤ 6 * z ∧ 6 * z ≤ 222) : r ≤ 37 := by
  omega

/-- If the common line of a signal and the storage stack lies in the middle gap, between the
lines of the markers `2` and `3`, then the residue is `37` or `38`. -/
theorem gap_F (z r : Int) (hr : 0 ≤ r ∧ r < 74) (hz : (z - r) % 74 = 0)
    (h : 222 ≤ 6 * z ∧ 6 * z ≤ 228) : r = 37 ∨ r = 38 := by
  omega

/-- If the common line of a signal and the storage stack lies in the inner gap on the right,
between the lines of the markers `3` and `4`, then the residue is at least `38` or at most
`1`. -/
theorem gap_R (z r : Int) (hr : 0 ≤ r ∧ r < 74) (hz : (z - r) % 74 = 0)
    (h : 228 ≤ 6 * z ∧ 6 * z ≤ 450) : 38 ≤ r ∨ r ≤ 1 := by
  omega

/-- **The table of local levels.** The residues of the local levels on which the signals of
the construction pass a stored bit: guards (`39`, `42`, `2`, `5`), the two signals of a
rotation or duplication at the removed stored bit (`18`, `21` and `23`, `26`) and at a new
stored bit (`55`, `58` and `60`, `63`), and the signal of a match step (`19`, `22`, `25` if
the wanted side is the right, `28`, `31`, `34` if it is the left). No residue is `37` or `38`,
so no such level admits the middle gap; a residue between `2` and `36` admits only the inner
gap on the left and a residue of at least `39` only the inner gap on the right. -/
theorem rho_table :
    rho 39 = 69 ∧ rho 42 = 6 ∧ rho 2 = 32 ∧ rho 5 = 43 ∧
    rho 18 = 66 ∧ rho 21 = 3 ∧ rho 23 = 35 ∧ rho 26 = 46 ∧
    rho 55 = 29 ∧ rho 58 = 40 ∧ rho 60 = 72 ∧ rho 63 = 9 ∧
    rho 19 = 45 ∧ rho 22 = 56 ∧ rho 25 = 67 ∧ rho 28 = 4 ∧ rho 31 = 15 ∧ rho 34 = 26 := by
  decide

end Tiling.Rect3
