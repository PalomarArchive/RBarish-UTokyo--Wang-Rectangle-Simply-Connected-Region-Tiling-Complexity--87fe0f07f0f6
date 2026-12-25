module

public import Tiling.Rect2.MachGSemF

/-!
# The completeness of the search of a copy: the statement

A copy of the search runs in the frame of a round, with the virtual tiles `mm × nn` and
`rr × ss`. Its analysis on sets uses the hypotheses `CopyH` on the relations of the first ten
windows. For the completeness of the search, the windows of the labels need a meaning in terms
of labels as group elements (`FoundH`):

* `lab₁ t` and `lab₂ t` are the virtual labels of the first and the second walk at the time `t`
  (the second walk starts at the point `(X, yt)` of the chosen edge with the label `1`); the
  window of the frame holds their codes, the windows `2` and `5` their lengths, the windows `8`
  and `7` the comparisons of prefixes of their codes;
* `β₁` and `β₂` are labels of the virtual points: every visit of a walk at a virtual point
  carries the label of the point;
* `tE` is the time of the first walk at the left end `(xt, yt)` of the chosen edge, which has a
  virtual cell below it and none above it, and `β₂ (xt, yt) = h^(xt - X)`;
* every lower exterior edge of the virtual cells is visited by the second walk.

`FoundOK mm nn rr ss` states that under these hypotheses every proposal that passes the tests in
the frame (with the virtual cells `VCset F` and the labels `β₁`, `β₂`) makes the search find a
lower edge: some time `t₀ ≤ L` of the second walk is a found lower edge (`FoundT`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-- **The meaning of the windows of the labels** for the completeness of a copy of the search
with the virtual tiles `mm × nn` and `rr × ss`: the virtual labels `lab₁ t`, `lab₂ t` of the two
walks at the time `t`, the labels `β₁`, `β₂` of the virtual points, and the time `tE` of the
first walk at the left end `(xt, yt)` of the chosen edge. -/
structure FoundH (mm nn rr ss : Nat) (F : FR) (vk : Nat → Nat → Option Nat)
    (yt L xt X tE : Nat) (lab₁ : Nat → FP mm ss) (lab₂ : Nat → FP rr nn)
    (β₁ : Cell → FP mm ss) (β₂ : Cell → FP rr nn) : Prop where
  /-- The codes of the first labels in the window of the frame (tag `3`). -/
  c3 : ∀ t j c, F.r6 3 t j c ↔ (t ≤ L ∧ j ≤ L ∧ c ≤ L ∧ codeAt (lab₁ t) j = some c)
  /-- The codes of the second labels. -/
  vk_eq : ∀ t j, vk t j = codeAt (lab₂ t) j
  /-- The lengths of the first labels (window `2`, tag `1`). -/
  len₁ : ∀ t ℓ, F.r2 1 t ℓ 0 ↔ (t ≤ L ∧ ℓ ≤ L ∧ (lab₁ t).len = ℓ)
  /-- The lengths of the second labels (window `5`, tag `1`). -/
  len₂ : ∀ t ℓ, F.r5 1 t ℓ 0 ↔ (t ≤ L ∧ ℓ ≤ L ∧ (lab₂ t).len = ℓ)
  /-- The lengths of the first labels are bounded. -/
  len₁_le : ∀ t, t ≤ L → (lab₁ t).len ≤ L
  /-- The lengths of the second labels are bounded. -/
  len₂_le : ∀ t, t ≤ L → (lab₂ t).len ≤ L
  /-- The codes of the first labels are bounded. -/
  code₁_le : ∀ t j c, codeAt (lab₁ t) j = some c → c ≤ L
  /-- The comparisons of prefixes of the codes of the second walk (window `7`). -/
  mis₂ : ∀ t t' j, F.r7 0 t t' j ↔ (t ≤ L ∧ t' ≤ L ∧ j ≤ L ∧ MisC (vk t) (vk t') j)
  /-- The comparisons of prefixes of the codes of the first walk (window `8`). -/
  mis₁ : ∀ t t' j, F.r8 0 t t' j ↔
    (t ≤ L ∧ t' ≤ L ∧ j ≤ L ∧ MisC (codeAt (lab₁ t)) (codeAt (lab₁ t')) j)
  /-- A visit of the first walk at a virtual point carries the label of the point. -/
  vis₁ : ∀ t x y, F.r6 1 t x y → t ≤ L ∧ x ≤ L ∧ y ≤ L ∧ lab₁ t = β₁ ((x : Int), (y : Int))
  /-- A visit of the second walk at a virtual point carries the label of the point. -/
  vis₂ : ∀ t x y, F.r6 2 t x y → t ≤ L ∧ x ≤ L ∧ y ≤ L ∧ lab₂ t = β₂ ((x : Int), (y : Int))
  /-- The constant `tE` (window `9`, tag `0`). -/
  tE_iff : ∀ a, F.r9 0 a 0 0 ↔ a = tE
  /-- The time `tE` is at most `L`. -/
  tE_le : tE ≤ L
  /-- The first walk is at the left end of the chosen edge at the time `tE`. -/
  tE_pt : F.r6 1 tE xt yt
  /-- Every lower exterior edge of the virtual cells is visited by the second walk. -/
  low_vis : ∀ x y, F.r6 0 x y 0 → 1 ≤ y → ¬ F.r6 0 x (y - 1) 0 → ∃ t, t ≤ L ∧ F.r6 2 t x y
  /-- The cell below the chosen edge is a virtual cell. -/
  edge_in : F.r6 0 xt (yt - 1) 0
  /-- The cell above the chosen edge is not a virtual cell. -/
  edge_out : ¬ F.r6 0 xt yt 0
  /-- The chosen edge lies above the ordinate `0`. -/
  yt_pos : 1 ≤ yt
  /-- The second labels have the value `1` at the start point `(X, yt)` of the second walk, an
  end of the chosen edge: their value at the left end is `h^(xt - X)`. -/
  norm : β₂ ((xt : Int), (yt : Int)) = FP.one.hz ((xt : Int) - X)

/-- **The completeness of the search of a copy** with the virtual tiles `mm × nn` and `rr × ss`:
under the hypotheses `CopyH` and `FoundH`, if some proposal passes the tests in the frame (with
the virtual cells and the labels `β₁`, `β₂` of the virtual points), then some time `t₀ ≤ L` of the
second walk is a found lower edge. -/
def FoundOK (mm nn rr ss : Nat) : Prop :=
  ∀ (F : FR) (vk : Nat → Nat → Option Nat) (yt L xt X e₀ tE : Nat) (lab₁ : Nat → FP mm ss)
    (lab₂ : Nat → FP rr nn) (β₁ : Cell → FP mm ss) (β₂ : Cell → FP rr nn),
    CopyH mm nn rr ss F vk yt L xt X e₀ →
    FoundH mm nn rr ss F vk yt L xt X tE lab₁ lab₂ β₁ β₂ →
    ∀ (xl : Int) (k : Nat) (A : Nat → Int) (Ls : Nat → Nat) (y₀ : Int),
      PropOK mm nn rr ss (VCset F) β₁ β₂ (xt : Int) (yt : Int) xl k A Ls y₀ →
      ∃ t₀, t₀ ≤ L ∧ FoundT mm nn rr ss F vk yt L t₀

end Tiling.Rect2
