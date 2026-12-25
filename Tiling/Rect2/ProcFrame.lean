module

public import Tiling.Rect2.ProcSearch
public import Tiling.Rect2.TwoRect
public import Tiling.Rect2.GenReflect
import Lean.Elab.Tactic.Omega

/-!
# Normal position by symmetries

A highest exterior edge of a set `C` is an east edge with `C` below it or above it, or a north edge
with `C` to its west or to its east. The reflection of the vertical coordinate (`rfD`, labels
`rfL β`: the generator `V` inverted) and the exchange of the coordinates together with the names of
the tiles (`trD`, labels `trL β`: the generators exchanged; the pair `(m, n, r, s)` becomes
`(s, r, n, m)` and the root of the tree of cosets changes its kind) bring it into normal position:
an east edge with the set below it (`topEdge_rf`, `topEdge_tr`, `topEdge_trf`). The heights are
preserved; for the reflected frames the heights of the exterior edges of the other orientation are
read at the other end of the edge, which has the same node when the boundary labels are consistent
(`Consistent`, which holds for the boundary values of a tiled region, `consistent_of_tileable`).

Boundary values (`BVals`) are transported (`BVals.rf`, `BVals.tr`), and so are tileability, regions,
connectedness and the contact with the outside of the removed sets (`frame_rf`, `frame_tr`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

variable {m n r s : Nat}

/-! ### The automorphisms -/

theorem FP.flipW_flipW {m s : Nat} (k : Bool) :
    ∀ {w : List (Bool × Nat)}, Red m s w → FP.flipW m s k (FP.flipW m s k w) = w
  | [], _ => rfl
  | x :: w, h => by
    rw [FP.flipW_cons, FP.flipW_cons, FP.flipW_flipW k h.2.2.2]
    congr 1
    by_cases hx : x.1 = k
    · rw [ite_eq_left hx]
      dsimp only
      rw [ite_eq_left hx]
      have := h.2.1
      ext <;> dsimp only <;> omega
    · rw [ite_eq_right hx, ite_eq_right hx]

theorem FP.flip_flip {m s : Nat} (k : Bool) (g : FP m s) : FP.flip k (FP.flip k g) = g :=
  FP.ext' (FP.flipW_flipW k g.red)

theorem FP.flip_one {m s : Nat} (k : Bool) : FP.flip k (FP.one : FP m s) = FP.one := rfl

/-- The labels after the reflection of the vertical coordinate: the point `(x, y)` gets the label
of `(x, -y)` with the vertical generator inverted. -/
def rfL {a b : Nat} (β : Cell → FP a b) : Cell → FP a b := fun p => FP.flip false (β (p.1, -p.2))

/-- The labels after the exchange of the coordinates: the point `(x, y)` gets the label of
`(y, x)` with the two generators exchanged. -/
def trL {a b : Nat} (β : Cell → FP a b) : Cell → FP b a := fun p => FP.swap (β (p.2, p.1))

/-- The reflection of a cell in the horizontal line `y = 0`. -/
def rfC (c : Cell) : Cell := (c.1, -c.2 - 1)

theorem rfC_rfC (c : Cell) : rfC (rfC c) = c := by
  unfold rfC; ext <;> dsimp only; omega

theorem rfD_rfD (D : Cell → Prop) : rfD (rfD D) = D := by
  funext c
  unfold rfD
  rw [show (-(-c.2 - 1) - 1 : Int) = c.2 by omega]

theorem trD_trD (D : Cell → Prop) : trD (trD D) = D := rfl

theorem mem_map_rfC (C : List Cell) : (· ∈ C.map rfC) = rfD (· ∈ C) := by
  funext c
  apply propext
  unfold rfD
  constructor
  · intro h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
    rw [show ((rfC d).1, -(rfC d).2 - 1) = d from rfC_rfC d]
    exact hd
  · intro h
    exact List.mem_map.mpr ⟨_, h, rfC_rfC c⟩

theorem mem_map_swapC' (C : List Cell) : (· ∈ C.map swapC) = trD (· ∈ C) := by
  funext c
  exact propext (mem_map_swapC C c)

/-! ### Boundary values -/

/-- **Boundary values under the reflection of the vertical coordinate.** -/
theorem BVals.rf {a b : Nat} {sizes : List (Nat × Nat)} {D : Cell → Prop} {o : Cell}
    {β : Cell → FP a b} (hb : BVals sizes D o β) : BVals sizes (rfD D) (o.1, -o.2) (rfL β) := by
  intro placed lam hT hl ho x y hp
  have hD : ∀ c, D c ↔ rfD D (c.1, -c.2 - 1) := fun c => by
    unfold rfD; rw [show (-(-c.2 - 1) - 1 : Int) = c.2 by omega]
  have h := hb _ _ (tiling_rf hD hT) (isLabeling_rf hD hl) (by
    show FP.flip false (lam (o.1, -o.2)) = FP.one
    rw [ho]; rfl) x (-y) ((isBoundaryPoint_rf (fun c => Iff.rfl) x y).mp hp)
  rw [show -(-y) = y by omega] at h
  show lam (x, y) = FP.flip false (β (x, -y))
  rw [← h, FP.flip_flip]

/-- **Boundary values under the exchange of the coordinates and of the tiles.** -/
theorem BVals.tr {a b : Nat} {D : Cell → Prop} {o : Cell} {β : Cell → FP a b}
    (hb : BVals (genSizes m n r s) D o β) :
    BVals (genSizes s r n m) (trD D) (o.2, o.1) (trL β) := by
  intro placed lam hT hl ho x y hp
  have hD : ∀ c, D c ↔ trD D (c.2, c.1) := fun c => Iff.rfl
  have h := hb _ _ (tiling_tr (genSizes_tr s r n m) hD hT) (isLabeling_tr hD hl) (by
    show FP.swap (lam (o.2, o.1)) = FP.one
    rw [ho]; rfl) y x ((isBoundaryPoint_tr (fun c => Iff.rfl) x y).mp hp)
  show lam (x, y) = FP.swap (β (y, x))
  rw [← h, FP.swap_swap]

/-! ### Highest edges and normal position -/

/-- All exterior edges of `D` have heights at most `h`. -/
structure MaxExt {m s : Nat} (ρ : Bool) (D : Cell → Prop) (β : Cell → FP m s) (h : Nat) :
    Prop where
  /-- The horizontal exterior edges. -/
  maxE : ∀ x y, ExtE D x y → htE ρ β x y ≤ h
  /-- The vertical exterior edges. -/
  maxN : ∀ x y, ExtN D x y → htN ρ β x y ≤ h

/-- The two ends of every exterior edge have the same node. -/
structure Consistent {m s : Nat} (D : Cell → Prop) (β : Cell → FP m s) : Prop where
  /-- Along the horizontal exterior edges. -/
  ext : ∀ x y, ExtE D x y → nodeOf true (β (x + 1, y)) = nodeOf true (β (x, y))
  /-- Along the vertical exterior edges. -/
  ext' : ∀ x y, ExtN D x y → nodeOf false (β (x, y + 1)) = nodeOf false (β (x, y))

theorem isBoundaryPoint_of_extE' {D : Cell → Prop} {x y : Int} (h : ExtE D x y) :
    IsBoundaryPoint D (x + 1) y := by
  unfold IsBoundaryPoint IsPoint IsInner
  rw [show x + 1 - 1 = x by omega]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Or.inr (Or.inl h1), fun h => h2 h.2.2.1⟩
  · exact ⟨Or.inr (Or.inr (Or.inl h2)), fun h => h1 h.2.1⟩

theorem isBoundaryPoint_of_extN' {D : Cell → Prop} {x y : Int} (h : ExtN D x y) :
    IsBoundaryPoint D x (y + 1) := by
  unfold IsBoundaryPoint IsPoint IsInner
  rw [show y + 1 - 1 = y by omega]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Or.inr (Or.inr (Or.inr h1)), fun h => h2 h.2.2.1⟩
  · exact ⟨Or.inr (Or.inr (Or.inl h2)), fun h => h1 h.2.2.2⟩

/-- **The boundary values of a tiled region are consistent.** -/
theorem consistent_of_tileable {D : Cell → Prop} (hD : IsRegion D)
    (htile : Tileable (genSizes m n r s) D) {o : Cell} {β : Cell → FP m s}
    (hb : BVals (genSizes m n r s) D o β) : Consistent D β := by
  obtain ⟨placed, hT⟩ := htile
  obtain ⟨lam, hl, ho⟩ := exists_labeling hD hT (genSizes_div₁ m n r s) o FP.one
  have e := hb placed lam hT hl ho
  refine ⟨fun x y h => ?_, fun x y h => ?_⟩
  · rw [← e _ _ (isBoundaryPoint_of_extE' h), ← e _ _ (isBoundaryPoint_of_extE h),
      hl.east x y (tEdgeE_of_ext hT h)]
    exact nodeOf_hz _ 1
  · rw [← e _ _ (isBoundaryPoint_of_extN' h), ← e _ _ (isBoundaryPoint_of_extN h),
      hl.north x y (tEdgeN_of_ext hT h)]
    exact nodeOf_vz _ 1

theorem nodeOf_swap_congr {k : Bool} {g g' : FP m s} (h : nodeOf k g = nodeOf k g') :
    nodeOf (!k) (FP.swap g) = nodeOf (!k) (FP.swap g') := by
  obtain ⟨a, rfl⟩ := nodeOf_eq_iff.mp h
  rw [FP.swap_act, nodeOf_act]

theorem topEdge_id {ρ : Bool} {D : Cell → Prop} {β : Cell → FP m s} {x y : Int}
    (h1 : D (x, y - 1)) (h2 : ¬ D (x, y)) (hM : MaxExt ρ D β (htE ρ β x y)) :
    TopEdge ρ D β x y :=
  ⟨h1, h2, hM.maxE, hM.maxN⟩

/-- **Normal position by the reflection** of an east edge with the set above it. -/
theorem topEdge_rf {ρ : Bool} {D : Cell → Prop} {β : Cell → FP m s} {x y : Int}
    (h1 : D (x, y)) (h2 : ¬ D (x, y - 1)) (hM : MaxExt ρ D β (htE ρ β x y))
    (hc : Consistent D β) : TopEdge ρ (rfD D) (rfL β) x (-y) := by
  have hD : ∀ c, rfD D c ↔ D (c.1, -c.2 - 1) := fun c => Iff.rfl
  have ht : htE ρ (rfL β) x (-y) = htE ρ β x y := by
    unfold rfL; rw [htE_rf, show -(-y) = y by omega]
  refine ⟨?_, ?_, fun x' y' he => ?_, fun x' y' he => ?_⟩
  · show D (x, -(-y - 1) - 1); rw [show -(-y - 1) - 1 = y by omega]; exact h1
  · show ¬ D (x, -(-y) - 1); rw [show -(-y) - 1 = y - 1 by omega]; exact h2
  · rw [ht]; unfold rfL; rw [htE_rf]; exact hM.maxE x' (-y') ((extE_rf hD x' y').mp he)
  · rw [ht]; unfold rfL; rw [htN_rf]
    have he' := (extN_rf hD x' y').mp he
    have := hM.maxN x' (-y' - 1) he'
    have e := hc.ext' x' (-y' - 1) he'
    rw [show -y' - 1 + 1 = -y' by omega] at e
    unfold htN at this ⊢
    rw [e]; exact this

/-- **Normal position by the exchange of the coordinates** for a north edge with the set to its
west. -/
theorem topEdge_tr {D : Cell → Prop} {β : Cell → FP m s} {x y : Int}
    (h1 : D (x - 1, y)) (h2 : ¬ D (x, y)) (hM : MaxExt true D β (htN true β x y)) :
    TopEdge false (trD D) (trL β) y x := by
  have hD : ∀ c, trD D c ↔ D (c.2, c.1) := fun c => Iff.rfl
  have ht : htE false (trL β) y x = htN true β x y := htE_tr true β y x
  refine ⟨h1, h2, fun x' y' he => ?_, fun x' y' he => ?_⟩
  · rw [ht]; unfold trL; rw [show false = !true from rfl, htE_tr]
    exact hM.maxN y' x' ((extE_tr hD x' y').mp he)
  · rw [ht]; unfold trL; rw [show false = !true from rfl, htN_tr]
    exact hM.maxE y' x' ((extN_tr hD x' y').mp he)

/-- **Normal position by the exchange of the coordinates and the reflection** for a north edge
with the set to its east. -/
theorem topEdge_trf {D : Cell → Prop} {β : Cell → FP m s} {x y : Int}
    (h1 : D (x, y)) (h2 : ¬ D (x - 1, y)) (hM : MaxExt true D β (htN true β x y))
    (hc : Consistent D β) : TopEdge false (rfD (trD D)) (rfL (trL β)) y (-x) := by
  have hD : ∀ c, trD D c ↔ D (c.2, c.1) := fun c => Iff.rfl
  have hM' : MaxExt false (trD D) (trL β) (htE false (trL β) y x) := by
    refine ⟨fun x' y' he => ?_, fun x' y' he => ?_⟩
    · rw [show htE false (trL β) y x = htN true β x y from htE_tr true β y x]
      unfold trL; rw [show false = !true from rfl, htE_tr]
      exact hM.maxN y' x' ((extE_tr hD x' y').mp he)
    · rw [show htE false (trL β) y x = htN true β x y from htE_tr true β y x]
      unfold trL; rw [show false = !true from rfl, htN_tr]
      exact hM.maxE y' x' ((extN_tr hD x' y').mp he)
  have hc' : Consistent (trD D) (trL β) := by
    refine ⟨fun x' y' he => ?_, fun x' y' he => ?_⟩
    · exact nodeOf_swap_congr (k := false) (hc.ext' y' x' ((extE_tr hD x' y').mp he))
    · exact nodeOf_swap_congr (k := true) (hc.ext y' x' ((extN_tr hD x' y').mp he))
  exact topEdge_rf (D := trD D) (β := trL β) h1 h2 hM' hc'

end Tiling.Rect2
