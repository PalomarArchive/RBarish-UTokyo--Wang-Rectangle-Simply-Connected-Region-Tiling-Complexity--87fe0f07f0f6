module

public import Tiling.Rect2.ProcFrame
import Lean.Elab.Tactic.Omega

/-!
# One round of the procedure, as a relation

`GenStep m n r s C X`: one round on the set `C` chooses the set `X` to remove. The round computes
the labels of the boundary points in both groups by walking along the boundary from a boundary
point `o` (`BLabels`), chooses an exterior edge of maximal height for the root `⟨H⟩` (`MaxExt`), and
brings it into normal position: an east edge with `C` below it stays; an east edge with `C` above it
is reflected (`rfD`, `rfL`); a north edge is transposed with the names of the tiles exchanged
(`trD`, `trL`, the pair becomes `(s, r, n, m)`), and then reflected if `C` lies to its east. In
normal position it performs `NStep` on the transformed set and labels; `X` is the set that
corresponds to the removed set. `GenReject m n r s C`: the round rejects (`NReject` in normal
position).

* `GenStep.sound`: `X` lies in `C`, has a tiling by the two tiles, is nonempty and connected, and
  has a cell next to a cell outside `C` (`RemOK`); so the components of `C` without `X` are regions
  when `C` is a region.
* `GenStep.complete`: if `C` is a region with a tiling, then `C` without `X` has a tiling.
* `GenReject.not_tileable`: if `C` is a region and the round rejects, `C` has no tiling.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

variable {m n r s : Nat}

/-! ### Removed sets and the symmetries -/

/-- The properties of a removed set `X` of `C`: it lies in `C`, has a tiling by `sizes`, is
nonempty and connected, and has a cell next to a cell outside `C`. -/
def RemOK (sizes : List (Nat × Nat)) (C X : Cell → Prop) : Prop :=
  (∀ c, X c → C c) ∧ Tileable sizes X ∧ (∃ c, X c) ∧ Connected X ∧
    ∃ c c', X c ∧ ¬ C c' ∧ Adjacent c c'

theorem rfD_iff (D : Cell → Prop) (c : Cell) : D c ↔ rfD D (c.1, -c.2 - 1) := by
  unfold rfD; rw [show (-(-c.2 - 1) - 1 : Int) = c.2 by omega]

theorem tileable_rfD_iff {sizes : List (Nat × Nat)} {D : Cell → Prop} :
    Tileable sizes (rfD D) ↔ Tileable sizes D :=
  ⟨fun ⟨_, h⟩ => ⟨_, tiling_rf (rfD_iff D) h⟩, fun ⟨_, h⟩ => ⟨_, tiling_rf (fun _ => Iff.rfl) h⟩⟩

theorem tileable_trD_iff {D : Cell → Prop} :
    Tileable (genSizes s r n m) (trD D) ↔ Tileable (genSizes m n r s) D :=
  ⟨fun ⟨_, h⟩ => ⟨_, tiling_tr (genSizes_tr s r n m) (fun _ => Iff.rfl) h⟩,
    fun ⟨_, h⟩ => ⟨_, tiling_tr (genSizes_tr m n r s) (fun _ => Iff.rfl) h⟩⟩

theorem remOK_rf {sizes : List (Nat × Nat)} {C X : Cell → Prop}
    (h : RemOK sizes (rfD C) (rfD X)) : RemOK sizes C X := by
  obtain ⟨h1, h2, ⟨c, hc⟩, h4, c₁, c₂, h5, h6, h7⟩ := h
  refine ⟨fun d hd => (rfD_iff C d).mpr (h1 _ ((rfD_iff X d).mp hd)), tileable_rfD_iff.mp h2,
    ⟨_, hc⟩, fun a b ha hb => ?_, ⟨rfC c₁, rfC c₂, h5, h6, ?_⟩⟩
  · have := joined_rf (h4 _ _ ((rfD_iff X a).mp ha) ((rfD_iff X b).mp hb))
    have e : (fun e : Cell => rfD X (e.1, -e.2 - 1)) = X := rfD_rfD X
    rw [e] at this
    rwa [show ((a.1, -a.2 - 1).1, -(a.1, -a.2 - 1).2 - 1) = a from rfC_rfC a,
      show ((b.1, -b.2 - 1).1, -(b.1, -b.2 - 1).2 - 1) = b from rfC_rfC b] at this
  · unfold Adjacent at h7 ⊢; unfold rfC; dsimp only; omega

theorem remOK_tr {C X : Cell → Prop} (h : RemOK (genSizes s r n m) (trD C) (trD X)) :
    RemOK (genSizes m n r s) C X := by
  obtain ⟨h1, h2, ⟨c, hc⟩, h4, c₁, c₂, h5, h6, h7⟩ := h
  refine ⟨fun d hd => h1 (d.2, d.1) hd, tileable_trD_iff.mp h2, ⟨_, hc⟩,
    fun a b ha hb => joined_transpose (h4 (a.2, a.1) (b.2, b.1) ha hb),
    ⟨(c₁.2, c₁.1), (c₂.2, c₂.1), h5, h6, ?_⟩⟩
  unfold Adjacent at h7 ⊢; dsimp only; omega

/-! ### The relation -/

/-- **One round on `C` chooses the set `X` to remove.** -/
def GenStep (m n r s : Nat) (C X : Cell → Prop) : Prop :=
  ∃ (o : Cell) (β₁ : Cell → FP m s) (β₂ : Cell → FP r n) (x y : Int),
    IsBoundaryPoint C o.1 o.2 ∧ BLabels C o β₁ ∧ BLabels C o β₂ ∧
    ((C (x, y - 1) ∧ ¬ C (x, y) ∧ MaxExt true C β₁ (htE true β₁ x y) ∧
        NStep m n r s C β₁ β₂ x y X) ∨
      (C (x, y) ∧ ¬ C (x, y - 1) ∧ MaxExt true C β₁ (htE true β₁ x y) ∧
        NStep m n r s (rfD C) (rfL β₁) (rfL β₂) x (-y) (rfD X)) ∨
      (C (x - 1, y) ∧ ¬ C (x, y) ∧ MaxExt true C β₁ (htN true β₁ x y) ∧
        NStep s r n m (trD C) (trL β₁) (trL β₂) y x (trD X)) ∨
      (C (x, y) ∧ ¬ C (x - 1, y) ∧ MaxExt true C β₁ (htN true β₁ x y) ∧
        NStep s r n m (rfD (trD C)) (rfL (trL β₁)) (rfL (trL β₂)) y (-x) (rfD (trD X))))

/-- **One round on `C` rejects.** -/
def GenReject (m n r s : Nat) (C : Cell → Prop) : Prop :=
  ∃ (o : Cell) (β₁ : Cell → FP m s) (β₂ : Cell → FP r n) (x y : Int),
    IsBoundaryPoint C o.1 o.2 ∧ BLabels C o β₁ ∧ BLabels C o β₂ ∧
    ((C (x, y - 1) ∧ ¬ C (x, y) ∧ MaxExt true C β₁ (htE true β₁ x y) ∧
        NReject m n r s C β₁ β₂ x y) ∨
      (C (x, y) ∧ ¬ C (x, y - 1) ∧ MaxExt true C β₁ (htE true β₁ x y) ∧
        NReject m n r s (rfD C) (rfL β₁) (rfL β₂) x (-y)) ∨
      (C (x - 1, y) ∧ ¬ C (x, y) ∧ MaxExt true C β₁ (htN true β₁ x y) ∧
        NReject s r n m (trD C) (trL β₁) (trL β₂) y x) ∨
      (C (x, y) ∧ ¬ C (x - 1, y) ∧ MaxExt true C β₁ (htN true β₁ x y) ∧
        NReject s r n m (rfD (trD C)) (rfL (trL β₁)) (rfL (trL β₂)) y (-x)))

variable {C X : Cell → Prop}

/-- **Soundness of a round.** The removed set lies in `C`, has a tiling, is nonempty and connected,
and has a cell next to a cell outside `C`. -/
theorem GenStep.sound (hg : IsGenPair m n r s) (h : GenStep m n r s C X) :
    RemOK (genSizes m n r s) C X := by
  obtain ⟨o, β₁, β₂, x, y, _, _, _, h⟩ := h
  rcases h with ⟨_, h2, _, hN⟩ | ⟨_, h2, _, hN⟩ | ⟨_, h2, _, hN⟩ | ⟨_, h2, _, hN⟩
  · exact NStep.sound hg h2 hN
  · exact remOK_rf (NStep.sound hg (by
      show ¬ C (x, -(-y) - 1); rw [show -(-y) - 1 = y - 1 by omega]; exact h2) hN)
  · exact remOK_tr (NStep.sound hg.trans h2 hN)
  · exact remOK_tr (remOK_rf (NStep.sound hg.trans (by
      show ¬ C (-(-x) - 1, y); rw [show -(-x) - 1 = x - 1 by omega]; exact h2) hN))

/-- **Completeness of a round.** If `C` is a region with a tiling, the cells of `C` outside the
removed set have a tiling. -/
theorem GenStep.complete (hg : IsGenPair m n r s) (hC : IsRegion C)
    (htile : Tileable (genSizes m n r s) C) (h : GenStep m n r s C X) :
    Tileable (genSizes m n r s) (fun c => C c ∧ ¬ X c) := by
  obtain ⟨o, β₁, β₂, x, y, ho, hβ₁, hβ₂, h⟩ := h
  have hb₁ : BVals (genSizes m n r s) C o β₁ := hβ₁.bvals
  have hb₂ : BVals (genSizes m n r s) C o β₂ := hβ₂.bvals
  have hcons := consistent_of_tileable hC htile hb₁
  have hoR : IsBoundaryPoint (rfD C) o.1 (-o.2) :=
    (isBoundaryPoint_rf (fun _ => Iff.rfl) o.1 (-o.2)).mpr
      (by rw [show -(-o.2) = o.2 by omega]; exact ho)
  have hoT : IsBoundaryPoint (trD C) o.2 o.1 :=
    (isBoundaryPoint_tr (fun _ => Iff.rfl) o.2 o.1).mpr ho
  rcases h with ⟨h1, h2, hM, hN⟩ | ⟨h1, h2, hM, hN⟩ | ⟨h1, h2, hM, hN⟩ | ⟨h1, h2, hM, hN⟩
  · exact NStep.complete hg hC ho hb₁ hb₂ (topEdge_id h1 h2 hM) htile hN
  · exact tileable_rfD_iff.mp (NStep.complete hg (isRegion_rf hC) (o := (o.1, -o.2)) hoR hb₁.rf
      hb₂.rf (topEdge_rf h1 h2 hM hcons) (tileable_rfD_iff.mpr htile) hN)
  · exact tileable_trD_iff.mp (NStep.complete hg.trans (isRegion_tr hC) (o := (o.2, o.1)) hoT
      hb₁.tr hb₂.tr (topEdge_tr h1 h2 hM) (tileable_trD_iff.mpr htile) hN)
  · have hoTR : IsBoundaryPoint (rfD (trD C)) o.2 (-o.1) :=
      (isBoundaryPoint_rf (fun _ => Iff.rfl) o.2 (-o.1)).mpr
        (by rw [show -(-o.1) = o.1 by omega]; exact hoT)
    exact tileable_trD_iff.mp (tileable_rfD_iff.mp (NStep.complete hg.trans
      (isRegion_rf (isRegion_tr hC)) (o := (o.2, -o.1)) hoTR hb₁.tr.rf hb₂.tr.rf
      (topEdge_trf h1 h2 hM hcons) (tileable_rfD_iff.mpr (tileable_trD_iff.mpr htile)) hN))

/-- **A rejection is correct.** If `C` is a region and the round rejects, `C` has no tiling. -/
theorem GenReject.not_tileable (hg : IsGenPair m n r s) (hC : IsRegion C)
    (h : GenReject m n r s C) : ¬ Tileable (genSizes m n r s) C := by
  intro htile
  obtain ⟨o, β₁, β₂, x, y, ho, hβ₁, hβ₂, h⟩ := h
  have hb₁ : BVals (genSizes m n r s) C o β₁ := hβ₁.bvals
  have hb₂ : BVals (genSizes m n r s) C o β₂ := hβ₂.bvals
  have hcons := consistent_of_tileable hC htile hb₁
  have hoR : IsBoundaryPoint (rfD C) o.1 (-o.2) :=
    (isBoundaryPoint_rf (fun _ => Iff.rfl) o.1 (-o.2)).mpr
      (by rw [show -(-o.2) = o.2 by omega]; exact ho)
  have hoT : IsBoundaryPoint (trD C) o.2 o.1 :=
    (isBoundaryPoint_tr (fun _ => Iff.rfl) o.2 o.1).mpr ho
  rcases h with ⟨h1, h2, hM, hN⟩ | ⟨h1, h2, hM, hN⟩ | ⟨h1, h2, hM, hN⟩ | ⟨h1, h2, hM, hN⟩
  · exact NReject.not_tileable hg hC ho hb₁ hb₂ (topEdge_id h1 h2 hM) hN htile
  · exact NReject.not_tileable hg (isRegion_rf hC) (o := (o.1, -o.2)) hoR hb₁.rf hb₂.rf
      (topEdge_rf h1 h2 hM hcons) hN (tileable_rfD_iff.mpr htile)
  · exact NReject.not_tileable hg.trans (isRegion_tr hC) (o := (o.2, o.1)) hoT hb₁.tr hb₂.tr
      (topEdge_tr h1 h2 hM) hN (tileable_trD_iff.mpr htile)
  · have hoTR : IsBoundaryPoint (rfD (trD C)) o.2 (-o.1) :=
      (isBoundaryPoint_rf (fun _ => Iff.rfl) o.2 (-o.1)).mpr
        (by rw [show -(-o.1) = o.1 by omega]; exact hoT)
    exact NReject.not_tileable hg.trans (isRegion_rf (isRegion_tr hC)) (o := (o.2, -o.1)) hoTR
      hb₁.tr.rf hb₂.tr.rf (topEdge_trf h1 h2 hM hcons) hN
      (tileable_rfD_iff.mpr (tileable_trD_iff.mpr htile))

end Tiling.Rect2
