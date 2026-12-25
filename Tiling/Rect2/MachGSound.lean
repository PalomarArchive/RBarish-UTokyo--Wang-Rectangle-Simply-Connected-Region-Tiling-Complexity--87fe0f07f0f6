module

public import Tiling.Rect2.MachGTrans
public import Tiling.Rect2.MachGIter
import Lean.Elab.Tactic.Omega

/-!
# The soundness facts on one round

For a nonempty finite set `D` of cells the round has its data: the least cell `c₀` of `D`, the
chosen time `t` of the walk around its component and the point `(xs, ys)` of the walk at that
time (`exists_round`). The removed cells and the rejection of the round are read off the last
window for these data (`remSetG_iff`, `rejG_iff`). If the round does not reject, the removed
cells form a removed set of the component of `c₀` (`remSetG_remOK`). Hence a tiling of the rest
gives a tiling of `D` (`round_sound`), the round removes a cell (`round_progress`), and the rest
has a connected complement if `D` has one (`round_connected`).

The remaining facts on a round concern one component with a tiling (`CompComplete`): the round
does not reject it and the rest of the component has a tiling. With them the round does not
reject a set with a tiling and a connected complement and its rest has a tiling
(`round_complete`), so `RoundOK` holds (`roundOK_of_comp`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

variable {m n r s : Nat}

/-- The data of the round on a nonempty set. -/
theorem exists_round (m s : Nat) {D : Cell → Prop} {L : Nat} (hfin : IsFinite D)
    (hbd : ∀ c, D c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) {c : Cell} (hc : D c) :
    ∃ x₀ y₀ : Nat, IsLeastCell D ((x₀ : Int), (y₀ : Int)) ∧
      ∃ t, IsChosenT m s true (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) L t ∧
      ∃ xs ys : Nat, bwalk (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) t =
        ((xs : Int), (ys : Int)) := by
  obtain ⟨c₀, hc₀⟩ := exists_isLeastCell hfin hc
  have hb := hbd _ hc₀.1
  obtain ⟨x₀, hx⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c₀.1 by omega)
  obtain ⟨y₀, hy⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c₀.2 by omega)
  have e : c₀ = ((x₀ : Int), (y₀ : Int)) := Prod.ext hx hy
  subst e
  obtain ⟨t, ht⟩ := exists_isChosenT m s true (comp D ((x₀ : Int), (y₀ : Int)))
    ((x₀ : Int), (y₀ : Int)) (L := L) (by dsimp only at hb; omega)
  have ho : Topo.BoundaryPoint (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) :=
    isBoundaryPoint_iff.mp hc₀.bpoint
  obtain ⟨xs, ys, exy, _⟩ := bwalk_coords_of (fun c h => hbd c (comp_mem h)) ho t
  exact ⟨x₀, y₀, hc₀, t, ht, xs, ys, exy⟩

/-- The removed cells of the round, read off the last window for the data of the round. -/
theorem remSetG_iff {D : Cell → Prop} {L x₀ y₀ t xs ys : Nat}
    (hc₀ : IsLeastCell D ((x₀ : Int), (y₀ : Int)))
    (ht : IsChosenT m s true (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) L t)
    (exy : bwalk (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) t =
      ((xs : Int), (ys : Int))) (c : Cell) :
    RemSetG m n r s D L c ↔ ∃ x y : Nat, c = ((x : Int), (y : Int)) ∧ x ≤ L ∧ y ≤ L ∧
      RoundT m n r s (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) t xs ys L
        0 x y 0 := by
  constructor
  · rintro ⟨x₁, y₁, hc₁, t₁, ht₁, xs₁, ys₁, exy₁, h⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := round_data_unique hc₁ hc₀ ht₁ ht exy₁ exy
    exact h
  · intro h
    exact ⟨x₀, y₀, hc₀, t, ht, xs, ys, exy, h⟩

/-- The rejection of the round, read off the last window for the data of the round. -/
theorem rejG_iff {D : Cell → Prop} {L x₀ y₀ t xs ys : Nat}
    (hc₀ : IsLeastCell D ((x₀ : Int), (y₀ : Int)))
    (ht : IsChosenT m s true (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) L t)
    (exy : bwalk (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) t =
      ((xs : Int), (ys : Int))) :
    RejG m n r s D L ↔
      RoundT m n r s (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) t xs ys L
        1 0 0 0 := by
  constructor
  · rintro ⟨x₁, y₁, hc₁, t₁, ht₁, xs₁, ys₁, exy₁, h⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := round_data_unique hc₁ hc₀ ht₁ ht exy₁ exy
    exact h
  · intro h
    exact ⟨x₀, y₀, hc₀, t, ht, xs, ys, exy, h⟩

/-- **The removed cells of a round that does not reject a nonempty set** form a removed set of
the component of the least cell. -/
theorem remSetG_remOK (hg : IsGenPair m n r s) {D : Cell → Prop} {L : Nat} (hfin : IsFinite D)
    (hbd : ∀ c, D c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) (hL : 4 ≤ L)
    (hbig : 2 * (m + n + r + s) ≤ L) (hnrej : ¬ RejectG m n r s D L) {c : Cell} (hc : D c) :
    ∃ c₀, D c₀ ∧ RemOK (genSizes m n r s) (comp D c₀) (RemSetG m n r s D L) := by
  obtain ⟨x₀, y₀, hc₀, t, ht, xs, ys, exy⟩ := exists_round m s hfin hbd hc
  have hR := round_remOK hg (fun c h => hbd c (comp_mem h)) (isBoundaryPoint_iff.mp hc₀.bpoint)
    ht exy hL hbig (fun h => hnrej ⟨(rejG_iff hc₀ ht exy).mpr h, c, hc⟩)
  exact ⟨_, hc₀.1, remOK_congr hR (fun _ => Iff.rfl) (fun d => (remSetG_iff hc₀ ht exy d).symm)⟩

/-- A set without cells has no removed cells. -/
theorem remSetG_empty {D : Cell → Prop} {L : Nat} (hne : ¬ ∃ c, D c) (c : Cell) :
    ¬ RemSetG m n r s D L c := by
  rintro ⟨x₀, y₀, hc₀, _⟩
  exact hne ⟨_, hc₀.1⟩

/-- **Soundness of a round**: a tiling of the rest gives a tiling of the set. -/
theorem round_sound (hg : IsGenPair m n r s) {D : Cell → Prop} {L : Nat} (hfin : IsFinite D)
    (hbd : ∀ c, D c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) (hL : 4 ≤ L)
    (hbig : 2 * (m + n + r + s) ≤ L) (hnrej : ¬ RejectG m n r s D L)
    (hrest : Tileable (genSizes m n r s) (RestG m n r s D L)) : Tileable (genSizes m n r s) D := by
  by_cases hne : ∃ c, D c
  · obtain ⟨c, hc⟩ := hne
    obtain ⟨c₀, _, hR⟩ := remSetG_remOK hg hfin hbd hL hbig hnrej hc
    refine Tileable.union hrest hR.2.1 (fun d hd hX => hd.2 hX) (fun d => ?_)
    constructor
    · intro hd
      by_cases hX : RemSetG m n r s D L d
      · exact Or.inr hX
      · exact Or.inl ⟨hd, hX⟩
    · rintro (hd | hX)
      · exact hd.1
      · exact comp_mem (hR.1 d hX)
  · have e : D = RestG m n r s D L :=
      funext fun d => propext ⟨fun h => absurd ⟨d, h⟩ hne, fun h => h.1⟩
    rw [e]; exact hrest

/-- **Progress of a round**: a round that does not reject a nonempty set removes a cell. -/
theorem round_progress (hg : IsGenPair m n r s) {D : Cell → Prop} {L : Nat} (hfin : IsFinite D)
    (hbd : ∀ c, D c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) (hL : 4 ≤ L)
    (hbig : 2 * (m + n + r + s) ≤ L) (hnrej : ¬ RejectG m n r s D L) (hne : ∃ c, D c) :
    ∃ c, D c ∧ ¬ RestG m n r s D L c := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨c₀, _, hR⟩ := remSetG_remOK hg hfin hbd hL hbig hnrej hc
  obtain ⟨d, hd⟩ := hR.2.2.1
  exact ⟨d, comp_mem (hR.1 d hd), fun h => h.2 hd⟩

/-- **The complement of the rest is connected** if the complement of the set is connected and
the round does not reject. -/
theorem round_connected (hg : IsGenPair m n r s) {D : Cell → Prop} {L : Nat} (hfin : IsFinite D)
    (hbd : ∀ c, D c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) (hL : 4 ≤ L)
    (hbig : 2 * (m + n + r + s) ≤ L) (hnrej : ¬ RejectG m n r s D L)
    (hcc : Connected (fun c => ¬ D c)) : Connected (fun c => ¬ RestG m n r s D L c) := by
  by_cases hne : ∃ c, D c
  · obtain ⟨c, hc⟩ := hne
    obtain ⟨c₀, _, hR⟩ := remSetG_remOK hg hfin hbd hL hbig hnrej hc
    obtain ⟨hsub, _, _, hconn, q, o, hq, ho, hqo⟩ := hR
    have hoD : ¬ D o := fun hD => ho (comp_adj (hsub q hq) hqo hD)
    exact connected_compl_diff hcc hconn hq hoD hqo
  · have e : (fun c => ¬ RestG m n r s D L c) = (fun c => ¬ D c) :=
      funext fun d => propext ⟨fun _ hd => hne ⟨d, hd⟩, fun h hr => h hr.1⟩
    rw [e]; exact hcc

/-- **Completeness of a round on one component**: a round on a region `C` with a tiling, from a
least cell `c₀`, with the chosen time `t` and the point `(xs, ys)` of the walk at that time, does
not reject, and the cells of `C` that it does not remove have a tiling. -/
def CompComplete (m n r s : Nat) : Prop :=
  ∀ (C : Cell → Prop) (c₀ : Cell) (L t xs ys : Nat), IsRegion C →
    Tileable (genSizes m n r s) C → (∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) →
    IsLeastCell C c₀ → (∀ γ : List Cell, γ.Nodup → (∀ p ∈ γ, IsPoint C p.1 p.2) → γ.length ≤ L) →
    IsChosenT m s true C c₀ L t → bwalk C c₀ t = ((xs : Int), (ys : Int)) → 4 ≤ L →
    2 * (m + n + r + s) ≤ L →
    ¬ RoundT m n r s C c₀ t xs ys L 1 0 0 0 ∧
    Tileable (genSizes m n r s) (fun c => C c ∧ ¬ ∃ x y : Nat, c = ((x : Int), (y : Int)) ∧
      x ≤ L ∧ y ≤ L ∧ RoundT m n r s C c₀ t xs ys L 0 x y 0)

/-- The least cell of a set is the least cell of its component. -/
theorem IsLeastCell.comp {D : Cell → Prop} {c₀ : Cell} (h : IsLeastCell D c₀) :
    IsLeastCell (comp D c₀) c₀ :=
  ⟨comp_self h.1, fun d hd => h.2 d (comp_mem hd)⟩

/-- **Completeness of a round** on a set with a tiling and a connected complement. -/
theorem round_complete (hg : IsGenPair m n r s) (hcc : CompComplete m n r s) {D : Cell → Prop}
    {L : Nat} (hfin : IsFinite D) (hbd : ∀ c, D c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L)
    (hL : 4 ≤ L) (hbig : 2 * (m + n + r + s) ≤ L) (hconn : Connected (fun c => ¬ D c))
    (hN : ∀ γ : List Cell, γ.Nodup → (∀ p ∈ γ, IsPoint D p.1 p.2) → γ.length ≤ L)
    (htile : Tileable (genSizes m n r s) D) :
    ¬ RejectG m n r s D L ∧ Tileable (genSizes m n r s) (RestG m n r s D L) := by
  by_cases hne : ∃ c, D c
  · obtain ⟨c, hc⟩ := hne
    obtain ⟨x₀, y₀, hc₀, t, ht, xs, ys, exy⟩ := exists_round m s hfin hbd hc
    have hN' : ∀ γ : List Cell, γ.Nodup →
        (∀ p ∈ γ, IsPoint (comp D ((x₀ : Int), (y₀ : Int))) p.1 p.2) → γ.length ≤ L := by
      intro γ hγ hp
      refine hN γ hγ (fun p hpγ => ?_)
      rcases hp p hpγ with h | h | h | h
      · exact Or.inl (comp_mem h)
      · exact Or.inr (Or.inl (comp_mem h))
      · exact Or.inr (Or.inr (Or.inl (comp_mem h)))
      · exact Or.inr (Or.inr (Or.inr (comp_mem h)))
    obtain ⟨hnr, hrest⟩ := hcc _ _ L t xs ys (isRegion_comp hfin hconn hc₀.1)
      (tileable_comp htile _) (fun c h => hbd c (comp_mem h)) hc₀.comp hN' ht exy hL hbig
    have hR := round_remOK hg (fun c h => hbd c (comp_mem h)) (isBoundaryPoint_iff.mp hc₀.bpoint)
      ht exy hL hbig hnr
    refine ⟨fun h => hnr ((rejG_iff hc₀ ht exy).mp h.1), ?_⟩
    refine Tileable.union (tileable_diff_comp htile ((x₀ : Int), (y₀ : Int))) hrest
      (fun d hd hd' => hd.2 hd'.1) (fun d => ?_)
    show D d ∧ ¬ RemSetG m n r s D L d ↔ _
    rw [remSetG_iff hc₀ ht exy d]
    constructor
    · rintro ⟨hd, hX⟩
      by_cases hC : comp D ((x₀ : Int), (y₀ : Int)) d
      · exact Or.inr ⟨hC, hX⟩
      · exact Or.inl ⟨hd, hC⟩
    · rintro (⟨hd, hC⟩ | ⟨hC, hX⟩)
      · exact ⟨hd, fun hX => hC (hR.1 d hX)⟩
      · exact ⟨comp_mem hC, hX⟩
  · refine ⟨fun h => hne h.2, ?_⟩
    have e : RestG m n r s D L = D :=
      funext fun d => propext ⟨fun h => h.1, fun h => absurd ⟨d, h⟩ hne⟩
    rw [e]; exact htile

/-- **The facts on one round** from the completeness on one component. -/
theorem roundOK_of_comp (hg : IsGenPair m n r s) (hcc : CompComplete m n r s) :
    RoundOK m n r s := by
  intro D L hfin hbd hL hbig
  refine ⟨round_sound hg hfin hbd hL hbig, fun hconn hN htile => ?_,
    round_progress hg hfin hbd hL hbig⟩
  obtain ⟨hnr, hrest⟩ := round_complete hg hcc hfin hbd hL hbig hconn hN htile
  exact ⟨hnr, hrest, round_connected hg hfin hbd hL hbig hnr hconn⟩

/-- **The general case in polynomial time, from the completeness on one component.** -/
theorem genInP_of_comp (h : ∀ m n r s, IsGenPair m n r s → CompComplete m n r s) : GenInP :=
  genInP_of fun m n r s hg => roundOK_of_comp hg (h m n r s hg)

end Tiling.Rect2
