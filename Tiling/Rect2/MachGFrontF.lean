module

public import Tiling.Rect2.MachGLabels
import Lean.Elab.Tactic.Omega

/-!
# The first seven windows of a round of the general case

`frontFW` adds the window `6` of the frame (`fBody`) to the first six windows (`frontW`).
`frontF_exact` describes all seven windows: the least cell, the component `C` of the least cell
`c₀`, the walk from `c₀` with its labels in `G₁`, the highest edges and the chosen time `t`, the
walk from the point `o*` of the walk at the time `t` with its labels in `G₂`, and the virtual data
of the frame given by the direction of the step at the time `t`.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-- **The first seven windows of a round.** -/
def frontFW (K m n r s : Nat) (v : Word) : Word := winFix K 6 (fBody m n r s) (frontW K m n r s v)

theorem polyTime_frontFW (K m n r s : Nat) : PolyTime (frontFW K m n r s) := by
  unfold frontFW
  exact polyTime_comp (polyTime_winFix K 6 _) (polyTime_frontW K m n r s)

/-- The positions of the first seven windows. -/
def InFrontF (L j : Nat) : Prop := InFront L j ∨ InWin L 6 j

/-- **The first seven windows after their fixed points.** -/
theorem frontF_exact {K m n r s : Nat} (hK : 7 ≤ K) (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 2 ≤ r)
    (hn : 2 ≤ n) {v : Word} {L : Nat} (hlaid : Laid K L v) (hL : 2 ≤ L) (hmsL : m + s ≤ L)
    (hrnL : r + n ≤ L) {D : Cell → Prop} (hR : ReadsSet v L D) (hpos : PosCells D)
    {x₀ y₀ : Nat} (hc₀ : IsLeastCell D ((x₀ : Int), (y₀ : Int))) :
    ∃ t, IsChosenT m s true (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) L t ∧
    ∃ xs ys : Nat,
      bwalk (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) t =
        ((xs : Int), (ys : Int)) ∧
      Agree (InFrontF L) v (frontFW K m n r s v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (frontFW K m n r s v) L 0 a b c d ↔ T0 m 0 D a b c d) ∧
        (WBit (frontFW K m n r s v) L 1 a b c d ↔ T1 D a b c d) ∧
        (WBit (frontFW K m n r s v) L 2 a b c d ↔
          TWk m s (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) a b c d) ∧
        (WBit (frontFW K m n r s v) L 3 a b c d ↔
          TN m s true (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) L a b c d) ∧
        (WBit (frontFW K m n r s v) L 4 a b c d ↔
          TE m s true (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) L a b c d) ∧
        (WBit (frontFW K m n r s v) L 5 a b c d ↔
          TWk r n (comp D ((x₀ : Int), (y₀ : Int))) ((xs : Int), (ys : Int)) a b c d) ∧
        (WBit (frontFW K m n r s v) L 6 a b c d ↔
          TF m n r s (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int))
            ((xs : Int), (ys : Int)) t L a b c d) := by
  obtain ⟨t, ht, xs, ys, exy, ag, hw⟩ := front_exact (K := K) (by omega) hm hs hr hn hlaid hL
    hmsL hrnL hR hpos hc₀
  let c₀ : Cell := ((x₀ : Int), (y₀ : Int))
  let C := comp D c₀
  have hbd : ∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L := fun c hc => by
    obtain ⟨x, y, rfl, h1, h2, h3, h4⟩ := hR.bound hpos (comp_mem hc)
    dsimp only; omega
  have ho : Topo.BoundaryPoint C c₀ := isBoundaryPoint_iff.mp hc₀.bpoint
  have ho' : Topo.BoundaryPoint C ((xs : Int), (ys : Int)) := by
    rw [← exy]; exact (bwalk_bEdge ho t).1
  have h1 : ∀ x y : Nat, x ≤ L → y ≤ L →
      (WBit (frontW K m n r s v) L 1 0 x y 0 ↔ C ((x : Int), (y : Int))) := by
    intro x y hx hy
    rw [(hw 0 x y 0 (by omega) hx hy (by omega)).2.1]
    constructor
    · rintro ⟨_, _, c₁, hc₁, h⟩
      show comp D c₀ _
      rw [show c₀ = c₁ from hc₀.unique hc₁]; exact h
    · intro h; exact ⟨rfl, rfl, c₀, hc₀, h⟩
  have hlen : (frontW K m n r s v).length = L + K * quads L := ag.1.trans hlaid.1
  have hz6 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
      ¬ WBit (frontW K m n r s v) L 6 a b c d := by
    intro a b c d ha hb hc hd
    rw [ag.wbit (fun h => by
      unfold InFront at h
      rcases h with h | h | h | h | h | h <;>
        exact not_inWin_lt ha hb hc hd (by omega) h)]
    exact hlaid.zero
  obtain ⟨ag6, e6⟩ := wF_exact (K := K) (kF := 6) (by omega) (by omega) hL hmsL hrnL hlen hz6
    hbd ho ho' h1 (fun a b c d ha hb hc hd => (hw a b c d ha hb hc hd).2.2.1)
    (fun a b c d ha hb hc hd => (hw a b c d ha hb hc hd).2.2.2.1)
    (fun a b c d ha hb hc hd => (hw a b c d ha hb hc hd).2.2.2.2.1)
    (fun a b c d ha hb hc hd => (hw a b c d ha hb hc hd).2.2.2.2.2) ht
  refine ⟨t, ht, xs, ys, exy, (ag.trans ag6).mono (fun j hj => hj), fun a b c d ha hb hc hd => ?_⟩
  have keep : ∀ k, k < 6 → (WBit (frontFW K m n r s v) L k a b c d ↔
      WBit (frontW K m n r s v) L k a b c d) := fun k hk =>
    ag6.wbit (not_inWin_lt ha hb hc hd (by omega))
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := hw a b c d ha hb hc hd
  exact ⟨(keep 0 (by omega)).trans w0, (keep 1 (by omega)).trans w1, (keep 2 (by omega)).trans w2,
    (keep 3 (by omega)).trans w3, (keep 4 (by omega)).trans w4, (keep 5 (by omega)).trans w5,
    e6 a b c d ha hb hc hd⟩

end Tiling.Rect2
