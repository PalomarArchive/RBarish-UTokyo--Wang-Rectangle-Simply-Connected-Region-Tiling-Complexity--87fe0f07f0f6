module

public import Tiling.Rect2.PropNecessary
import Lean.Elab.Tactic.Omega

/-!
# One round in normal position

A set `D` with boundary labels `β₁`, `β₂` is in *normal position* at the east edge `(xt, yt)` if
this edge is a chosen edge (`TopEdge`): exterior, with `D` below it, of maximal height among the
exterior edges. One round in normal position (`NStep`) removes the cells of a proposed stair that
passes the tests (`PropOK`), if there is one; otherwise it removes the copy of `R` at
`(lowR, yt - n)` whose top contains the chosen edge, provided that it lies in `D`; otherwise it
rejects (`NReject`).

* `NStep.sound`: the removed set lies in `D`, has a tiling, is connected, and contains a cell next
  to a cell outside `D` (no hypothesis on `D` beyond `¬ D (xt, yt)`);
* `NStep.complete`: if `D` is a region with a tiling and boundary values `β₁`, `β₂` (`BVals`), and
  the edge is a chosen edge, then the cells of `D` outside the removed set have a tiling;
* `NReject.not_tileable`: under the same hypotheses, a rejection means that `D` has no tiling.

The two last statements rest on a minimal tiling (`MinCtx`): a stair that passes the tests is cut
out of it (`MinCtx.tileable_diff_stair`), and if no stair passes the tests, the copy of `R` at the
chosen edge is one of its tiles (`MinCtx.propOK_or_R`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

variable {m n r s : Nat}

/-- **One round in normal position chooses the set `X`.** Either `X` is the set of cells of a
proposed stair that passes the tests, or no proposed stair passes the tests and `X` is the copy
of `R` at `(lowR, yt - n)`, which lies in `D`. -/
def NStep (m n r s : Nat) (D : Cell → Prop) (β₁ : Cell → FP m s) (β₂ : Cell → FP r n)
    (xt yt : Int) (X : Cell → Prop) : Prop :=
  (∃ xl k A L y₀, PropOK m n r s D β₁ β₂ xt yt xl k A L y₀ ∧
    ∀ c, X c ↔ StairCell m r s k A L y₀ c) ∨
  ((∀ xl k A L y₀, ¬ PropOK m n r s D β₁ β₂ xt yt xl k A L y₀) ∧
    (∀ c, InRect m n (lowR β₁ xt yt, yt - n) c → D c) ∧
    ∀ c, X c ↔ InRect m n (lowR β₁ xt yt, yt - n) c)

/-- **One round in normal position rejects**: no proposed stair passes the tests, and the copy
of `R` at `(lowR, yt - n)` does not lie in `D`. -/
def NReject (m n r s : Nat) (D : Cell → Prop) (β₁ : Cell → FP m s) (β₂ : Cell → FP r n)
    (xt yt : Int) : Prop :=
  (∀ xl k A L y₀, ¬ PropOK m n r s D β₁ β₂ xt yt xl k A L y₀) ∧
    ¬ ∀ c, InRect m n (lowR β₁ xt yt, yt - n) c → D c

/-- The rounds in normal position cover all cases. -/
theorem nstep_or_nreject (D : Cell → Prop) (β₁ : Cell → FP m s) (β₂ : Cell → FP r n)
    (xt yt : Int) : (∃ X, NStep m n r s D β₁ β₂ xt yt X) ∨ NReject m n r s D β₁ β₂ xt yt := by
  by_cases h : ∃ xl k A L y₀, PropOK m n r s D β₁ β₂ xt yt xl k A L y₀
  · obtain ⟨xl, k, A, L, y₀, hP⟩ := h
    exact Or.inl ⟨_, Or.inl ⟨xl, k, A, L, y₀, hP, fun _ => Iff.rfl⟩⟩
  · have h' : ∀ xl k A L y₀, ¬ PropOK m n r s D β₁ β₂ xt yt xl k A L y₀ :=
      fun xl k A L y₀ hP => h ⟨xl, k, A, L, y₀, hP⟩
    by_cases hR : ∀ c, InRect m n (lowR β₁ xt yt, yt - n) c → D c
    · exact Or.inl ⟨_, Or.inr ⟨h', hR, fun _ => Iff.rfl⟩⟩
    · exact Or.inr ⟨h', hR⟩

variable {D : Cell → Prop} {β₁ : Cell → FP m s} {β₂ : Cell → FP r n} {xt yt : Int}
  {X : Cell → Prop}

/-- **Soundness of a round in normal position.** The removed set lies in `D`, has a tiling by the
two tiles, is nonempty and connected, and has a cell next to a cell outside `D`. -/
theorem NStep.sound (hg : IsGenPair m n r s) (hout : ¬ D (xt, yt))
    (h : NStep m n r s D β₁ β₂ xt yt X) :
    (∀ c, X c → D c) ∧ Tileable (genSizes m n r s) X ∧ (∃ c, X c) ∧ Connected X ∧
      ∃ c c', X c ∧ ¬ D c' ∧ Adjacent c c' := by
  obtain ⟨hm, hn, hr, hs, _, _⟩ := hg
  rcases h with ⟨xl, k, A, L, y₀, hP, hX⟩ | ⟨_, hR, hX⟩
  · obtain ⟨hlo1, hlo2⟩ := hP.lower (by omega)
    refine ⟨fun c hc => hP.mem ((hX c).mp hc), ?_, ⟨_, (hX _).mpr hlo1⟩, ?_,
      ⟨_, _, (hX _).mpr hlo1, hlo2, by unfold Adjacent; dsimp only; omega⟩⟩
    · exact ((tileable_stair (m := m) (by omega) (by omega) A L y₀ k).mono_sizes
        (fun z hz => by
          rw [List.mem_singleton.mp hz]
          exact List.mem_cons_of_mem _ List.mem_cons_self)).congr (fun c => (hX c).symm)
    · intro c d hc hd
      exact (hP.connected (by omega) (by omega) (by omega) c d ((hX c).mp hc)
        ((hX d).mp hd)).mono (fun z hz => (hX z).mpr hz)
  · have he := lastExp_lt (by omega : 0 < m) (β₁ (xt, yt))
    have hin : InRect m n (lowR β₁ xt yt, yt - n) (xt, yt - 1) := by
      unfold InRect lowR; dsimp only; omega
    refine ⟨fun c hc => hR c ((hX c).mp hc), ?_, ⟨_, (hX _).mpr hin⟩, ?_,
      ⟨_, _, (hX _).mpr hin, hout, by unfold Adjacent; dsimp only; omega⟩⟩
    · refine ⟨[(m, n, (lowR β₁ xt yt, yt - n))], tiling_cons
        (isRectTiling_nil _ _ (fun c hc => hc)) List.mem_cons_self (fun c _ h => h)
        (fun c => ⟨fun hc => Or.inl ((hX c).mp hc), fun hc => ?_⟩)⟩
      rcases hc with hc | hc
      · exact (hX c).mpr hc
      · exact hc.elim
    · intro c d hc hd
      exact (joined_rect _ _ _ c d ((hX c).mp hc) ((hX d).mp hd)).mono
        (fun z hz => (hX z).mpr hz)

/-- **Completeness of a round in normal position.** For a region with a tiling, boundary values
at a boundary point and a chosen edge, the cells outside the removed set have a tiling. -/
theorem NStep.complete (hg : IsGenPair m n r s) (hD : IsRegion D) {o : Cell}
    (ho : IsBoundaryPoint D o.1 o.2) (hb₁ : BVals (genSizes m n r s) D o β₁)
    (hb₂ : BVals (genSizes m n r s) D o β₂) {ρ : Bool} (htop : TopEdge ρ D β₁ xt yt)
    (htile : Tileable (genSizes m n r s) D) (h : NStep m n r s D β₁ β₂ xt yt X) :
    Tileable (genSizes m n r s) (fun c => D c ∧ ¬ X c) := by
  obtain ⟨C⟩ := exists_minCtx hD htile ho hb₁ hb₂ ρ
  rcases h with ⟨xl, k, A, L, y₀, hP, hX⟩ | ⟨hno, _, hX⟩
  · exact (C.tileable_diff_stair hg htop hD.2.1 hP).congr (fun c => by rw [hX c])
  · rcases C.propOK_or_R hg htop hD.2.1 with ⟨xl, k, A, L, y₀, hP⟩ | hR
    · exact absurd hP (hno xl k A L y₀)
    · exact (C.tileable_diff_tile hR).2.congr (fun c => by rw [hX c])

/-- **A rejection is correct.** For a region with boundary values at a boundary point and a
chosen edge, a rejection means that the region has no tiling. -/
theorem NReject.not_tileable (hg : IsGenPair m n r s) (hD : IsRegion D) {o : Cell}
    (ho : IsBoundaryPoint D o.1 o.2) (hb₁ : BVals (genSizes m n r s) D o β₁)
    (hb₂ : BVals (genSizes m n r s) D o β₂) {ρ : Bool} (htop : TopEdge ρ D β₁ xt yt)
    (h : NReject m n r s D β₁ β₂ xt yt) : ¬ Tileable (genSizes m n r s) D := by
  intro htile
  obtain ⟨C⟩ := exists_minCtx hD htile ho hb₁ hb₂ ρ
  rcases C.propOK_or_R hg htop hD.2.1 with ⟨xl, k, A, L, y₀, hP⟩ | hR
  · exact h.1 xl k A L y₀ hP
  · exact h.2 (C.tileable_diff_tile hR).1

end Tiling.Rect2
