module

public import Tiling.Poly.RegionTest
public import Tiling.Rect2.GenTiling
import Lean.Elab.Tactic.Omega

/-!
# Decisions in polynomial time under a promise

A language `L` is decided in polynomial time *under the promise* `Pr` (`PromiseP Pr L`) if some
language in P agrees with `L` on every word that satisfies `Pr`; on the other words nothing is
required. Equivalently, a polynomial-time function writes a word that starts with `1` exactly
for the members of `L` among the words that satisfy `Pr` (`promiseP_iff_polyTime`).

Promises combine with membership in P: if `Pr` itself is in P, then `Pr ∧ L` is in P
(`inP_of_promiseP`). Decisions under a promise are closed under conjunction, disjunction,
negation, finite conjunctions, strengthening of the promise, and polynomial-time reductions
that map the promise into the promise (`PromiseP.comp`).

For the tiling problem by rectangles, `TileLang sizes u` says that the set of cells of the word
`u` has a tiling, and the language `RectTiling sizes` is the intersection of the region test with
`TileLang sizes` (`rectTiling_iff`). The promise used for the cases of two rectangles is
`ComplConn`: the complement of the set of cells is connected. It holds for regions, it is kept
when a connected set of cells that touches the complement is removed, and every component of a
finite set with a connected complement is a region.

`GenInP` is the statement that the general case of two rectangles (`IsGenPair`) is decided in
polynomial time under this promise.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity

/-! ## Decisions under a promise -/

/-- **The language `L` is decided in polynomial time under the promise `Pr`**: some language in
P agrees with `L` on every word that satisfies `Pr`. -/
def PromiseP (Pr L : Language) : Prop :=
  ∃ L' : Language, InP L' ∧ ∀ u, Pr u → (L' u ↔ L u)

namespace PromiseP

variable {Pr Pr₂ L L₁ L₂ : Language}

/-- A language in P is decided under every promise. -/
theorem of_inP (h : InP L) : PromiseP Pr L := ⟨L, h, fun _ _ => Iff.rfl⟩

/-- Only the members among the words with the promise matter. -/
theorem congr (h : PromiseP Pr L₁) (hL : ∀ u, Pr u → (L₁ u ↔ L₂ u)) : PromiseP Pr L₂ := by
  obtain ⟨L', hL', hagree⟩ := h
  exact ⟨L', hL', fun u hu => (hagree u hu).trans (hL u hu)⟩

/-- A stronger promise. -/
theorem mono (h : PromiseP Pr L) (hPr : ∀ u, Pr₂ u → Pr u) : PromiseP Pr₂ L := by
  obtain ⟨L', hL', hagree⟩ := h
  exact ⟨L', hL', fun u hu => hagree u (hPr u hu)⟩

/-- Conjunction. -/
theorem and (h₁ : PromiseP Pr L₁) (h₂ : PromiseP Pr L₂) :
    PromiseP Pr (fun u => L₁ u ∧ L₂ u) := by
  obtain ⟨A, hA, hA'⟩ := h₁
  obtain ⟨B, hB, hB'⟩ := h₂
  exact ⟨_, InP.and hA hB, fun u hu => and_congr (hA' u hu) (hB' u hu)⟩

/-- Disjunction. -/
theorem or (h₁ : PromiseP Pr L₁) (h₂ : PromiseP Pr L₂) :
    PromiseP Pr (fun u => L₁ u ∨ L₂ u) := by
  obtain ⟨A, hA, hA'⟩ := h₁
  obtain ⟨B, hB, hB'⟩ := h₂
  exact ⟨_, InP.or hA hB, fun u hu => or_congr (hA' u hu) (hB' u hu)⟩

/-- Negation. -/
theorem not (h : PromiseP Pr L) : PromiseP Pr (fun u => ¬ L u) := by
  obtain ⟨A, hA, hA'⟩ := h
  exact ⟨_, InP.compl hA, fun u hu => not_congr (hA' u hu)⟩

/-- A conjunction of finitely many languages decided under the same promise. -/
theorem forall_lt (L : Nat → Language) (k : Nat) (h : ∀ i, i < k → PromiseP Pr (L i)) :
    PromiseP Pr (fun u => ∀ i, i < k → L i u) := by
  induction k with
  | zero => exact (of_inP inP_true).congr (fun u _ => ⟨fun _ i hi => absurd hi (by omega),
      fun _ => trivial⟩)
  | succ k ih =>
    apply (and (ih (fun i hi => h i (by omega))) (h k (by omega))).congr
    intro u _
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases hik : i = k
      · rw [hik]; exact h2
      · exact h1 i (by omega)
    · intro h'
      exact ⟨fun i hi => h' i (by omega), h' k (by omega)⟩

/-- **Reductions.** If a polynomial-time function `f` maps the words with the promise `Pr` to
words with the promise `Pr₂`, and `L u` holds exactly if `L₂ (f u)` holds for these words, then
a decision of `L₂` under `Pr₂` gives a decision of `L` under `Pr`. -/
theorem comp {f : Word → Word} (hf : PolyTime f) (h : PromiseP Pr₂ L₂)
    (hPr : ∀ u, Pr u → Pr₂ (f u)) (hL : ∀ u, Pr u → (L u ↔ L₂ (f u))) : PromiseP Pr L := by
  obtain ⟨A, hA, hA'⟩ := h
  exact ⟨fun u => A (f u), InP.comp hA hf, fun u hu => (hA' (f u) (hPr u hu)).trans (hL u hu).symm⟩

/-- A test in P that guards a decision under the promise strengthened by the test. -/
theorem and_inP {Q : Language} (hQ : InP Q) (h : PromiseP (fun u => Pr u ∧ Q u) L) :
    PromiseP Pr (fun u => Q u ∧ L u) := by
  obtain ⟨A, hA, hA'⟩ := h
  refine ⟨fun u => Q u ∧ A u, InP.and hQ hA, fun u hu => ?_⟩
  constructor
  · rintro ⟨hq, ha⟩
    exact ⟨hq, (hA' u ⟨hu, hq⟩).mp ha⟩
  · rintro ⟨hq, hl⟩
    exact ⟨hq, (hA' u ⟨hu, hq⟩).mpr hl⟩

/-- A case distinction by a test in P. -/
theorem ite {Q : Language} (hQ : InP Q) (h₁ : PromiseP (fun u => Pr u ∧ Q u) L)
    (h₂ : PromiseP (fun u => Pr u ∧ ¬ Q u) L) : PromiseP Pr L := by
  obtain ⟨A, hA, hA'⟩ := h₁
  obtain ⟨B, hB, hB'⟩ := h₂
  refine ⟨fun u => (Q u ∧ A u) ∨ (¬ Q u ∧ B u), InP.or (InP.and hQ hA) (InP.and (InP.compl hQ) hB),
    fun u hu => ?_⟩
  by_cases hq : Q u
  · rw [← hA' u ⟨hu, hq⟩]
    exact ⟨fun h => h.elim (fun h => h.2) (fun h => absurd hq h.1), fun h => Or.inl ⟨hq, h⟩⟩
  · rw [← hB' u ⟨hu, hq⟩]
    exact ⟨fun h => h.elim (fun h => absurd h.1 hq) (fun h => h.2), fun h => Or.inr ⟨hq, h⟩⟩

end PromiseP

/-- **Membership in P from a decision under a promise in P.** -/
theorem inP_of_promiseP {Pr L : Language} (hPr : InP Pr) (h : PromiseP Pr L) :
    InP (fun u => Pr u ∧ L u) := by
  obtain ⟨A, hA, hA'⟩ := h
  apply InP.congr (InP.and hPr hA)
  intro u
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (hA' u h1).mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (hA' u h1).mpr h2⟩

/-- **Decisions under a promise by polynomial-time functions.** -/
theorem promiseP_iff_polyTime {Pr L : Language} :
    PromiseP Pr L ↔ ∃ f : Word → Word, PolyTime f ∧
      ∀ u, Pr u → (L u ↔ (f u).head? = some true) := by
  constructor
  · rintro ⟨A, hA, hA'⟩
    classical
    refine ⟨fun u => [decide (A u)], polyTime_decide hA, fun u hu => ?_⟩
    rw [← hA' u hu]
    by_cases h : A u <;> simp [h]
  · rintro ⟨f, hf, hfL⟩
    exact ⟨fun u => (f u).head? = some true, inP_of_polyTime f hf (fun _ => Iff.rfl),
      fun u hu => (hfL u hu).symm⟩

/-! ## The tiling problem under promises -/

/-- The set of cells of the word `u` has a tiling by rectangles with sizes in `sizes`. -/
def TileLang (sizes : List (Nat × Nat)) (u : Word) : Prop := Tileable sizes (wordCells u)

/-- The complement of the set of cells of the word `u` is connected. -/
def ComplConn (u : Word) : Prop := Connected (fun c => ¬ wordCells u c)

/-- The tiling problem is the region test together with the tiling language. -/
theorem rectTiling_iff (sizes : List (Nat × Nat)) (u : Word) :
    RectTiling sizes u ↔ IsRegion (wordCells u) ∧ TileLang sizes u := Iff.rfl

/-- A region has a connected complement. -/
theorem complConn_of_isRegion {u : Word} (h : IsRegion (wordCells u)) : ComplConn u := h.2.2.2

/-- **The tiling problem is in P** if the tiling language is decided in polynomial time under
the promise that the complement of the set of cells is connected. -/
theorem rectTiling_inP_of_promiseP {sizes : List (Nat × Nat)}
    (h : PromiseP ComplConn (TileLang sizes)) : InP (RectTiling sizes) :=
  InP.congr (inP_of_promiseP regionTest_inP (h.mono (fun _ hu => complConn_of_isRegion hu)))
    (fun u => (rectTiling_iff sizes u).symm)

/-- **The general case of two rectangles in polynomial time.** For all sides `m, n, r, s ≥ 2`
with coprime widths and coprime heights, the tiling language of the rectangles `m × n` and
`r × s` is decided in polynomial time under the promise that the complement of the set of cells
is connected. -/
def GenInP : Prop :=
  ∀ m n r s : Nat, IsGenPair m n r s → PromiseP ComplConn (TileLang (genSizes m n r s))

end Tiling.Rect2
