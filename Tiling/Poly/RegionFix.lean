module

public import Tiling.Poly.RegionRule
import Lean.Elab.Tactic.Omega

/-!
# The closure computed by the region test

For a word `u` of length `n`, the kind of a cell `(x, y)` with natural coordinates is the bit
`cellBit u x y`: whether the cell belongs to the set that `u` describes. `Reach n k a b c d`
says that the cell `(c, d)` is reached from the cell `(a, b)` by steps to adjacent cells of the
box `[0, n]²` that keep the kind `k`.

The stage of the rule `reachBody` extends `u` by the relation of exactly the quadruples
`(a, b, c, d)` with `Reach n (cellBit u) a b c d` (`reachFix_spec`): the rule is sound, and a
relation that is closed under the rule is complete. Consequently the formula `missF` holds on
the result exactly if two cells of the box of the same kind are not reached from each other
(`reachFix_miss`).
-/

@[expose] public section

namespace Tiling.Poly

open Complexity Complexity.StackTableauEmitter

/-! ## Reaching cells of the same kind -/

/-- Two cells with natural coordinates are adjacent. -/
def NAdj (c d c' d' : Nat) : Prop :=
  (c = c' ∧ (d + 1 = d' ∨ d' + 1 = d)) ∨ (d = d' ∧ (c + 1 = c' ∨ c' + 1 = c))

/-- The cell `(c, d)` is reached from the cell `(a, b)` by steps to adjacent cells of the box
`[0, n]²` that keep the kind `k`. -/
inductive Reach (n : Nat) (k : Nat → Nat → Bool) (a b : Nat) : Nat → Nat → Prop where
  | refl : Reach n k a b a b
  | step {c d c' d' : Nat} (path : Reach n k a b c d) (adj : NAdj c d c' d') (hc : c' ≤ n)
      (hd : d' ≤ n) (same : k c' d' = k c d) : Reach n k a b c' d'

/-- A cell that is reached from a cell of the box lies in the box. -/
theorem Reach.le {n : Nat} {k : Nat → Nat → Bool} {a b c d : Nat} (h : Reach n k a b c d)
    (ha : a ≤ n) (hb : b ≤ n) : c ≤ n ∧ d ≤ n := by
  cases h with
  | refl => exact ⟨ha, hb⟩
  | step _ _ hc hd _ => exact ⟨hc, hd⟩

/-- A cell that is reached from a cell has the kind of this cell. -/
theorem Reach.kind {n : Nat} {k : Nat → Nat → Bool} {a b c d : Nat} (h : Reach n k a b c d) :
    k c d = k a b := by
  induction h with
  | refl => rfl
  | step _ _ _ _ same ih => exact same.trans ih

/-- **The rule is sound**: if all ones of the bitmap are justified, so are the quadruples that
satisfy the premise of the rule. -/
theorem Extends.reach_of_rule {u w : Word} (h : Extends u w) {a b : Nat}
    (hs : ∀ c d, c ≤ u.length → d ≤ u.length → CBit w u.length a b c d →
      Reach u.length (cellBit u) a b c d)
    {c d : Nat} (hc : c ≤ u.length) (hd : d ≤ u.length) (hr : RuleW w u.length a b c d) :
    Reach u.length (cellBit u) a b c d := by
  rcases hr with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact .refl
  · exact .step (hs _ _ h1 hd h3) (Or.inr ⟨rfl, Or.inr rfl⟩) hc hd
      ((h.sameW _ _ _ _).mp h2).symm
  · exact .step (hs _ _ (by omega) hd h3) (Or.inr ⟨rfl, Or.inl (by omega)⟩) hc hd
      ((h.sameW _ _ _ _).mp h2).symm
  · exact .step (hs _ _ hc h1 h3) (Or.inl ⟨rfl, Or.inr rfl⟩) hc hd
      ((h.sameW _ _ _ _).mp h2).symm
  · exact .step (hs _ _ hc (by omega) h3) (Or.inl ⟨rfl, Or.inl (by omega)⟩) hc hd
      ((h.sameW _ _ _ _).mp h2).symm

/-- **A bitmap that is closed under the rule is complete**: it contains every quadruple of a
cell of the box and a cell reached from it. -/
theorem Extends.cbit_of_reach {u w : Word} (h : Extends u w) {a b : Nat}
    (ha : a ≤ u.length) (hb : b ≤ u.length)
    (hcl : ∀ c d, c ≤ u.length → d ≤ u.length → RuleW w u.length a b c d →
      CBit w u.length a b c d)
    {c d : Nat} (hr : Reach u.length (cellBit u) a b c d) : CBit w u.length a b c d := by
  induction hr with
  | refl => exact hcl a b ha hb (Or.inl ⟨rfl, rfl⟩)
  | @step c d c' d' path adj hc hd same ih =>
    have hle := path.le ha hb
    have hs : SameW w u.length c d c' d' := (h.sameW _ _ _ _).mpr same.symm
    apply hcl c' d' hc hd
    rcases adj with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · right; right; right; right
      exact ⟨by omega, by simpa using hs, by simpa using ih⟩
    · right; right; right; left
      exact ⟨hle.2, hs, ih⟩
    · right; right; left
      exact ⟨by omega, by simpa using hs, by simpa using ih⟩
    · right; left
      exact ⟨hle.1, hs, ih⟩

/-! ## The closure -/

/-- The word of the closure: the input followed by the relation of the quadruples
`(a, b, c, d)` such that `(c, d)` is reached from `(a, b)`. -/
def reachFix (u : Word) : Word := relStage reachBody u

/-- The word of the closure is computed in polynomial time. -/
theorem polyTime_reachFix : PolyTime reachFix := polyTime_relStage reachBody

/-- The word of the closure starts with the input. -/
theorem staged_reachFix (u : Word) : Staged quadsM u (reachFix u) :=
  staged_relStage reachBody u

theorem length_reachFix (u : Word) : (reachFix u).length = u.length + quads u.length :=
  length_relStage reachBody u

/-- **The closure is exact.** The relation of the word of the closure contains exactly the
quadruples `(a, b, c, d)` of numbers at most `|u|` such that the cell `(c, d)` is reached from
the cell `(a, b)`. -/
theorem reachFix_spec (u : Word) {a b c d : Nat} (ha : a ≤ u.length) (hb : b ≤ u.length)
    (hc : c ≤ u.length) (hd : d ≤ u.length) :
    CBit (reachFix u) u.length a b c d ↔ Reach u.length (cellBit u) a b c d := by
  apply relStage_exact reachBody u (fun a b c d => Reach u.length (cellBit u) a b c d)
    _ _ ha hb hc hd
  · intro w hw hs a b c d ha hb hc hd hbody
    exact hw.extends.reach_of_rule (fun c d hc hd hbit => hs a b c d ha hb hc hd hbit) hc hd
      ((eval_reachBody w _ a b c d).mp hbody)
  · intro w hw hcl a b c d ha hb hc hd hr
    exact hw.extends.cbit_of_reach ha hb
      (fun c d hc hd hrule => hcl a b c d ha hb hc hd ((eval_reachBody w _ a b c d).mpr hrule))
      hr

/-- **The test of the closure.** The formula `missF` holds on the word of the closure exactly
if some cell of the box is not reached from a cell of the box of the same kind. -/
theorem reachFix_miss (u : Word) (j : Nat) :
    missF.eval (reachFix u) (extend j (fun _ => (reachFix u).length)) ↔
      ∃ a b c d, a ≤ u.length ∧ b ≤ u.length ∧ c ≤ u.length ∧ d ≤ u.length ∧
        cellBit u a b = cellBit u c d ∧ ¬ Reach u.length (cellBit u) a b c d := by
  have hsh := (staged_reachFix u).extends
  rw [length_reachFix u, eval_missF]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, hsame, hno⟩
    refine ⟨a, b, c, d, by omega, by omega, by omega, by omega, (hsh.sameW _ _ _ _).mp hsame,
      fun hr => hno ((reachFix_spec u (by omega) (by omega) (by omega) (by omega)).mpr hr)⟩
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, hsame, hno⟩
    exact ⟨a, by omega, b, by omega, c, by omega, d, by omega, (hsh.sameW _ _ _ _).mpr hsame,
      fun hc' => hno ((reachFix_spec u ha hb hc hd).mp hc')⟩

end Tiling.Poly
