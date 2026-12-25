module

public import Tiling.Rect3.FollowEvU2
import Lean.Elab.Tactic.Omega

/-!
# The conditions on joins and splits

On the join line `t` of a step `i ≥ 1` that creates stored bits, the bridge slot
`[ubX P i - 98, ubX P i)` between the main interval and the upper branch of the step joins the
region; on the split line `t` of a step `i` that removes stored bits (and is not the last step),
the bridge slot `[lbX P i + 808 * remAt P i - 98, lbX P i + 808 * remAt P i)` between the lower
branch of the step and the main interval leaves it. The two propositions of this file state what
the induction over the rows needs on these lines:

* `JoinOK`: every block of the join line that contains a column of the bridge slot is balanced;
* `SplitOK`: every block of the split line that contains a column of the bridge slot is
  balanced, and the rectangle of row `t - 1` of the bridge that is split off (the bridge after the
  last stored bit that the step removes) lies inside this block.

Both are stated for a line `t` whose row `t - 1` satisfies the invariant of the induction
(`Inv`), for a list of rectangles without repetitions (`RowDisj`), and with the homes of the
stacks that begin on `t` on the correct sides (`HomeOK`).
-/

@[expose] public section

namespace Tiling.Rect3

open Tiling

/-- **The condition on joins** for the line `t`: if the rectangles are disjoint in every row,
the invariant holds in row `t - 1`, and the homes of the stacks that begin on `t` are correct,
then on the join line `t` of a step `i ≥ 1` that creates stored bits every block that contains a
column of the bridge slot `[ubX P i - 98, ubX P i)` is balanced. -/
def JoinOK (P : Plan) (L : List PRect) (t : Int) : Prop :=
  RowDisj L → Inv P L (t - 1) → HomeOK P L (home P) t →
    ∀ i : Nat, 1 ≤ i → i < P.length → Rb P i < Rb P (i + 1) → joinLine P i = t →
    ∀ a b z : Int, IsBlock P L t a b → a < z → z < b → ubX P i - 98 ≤ z → z < ubX P i →
      Balanced P L (home P) t a b

/-- **The condition on splits** for the line `t`: if the rectangles are disjoint in every row,
the invariant holds in row `t - 1`, and the homes of the stacks that begin on `t` are correct,
then on the split line `t` of a step `i` with `i + 1 < P.length` that removes stored bits every
block that contains a column of the bridge slot
`[lbX P i + 808 * remAt P i - 98, lbX P i + 808 * remAt P i)` is balanced, and the rectangle of
row `t - 1` of the bridge after the last removed stored bit, `b (7 * (Lb P (i + 1) - 1) + 6)`,
lies inside the block. -/
def SplitOK (P : Plan) (L : List PRect) (t : Int) : Prop :=
  RowDisj L → Inv P L (t - 1) → HomeOK P L (home P) t →
    ∀ i : Nat, i + 1 < P.length → Lb P i < Lb P (i + 1) → splitLine P i = t →
    ∀ a b z : Int, IsBlock P L t a b → a < z → z < b →
      lbX P i + 808 * remAt P i - 98 ≤ z → z < lbX P i + 808 * remAt P i →
      Balanced P L (home P) t a b ∧
        ∀ r ∈ L, r.Covers (t - 1) → labOf P L r = .b (7 * (Lb P (i + 1) - 1) + 6) →
          a < r.x ∧ r.x < b

end Tiling.Rect3
