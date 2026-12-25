module

public import Tiling.Rect.Defs
public import Tiling.Wang.Defs
public import Complexity.Classes

/-!
# Least possible numbers of tiles and of colors

A number `k` is least possible for a family of tiling problems if some set of `k` tiles gives an
NP-complete problem, while every set of fewer tiles gives a problem that is in P and not
NP-complete. For colors, the number of colors that a set of Wang tiles uses replaces the number of
tiles.
-/

@[expose] public section

namespace Tiling

open Complexity

/-- `P = NP`: every language in NP is in P. -/
def PEqualsNP : Prop := ∀ L : Language, InNP L → InP L

/-- The set of Wang tiles `T` uses exactly `k` colors. -/
def UsesColors (T : List WangTile) (k : Nat) : Prop :=
  ∃ cs : List Nat, cs.Nodup ∧ cs.length = k ∧ ∀ c, c ∈ cs ↔ ∃ t ∈ T, ∃ d : Side, t.color d = c

/-- `k` is least possible for the number of rectangles: some set of `k` rectangles gives an
NP-complete tiling problem, and every set of fewer rectangles gives a problem that is in P and
not NP-complete. -/
def LeastRectangles (k : Nat) : Prop :=
  (∃ sizes : List (Nat × Nat), sizes.Nodup ∧ sizes.length = k ∧
      (∀ s ∈ sizes, 0 < s.1 ∧ 0 < s.2) ∧ NPComplete (RectTiling sizes)) ∧
    ∀ sizes : List (Nat × Nat), sizes.length < k →
      InP (RectTiling sizes) ∧ ¬ NPComplete (RectTiling sizes)

/-- `k` is least possible for the number of Wang tiles. -/
def LeastWangTiles (k : Nat) : Prop :=
  (∃ T : List WangTile, T.Nodup ∧ T.length = k ∧ NPComplete (WangTiling T)) ∧
    ∀ T : List WangTile, T.length < k → InP (WangTiling T) ∧ ¬ NPComplete (WangTiling T)

/-- `k` is least possible for the number of colors of Wang tiles. -/
def LeastColors (k : Nat) : Prop :=
  (∃ T : List WangTile, UsesColors T k ∧ NPComplete (WangTiling T)) ∧
    ∀ (T : List WangTile) (j : Nat), UsesColors T j → j < k →
      InP (WangTiling T) ∧ ¬ NPComplete (WangTiling T)

end Tiling
