module

public import Init
import Lean.Elab.Tactic.Omega

/-!
# Operations on the word of a bundle of wires

In a tiling by the five Wang tiles, a bit travels along every wire, and every row acts on the
word of bits of its wires. This file defines the operations on words that the rows of a board
carry out, their runs, and the three patches that produce new stored bits.

The elementary operations are: a switch at a `0` or at a `1`, which keeps the word up to some
letter of that value, the pivot, and complements all letters to the right of it; the end of
wires at the left or at the right end of the word, with prescribed colors; and the start of
new wires at the right or at the left end.
-/

@[expose] public section

namespace Tiling

/-- An elementary operation on a word. -/
inductive Op where
  | sw (b : Bool)
  | endL (p : List Bool)
  | endR (q : Bool)
  | newR (p : List Bool)
  | newL (p : List Bool)

/-- `Sw b x x'`: the word `x'` arises from `x` by a switch at a `b`. Some letter `b` of `x`, the
pivot, is kept together with all letters to its left, and all letters to its right are
complemented. -/
def Sw (b : Bool) (x x' : List Bool) : Prop :=
  ∃ pre post, x = pre ++ b :: post ∧ x' = pre ++ b :: post.map not

/-- The effect of an elementary operation on a word. -/
def Op.Rel : Op → List Bool → List Bool → Prop
  | .sw b, x, x' => Sw b x x'
  | .endL p, x, x' => x = p ++ x'
  | .endR q, x, x' => x = x' ++ [q]
  | .newR p, x, x' => x' = x ++ p
  | .newL p, x, x' => x' = p ++ x

/-- A word run of a list of elementary operations. -/
inductive ORun : List Op → List Bool → List Bool → Prop where
  | nil (x : List Bool) : ORun [] x x
  | cons {o : Op} {os : List Op} {x y z : List Bool} (first : o.Rel x y) (rest : ORun os y z) :
      ORun (o :: os) x z

/-! ## Enumeration of runs -/

/-- All results of a switch at a `b`. -/
def swAll (b : Bool) : List Bool → List (List Bool)
  | [] => []
  | c :: x => (if c = b then [c :: x.map not] else []) ++ (swAll b x).map (c :: ·)

theorem mem_swAll (b : Bool) (x x' : List Bool) : x' ∈ swAll b x ↔ Sw b x x' := by
  induction x generalizing x' with
  | nil =>
    simp only [swAll, List.not_mem_nil, false_iff]
    rintro ⟨pre, post, h, _⟩
    cases pre <;> simp at h
  | cons c x ih =>
    simp only [swAll, List.mem_append, List.mem_map]
    constructor
    · rintro (h | ⟨y, hy, rfl⟩)
      · by_cases hc : c = b
        · rw [ite_eq_left hc, List.mem_singleton] at h
          subst hc
          exact ⟨[], x, rfl, h⟩
        · rw [ite_eq_right hc] at h
          simp at h
      · obtain ⟨pre, post, h1, h2⟩ := (ih y).mp hy
        exact ⟨c :: pre, post, by rw [h1]; rfl, by rw [h2]; rfl⟩
    · rintro ⟨pre, post, h1, h2⟩
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        left
        rw [ite_eq_left rfl, List.mem_singleton]
        exact h2
      | cons p pre =>
        simp only [List.cons_append, List.cons.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        right
        exact ⟨pre ++ b :: post.map not, (ih _).mpr ⟨pre, post, rfl, rfl⟩, h2.symm⟩

/-- Remove the prefix `p` from a word, if the word begins with it. -/
def stripL : List Bool → List Bool → Option (List Bool)
  | [], x => some x
  | _ :: _, [] => none
  | a :: p, c :: x => if a = c then stripL p x else none

theorem stripL_eq_some (p x x' : List Bool) : stripL p x = some x' ↔ x = p ++ x' := by
  induction p generalizing x with
  | nil => simp [stripL, eq_comm]
  | cons a p ih =>
    cases x with
    | nil => simp [stripL]
    | cons c x =>
      simp only [stripL, List.cons_append, List.cons.injEq]
      by_cases h : a = c
      · rw [ite_eq_left h, ih]
        constructor
        · intro hx; exact ⟨h.symm, hx⟩
        · intro hx; exact hx.2
      · rw [ite_eq_right h]
        constructor
        · intro hx; exact absurd hx (by simp)
        · intro hx; exact absurd hx.1.symm h

/-- All results of an elementary operation. -/
def Op.succ : Op → List Bool → List (List Bool)
  | .sw b, x => swAll b x
  | .endL p, x => (stripL p x).toList
  | .endR q, x => if x.getLast? = some q then [x.dropLast] else []
  | .newR p, x => [x ++ p]
  | .newL p, x => [p ++ x]

theorem Op.mem_succ (o : Op) (x x' : List Bool) : x' ∈ o.succ x ↔ o.Rel x x' := by
  cases o with
  | sw b => exact mem_swAll b x x'
  | endL p =>
    simp only [Op.succ, Op.Rel, Option.mem_toList]
    rw [← stripL_eq_some]
  | endR q =>
    simp only [Op.succ, Op.Rel]
    constructor
    · intro h
      by_cases hq : x.getLast? = some q
      · rw [ite_eq_left hq, List.mem_singleton] at h
        obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hq
        rw [h, List.dropLast_concat]
      · rw [ite_eq_right hq] at h
        simp at h
    · intro h
      rw [h]
      simp
  | newR p => simp [Op.succ, Op.Rel]
  | newL p => simp [Op.succ, Op.Rel]

/-- The words that the runs of a list of operations reach from the words of a list. -/
def reach : List Op → List (List Bool) → List (List Bool)
  | [], xs => xs
  | o :: os, xs => reach os (xs.flatMap o.succ)

theorem mem_reach (os : List Op) (xs : List (List Bool)) (t : List Bool) :
    t ∈ reach os xs ↔ ∃ x, x ∈ xs ∧ ORun os x t := by
  induction os generalizing xs with
  | nil =>
    simp only [reach]
    constructor
    · intro h; exact ⟨t, h, .nil t⟩
    · rintro ⟨x, hx, hr⟩
      cases hr
      exact hx
  | cons o os ih =>
    simp only [reach, ih, List.mem_flatMap]
    constructor
    · rintro ⟨y, ⟨x, hx, hy⟩, hr⟩
      exact ⟨x, hx, .cons ((o.mem_succ x y).mp hy) hr⟩
    · rintro ⟨x, hx, hr⟩
      cases hr with
      | cons first rest => exact ⟨_, ⟨x, hx, (o.mem_succ x _).mpr first⟩, rest⟩

/-! ## Operations with patches -/

/-- An operation of a board: an elementary operation; a join, which appends four wires with
the bit `0` and an output of a patch, a list of elementary operations applied to the empty
word; or a cut, which requires the word to begin with a word `t` of length `n` followed by
four letters `0`, removes both, and requires that the list `τ` has a run from `t` to the empty
word. -/
inductive GOp where
  | elem (o : Op)
  | join (C : List Op)
  | cut (τ : List Op) (n : Nat)

/-- The effect of an operation of a board on a word. -/
def GOp.Rel : GOp → List Bool → List Bool → Prop
  | .elem o, x, x' => o.Rel x x'
  | .join C, x, x' => ∃ t, ORun C [] t ∧ x' = x ++ ([false, false, false, false] ++ t)
  | .cut τ n, x, x' =>
      ∃ t, t.length = n ∧ ORun τ t [] ∧ x = t ++ ([false, false, false, false] ++ x')

/-- A word run of a list of operations of a board. -/
inductive GRun : List GOp → List Bool → List Bool → Prop where
  | nil (x : List Bool) : GRun [] x x
  | cons {o : GOp} {os : List GOp} {x y z : List Bool} (first : o.Rel x y)
      (rest : GRun os y z) : GRun (o :: os) x z

theorem GRun.append {os os' : List GOp} {x y z : List Bool} (h : GRun os x y)
    (h' : GRun os' y z) : GRun (os ++ os') x z := by
  induction h with
  | nil => exact h'
  | cons first _ ih => exact .cons first (ih h')

theorem grun_append_iff (os os' : List GOp) (x z : List Bool) :
    GRun (os ++ os') x z ↔ ∃ y, GRun os x y ∧ GRun os' y z := by
  constructor
  · intro h
    induction os generalizing x with
    | nil => exact ⟨x, .nil x, h⟩
    | cons o os ih =>
      cases h with
      | cons first rest =>
        obtain ⟨y, h1, h2⟩ := ih _ rest
        exact ⟨y, .cons first h1, h2⟩
  · rintro ⟨y, h1, h2⟩
    exact h1.append h2

/-! ## The three patches -/

/-- The letters of a patch: `0`, `1`, `R`, `Q` start a wire at the right end with the bit
`0`, `1`, `0`, `1`; `L`, `M` start a wire at the left end with the bit `0`, `1`; `l`, `m` end
the leftmost wire with the color `0`, `1`; `r`, `q` end the rightmost wire with the color `0`,
`1`; `S` is a switch at a `0`, and `T` a switch at a `1`. -/
def Op.ofChar : Char → Op
  | '0' => .newR [false]
  | 'R' => .newR [false]
  | '1' => .newR [true]
  | 'Q' => .newR [true]
  | 'L' => .newL [false]
  | 'M' => .newL [true]
  | 'l' => .endL [false]
  | 'm' => .endL [true]
  | 'r' => .endR false
  | 'q' => .endR true
  | 'S' => .sw false
  | _ => .sw true

/-- The patch that produces a stored bit of free value. -/
def sourcePatch : List Op := "010010SlSTSTSLSllLMrMTSrqQTmlL".toList.map Op.ofChar

/-- The patch whose outputs of least cost move a stored bit. -/
def movePatch : List Op := "0100SlQMSLSlqMMTmqMLSlqrQLMTmrMLSlrqL".toList.map Op.ofChar

/-- The patch whose outputs of least cost copy a stored bit. -/
def copyPatch : List Op :=
  "1011TmLTMLMLSrlQQTTSTqrrRRQQQMTrmlTMTmlMLMLSlrqTRSMQTmTllL".toList.map Op.ofChar

end Tiling
