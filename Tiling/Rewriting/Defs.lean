module

public import Complexity.Classes

/-!
# Prefix-to-suffix rewriting programs

A program is a list of steps that edit a binary string at its two ends. The steps are carried
out once each, in order, starting with the empty string; the only free choices are the bits
added by the append steps. The program is feasible when all steps can be carried out and
exactly one bit remains.
-/

@[expose] public section

namespace Tiling

/-- A step of a prefix-to-suffix rewriting program. In the rules below, `s` stands for the
rest of the string and `x` for either bit.

* `append`: `s → s0` or `s → s1`; a bit of free value is added at the right end.
* `rotate`: `xs → sx`; the leftmost bit moves to the right end.
* `duplicate`: `xs → sxx`; the leftmost bit moves to the right end, twice.
* `matchDelete long bit`: `gs → s` for a prefix `g` of length 2 (`long = false`) or 3
  (`long = true`) in which at least one letter equals `bit`; the prefix is deleted. -/
inductive Step where
  | append
  | rotate
  | duplicate
  | matchDelete (long : Bool) (bit : Bool)

/-- `Rule σ s t`: the step `σ` can turn the string `s` into the string `t`. -/
inductive Rule : Step → List Bool → List Bool → Prop where
  | append (s : List Bool) (x : Bool) : Rule .append s (s ++ [x])
  | rotate (x : Bool) (s : List Bool) : Rule .rotate (x :: s) (s ++ [x])
  | duplicate (x : Bool) (s : List Bool) : Rule .duplicate (x :: s) (s ++ [x, x])
  | matchTwo (b g₁ g₂ : Bool) (s : List Bool) (h : g₁ = b ∨ g₂ = b) :
      Rule (.matchDelete false b) (g₁ :: g₂ :: s) s
  | matchThree (b g₁ g₂ g₃ : Bool) (s : List Bool) (h : g₁ = b ∨ g₂ = b ∨ g₃ = b) :
      Rule (.matchDelete true b) (g₁ :: g₂ :: g₃ :: s) s

/-- `Runs P s t`: the steps of the program `P` can be carried out once each, in order,
starting with the string `s` and ending with the string `t`. -/
inductive Runs : List Step → List Bool → List Bool → Prop where
  | nil (s : List Bool) : Runs [] s s
  | cons {σ : Step} {P : List Step} {s u t : List Bool}
      (first : Rule σ s u) (rest : Runs P u t) : Runs (σ :: P) s t

/-- A program is feasible: starting with the empty string, all its steps can be carried out,
and the last string has length exactly one. -/
def Feasible (P : List Step) : Prop :=
  ∃ x : Bool, Runs P [] [x]

/-- The three-bit code of a step. -/
def Step.code : Step → List Bool
  | .append => [false, false, false]
  | .rotate => [false, false, true]
  | .duplicate => [false, true, false]
  | .matchDelete long bit => [true, long, bit]

/-- The code of a program: the codes of its steps, one after the other. -/
def encodeProgram (P : List Step) : List Bool :=
  P.flatMap Step.code

/-- The feasibility problem of prefix-to-suffix rewriting programs: the words `encodeProgram P`
with `P` feasible (no other word belongs to the language). -/
def RewritingFeasibility (input : List Bool) : Prop :=
  ∃ P, encodeProgram P = input ∧ Feasible P

end Tiling
