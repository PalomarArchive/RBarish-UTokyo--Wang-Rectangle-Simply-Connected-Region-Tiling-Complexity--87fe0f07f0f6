module

import Lean.Elab.Tactic.Omega

/-!
# Systems of constraints closed under maxima: the largest solution by propagating bounds

A system of constraints on variables with values in a domain `[0, D]` of natural numbers is
built from four kinds of constraints (`Con`): differences `x ≤ y + k`, parities of single
variables, `x ≤ max y z`, and steps `a ≤ b ≤ a + 1` in which `b = a + 1` is allowed only for a
given parity of `a`. Each kind is closed under maxima: the maximum of two solutions, taken
variable by variable, is a solution. Such a system is decided by propagating upper bounds.

A fact `(x, w)` says that every solution has `x < w`. The facts are closed under one step of
derivation (`Derive`): the start facts `(x, D + 1)`, the upward closure, and one rule for each
kind of constraint (`RuleStep`). For example, `x ≤ y + k` turns the fact `(y, w)` into the fact
`(x, w + k)`, and `x ≤ max y z` turns the facts `(y, w)` and `(z, w)` into the fact `(x, w)`.

* **Soundness** (`ruleStep_sound`, `derive_sound`): a solution respects every derived fact.
* **The largest solution** (`exists_solution`): if a set of facts is closed under derivation
  and contains no fact `(x, 0)` for a variable `x` of the system, then the values
  `(least w with the fact (x, w)) - 1` form a solution.

Hence the system has a solution in `[0, D]` exactly if the least closed set of facts has no
fact `(x, 0)`.
-/

@[expose] public section

namespace Tiling.Wang4

/-- The parity of a natural number as a Boolean: `true` for odd numbers. -/
def oddB (k : Nat) : Bool := decide (k % 2 = 1)

/-- A constraint on variables of type `V` whose values are natural numbers. -/
inductive Con (V : Type) where
  /-- `x ≤ y + k`. -/
  | diff (x y : V) (k : Int)
  /-- `x` is odd exactly if `b`. -/
  | par (x : V) (b : Bool)
  /-- `x ≤ max y z`. -/
  | maxle (x y z : V)
  /-- `a ≤ b ≤ a + 1`, and `b = a + 1` only if the parity of `a` is `q`. -/
  | step (a b : V) (q : Bool)

namespace Con

variable {V : Type}

/-- An assignment satisfies a constraint. -/
def Holds (g : V → Nat) : Con V → Prop
  | .diff x y k => (g x : Int) ≤ (g y : Int) + k
  | .par x b => oddB (g x) = b
  | .maxle x y z => g x ≤ g y ∨ g x ≤ g z
  | .step a b q => g a ≤ g b ∧ g b ≤ g a + 1 ∧ (g b = g a + 1 → oddB (g a) = q)

/-- The variable `v` occurs in the constraint. -/
def Mem (v : V) : Con V → Prop
  | .diff x y _ => v = x ∨ v = y
  | .par x _ => v = x
  | .maxle x y z => v = x ∨ v = y ∨ v = z
  | .step a b _ => v = a ∨ v = b

end Con

/-- One rule of a constraint of the system `C` derives the fact `(x, w)` from the facts `A`. -/
def RuleStep {V : Type} (C : Con V → Prop) (A : V → Nat → Prop) (x : V) (w : Nat) : Prop :=
  (∃ y k w₀, C (.diff x y k) ∧ A y w₀ ∧ (w₀ : Int) + k ≤ w) ∨
  (∃ b, C (.par x b) ∧ A x (w + 1) ∧ oddB w ≠ b) ∨
  (∃ y z, C (.maxle x y z) ∧ A y w ∧ A z w) ∨
  (∃ b q, C (.step x b q) ∧ A b w) ∨
  (∃ a q w₀, C (.step a x q) ∧ A a w₀ ∧ w₀ + 1 ≤ w) ∨
  (∃ a q, C (.step a x q) ∧ A a w ∧ oddB (w - 1) ≠ q)

/-- One step of the propagation of upper bounds in the domain `[0, D]`: the start facts
`(x, D + 1)`, the upward closure, and the rules of the constraints. -/
def Derive {V : Type} (C : Con V → Prop) (D : Nat) (A : V → Nat → Prop) (x : V) (w : Nat) :
    Prop :=
  w = D + 1 ∨ (∃ w₀, w₀ ≤ w ∧ A x w₀) ∨ RuleStep C A x w

section

variable {V : Type} {C : Con V → Prop} {A : V → Nat → Prop}

/-- **Soundness of the rules.** If a solution respects the facts `A`, it respects every fact
derived from them by a rule. -/
theorem ruleStep_sound {g : V → Nat} (hg : ∀ c, C c → c.Holds g)
    (hA : ∀ y w, A y w → g y < w) {x : V} {w : Nat} (h : RuleStep C A x w) : g x < w := by
  rcases h with ⟨y, k, w₀, hc, hy, hk⟩ | ⟨b, hc, hx, hb⟩ | ⟨y, z, hc, hy, hz⟩ |
    ⟨b, q, hc, hb⟩ | ⟨a, q, w₀, hc, ha, hw⟩ | ⟨a, q, hc, ha, hq⟩
  · have h1 : (g x : Int) ≤ (g y : Int) + k := hg _ hc
    have h2 := hA _ _ hy
    omega
  · have h1 : oddB (g x) = b := hg _ hc
    have h2 := hA _ _ hx
    have h3 : g x ≠ w := by
      intro he
      rw [he] at h1
      exact hb h1
    omega
  · have h1 : g x ≤ g y ∨ g x ≤ g z := hg _ hc
    have := hA _ _ hy
    have := hA _ _ hz
    omega
  · have h1 : g x ≤ g b ∧ g b ≤ g x + 1 ∧ (g b = g x + 1 → oddB (g x) = q) := hg _ hc
    have := hA _ _ hb
    omega
  · have h1 : g a ≤ g x ∧ g x ≤ g a + 1 ∧ (g x = g a + 1 → oddB (g a) = q) := hg _ hc
    have := hA _ _ ha
    omega
  · have h1 : g a ≤ g x ∧ g x ≤ g a + 1 ∧ (g x = g a + 1 → oddB (g a) = q) := hg _ hc
    have h2 := hA _ _ ha
    obtain ⟨h3, h4, h5⟩ := h1
    by_cases he : g x = g a + 1
    · have h6 := h5 he
      have h7 : g a ≠ w - 1 := by
        intro he'
        rw [he'] at h6
        exact hq h6
      omega
    · omega

/-- **Soundness of the propagation.** A solution with values at most `D` that respects the
facts `A` respects every fact derived from them. -/
theorem derive_sound {D : Nat} {g : V → Nat} (hg : ∀ c, C c → c.Holds g) (hD : ∀ x, g x ≤ D)
    (hA : ∀ y w, A y w → g y < w) {x : V} {w : Nat} (h : Derive C D A x w) : g x < w := by
  rcases h with rfl | ⟨w₀, hle, h⟩ | h
  · have := hD x
    omega
  · have := hA _ _ h
    omega
  · exact ruleStep_sound hg hA h

/-- A property of numbers that fails at `0` and holds at `D + 1` changes at some `m ≤ D`. -/
theorem exists_change (P : Nat → Prop) (D : Nat) (h0 : ¬ P 0) (hD : P (D + 1)) :
    ∃ m, m ≤ D ∧ P (m + 1) ∧ ¬ P m := by
  induction D with
  | zero => exact ⟨0, Nat.le_refl _, hD, h0⟩
  | succ D ih =>
    by_cases h : P (D + 1)
    · obtain ⟨m, hm, h1, h2⟩ := ih h
      exact ⟨m, by omega, h1, h2⟩
    · exact ⟨D + 1, Nat.le_refl _, hD, h⟩

/-- **The largest solution.** Let the set of facts `A` be closed under derivation at the
variables of the system (`Var`), and let it contain no fact `(x, 0)` for these variables. Then
the system has a solution with values at most `D`: the value of `x` is the least `w` with the
fact `(x, w)`, minus one. -/
theorem exists_solution {D : Nat} (Var : V → Prop) (hvar : ∀ c, C c → ∀ v, c.Mem v → Var v)
    (hcl : ∀ x w, Var x → w ≤ D + 1 → Derive C D A x w → A x w)
    (h0 : ∀ x, Var x → ¬ A x 0) :
    ∃ g : V → Nat, (∀ x, g x ≤ D) ∧ ∀ c, C c → c.Holds g := by
  have hex : ∀ x, ∃ m, m ≤ D ∧ (Var x → A x (m + 1) ∧ ¬ A x m) := by
    intro x
    by_cases hx : Var x
    · obtain ⟨m, hm, h1, h2⟩ := exists_change (A x) D (h0 x hx)
        (hcl x (D + 1) hx (Nat.le_refl _) (Or.inl rfl))
      exact ⟨m, hm, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, Nat.zero_le _, fun h => absurd h hx⟩
  obtain ⟨g, hg⟩ : ∃ g : V → Nat, ∀ x, g x ≤ D ∧ (Var x → A x (g x + 1) ∧ ¬ A x (g x)) :=
    ⟨fun x => Classical.choose (hex x), fun x => Classical.choose_spec (hex x)⟩
  have hup : ∀ x w w', Var x → A x w → w ≤ w' → w' ≤ D + 1 → A x w' :=
    fun x w w' hx h hle hw' => hcl x w' hx hw' (Or.inr (Or.inl ⟨w, hle, h⟩))
  have hchar : ∀ x w, Var x → w ≤ D + 1 → (A x w ↔ g x + 1 ≤ w) := by
    intro x w hx hw
    constructor
    · intro h
      refine Classical.byContradiction fun hlt => ?_
      have := hup x w (g x) hx h (by omega) (by have := (hg x).1; omega)
      exact ((hg x).2 hx).2 this
    · intro hle
      exact hup x (g x + 1) w hx ((hg x).2 hx).1 hle hw
  have hrule : ∀ x w, Var x → w ≤ D + 1 → RuleStep C A x w → A x w :=
    fun x w hx hw h => hcl x w hx hw (Or.inr (Or.inr h))
  refine ⟨g, fun x => (hg x).1, fun c hc => ?_⟩
  have hv := hvar c hc
  cases c with
  | diff x y k =>
    have hx : Var x := hv x (Or.inl rfl)
    have hy : Var y := hv y (Or.inr rfl)
    show (g x : Int) ≤ (g y : Int) + k
    have hgx := (hg x).1
    by_cases hbig : (D : Int) + 1 < (g y : Int) + 1 + k
    · omega
    · have hA := hrule x ((g y : Int) + 1 + k).toNat hx (by omega)
        (Or.inl ⟨y, k, g y + 1, hc, ((hg y).2 hy).1, by omega⟩)
      have := (hchar x _ hx (by omega)).mp hA
      omega
  | par x b =>
    have hx : Var x := hv x rfl
    show oddB (g x) = b
    refine Classical.byContradiction fun hne => ?_
    have hA := hrule x (g x) hx (by have := (hg x).1; omega)
      (Or.inr (Or.inl ⟨b, hc, ((hg x).2 hx).1, hne⟩))
    exact ((hg x).2 hx).2 hA
  | maxle x y z =>
    have hx : Var x := hv x (Or.inl rfl)
    have hy : Var y := hv y (Or.inr (Or.inl rfl))
    have hz : Var z := hv z (Or.inr (Or.inr rfl))
    show g x ≤ g y ∨ g x ≤ g z
    have hgy := (hg y).1
    have hgz := (hg z).1
    have h1 := (hchar y (max (g y) (g z) + 1) hy (by omega)).mpr (by omega)
    have h2 := (hchar z (max (g y) (g z) + 1) hz (by omega)).mpr (by omega)
    have hA := hrule x _ hx (by omega) (Or.inr (Or.inr (Or.inl ⟨y, z, hc, h1, h2⟩)))
    have := (hchar x _ hx (by omega)).mp hA
    omega
  | step a b q =>
    have ha : Var a := hv a (Or.inl rfl)
    have hb : Var b := hv b (Or.inr rfl)
    show g a ≤ g b ∧ g b ≤ g a + 1 ∧ (g b = g a + 1 → oddB (g a) = q)
    have hga := (hg a).1
    have hgb := (hg b).1
    refine ⟨?_, ?_, ?_⟩
    · have hA := hrule a (g b + 1) ha (by omega)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, q, hc, ((hg b).2 hb).1⟩))))
      have := (hchar a _ ha (by omega)).mp hA
      omega
    · by_cases hbig : D + 1 < g a + 2
      · omega
      · have hA := hrule b (g a + 2) hb (by omega)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, q, g a + 1, hc, ((hg a).2 ha).1,
            by omega⟩)))))
        have := (hchar b _ hb (by omega)).mp hA
        omega
    · intro he
      refine Classical.byContradiction fun hne => ?_
      have hne' : oddB (g a + 1 - 1) ≠ q := by
        rw [Nat.add_sub_cancel]
        exact hne
      have hA := hrule b (g a + 1) hb (by omega)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, q, hc, ((hg a).2 ha).1, hne'⟩)))))
      have := (hchar b _ hb (by omega)).mp hA
      omega

end

end Tiling.Wang4
