module

public import Tiling.Rewriting.Defs
import Lean.Elab.Tactic.Omega

/-!
# Basic facts about runs of rewriting programs

Inversion lemmas for the rules, runs of concatenated programs, and the effect of a block of
rotations.
-/

@[expose] public section

namespace Tiling

theorem rule_append_iff (s t : List Bool) :
    Rule .append s t ↔ ∃ x, t = s ++ [x] := by
  constructor
  · intro h; cases h; exact ⟨_, rfl⟩
  · rintro ⟨x, rfl⟩; exact .append s x

theorem rule_rotate_iff (s t : List Bool) :
    Rule .rotate s t ↔ ∃ x r, s = x :: r ∧ t = r ++ [x] := by
  constructor
  · intro h; cases h; exact ⟨_, _, rfl, rfl⟩
  · rintro ⟨x, r, rfl, rfl⟩; exact .rotate x r

theorem rule_duplicate_iff (s t : List Bool) :
    Rule .duplicate s t ↔ ∃ x r, s = x :: r ∧ t = r ++ [x, x] := by
  constructor
  · intro h; cases h; exact ⟨_, _, rfl, rfl⟩
  · rintro ⟨x, r, rfl, rfl⟩; exact .duplicate x r

theorem rule_matchTwo_iff (b : Bool) (s t : List Bool) :
    Rule (.matchDelete false b) s t ↔ ∃ g₁ g₂, s = g₁ :: g₂ :: t ∧ (g₁ = b ∨ g₂ = b) := by
  constructor
  · intro h; cases h; exact ⟨_, _, rfl, by assumption⟩
  · rintro ⟨g₁, g₂, rfl, h⟩; exact .matchTwo b g₁ g₂ t h

theorem rule_matchThree_iff (b : Bool) (s t : List Bool) :
    Rule (.matchDelete true b) s t ↔
      ∃ g₁ g₂ g₃, s = g₁ :: g₂ :: g₃ :: t ∧ (g₁ = b ∨ g₂ = b ∨ g₃ = b) := by
  constructor
  · intro h; cases h; exact ⟨_, _, _, rfl, by assumption⟩
  · rintro ⟨g₁, g₂, g₃, rfl, h⟩; exact .matchThree b g₁ g₂ g₃ t h

theorem runs_nil_iff (s t : List Bool) : Runs [] s t ↔ s = t := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil s

theorem runs_cons_iff (σ : Step) (P : List Step) (s t : List Bool) :
    Runs (σ :: P) s t ↔ ∃ u, Rule σ s u ∧ Runs P u t := by
  constructor
  · intro h; cases h with | cons h1 h2 => exact ⟨_, h1, h2⟩
  · rintro ⟨u, h1, h2⟩; exact .cons h1 h2

theorem runs_append_iff (P Q : List Step) (s t : List Bool) :
    Runs (P ++ Q) s t ↔ ∃ u, Runs P s u ∧ Runs Q u t := by
  induction P generalizing s with
  | nil =>
    simp only [List.nil_append, runs_nil_iff]
    constructor
    · intro h; exact ⟨s, rfl, h⟩
    · rintro ⟨u, rfl, h⟩; exact h
  | cons σ P ih =>
    simp only [List.cons_append, runs_cons_iff, ih]
    constructor
    · rintro ⟨u, h1, v, h2, h3⟩; exact ⟨v, ⟨u, h1, h2⟩, h3⟩
    · rintro ⟨v, ⟨u, h1, h2⟩, h3⟩; exact ⟨u, h1, v, h2, h3⟩

theorem runs_singleton_iff (σ : Step) (s t : List Bool) :
    Runs [σ] s t ↔ Rule σ s t := by
  rw [runs_cons_iff]
  constructor
  · rintro ⟨u, h1, h2⟩; rw [runs_nil_iff] at h2; exact h2 ▸ h1
  · intro h; exact ⟨t, h, .nil t⟩

/-- A block of `k` rotations moves the first `k` letters to the right end. -/
theorem runs_rotations (u v t : List Bool) :
    Runs (List.replicate u.length .rotate) (u ++ v) t ↔ t = v ++ u := by
  induction u generalizing v with
  | nil => simp [runs_nil_iff, eq_comm]
  | cons x u ih =>
    simp only [List.length_cons, List.replicate_succ, List.cons_append, runs_cons_iff,
      rule_rotate_iff]
    constructor
    · rintro ⟨w, ⟨y, r, hs, rfl⟩, h⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj hs
      rw [List.append_assoc, ih] at h
      simpa using h
    · rintro rfl
      refine ⟨u ++ v ++ [x], ⟨x, u ++ v, rfl, rfl⟩, ?_⟩
      rw [List.append_assoc, ih]
      simp

theorem runs_rotations' (k : Nat) (u v t : List Bool) (hk : u.length = k) :
    Runs (List.replicate k .rotate) (u ++ v) t ↔ t = v ++ u := by
  subst hk; exact runs_rotations u v t

end Tiling
