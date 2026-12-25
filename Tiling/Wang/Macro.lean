module

public import Tiling.Wang.Converse
public import Tiling.Rewriting.Basic
import Lean.Elab.Tactic.Omega

/-!
# From rewriting programs to programs on blocks

A prefix-to-suffix rewriting program becomes a program on blocks step by step. Only the
duplicating step needs more than one step: the pair that it leaves at the right end is moved
to the left end by rotations and is taken apart there, and a full turn of rotations follows,
which changes nothing and makes the number of rotations of the step even. The lengths of the
strings do not depend on the run, so the translation is static.

The file shows that the program on blocks has the runs of the rewriting program, and that
the operations of the translated program have a word run from the single wire `0` to the
single wire `0` exactly if the rewriting program is feasible.
-/

@[expose] public section

namespace Tiling

/-- The length of the string after a step, for a string of length `L`. -/
def Step.slen : Step → Nat → Nat
  | .append, L => L + 1
  | .rotate, L => L
  | .duplicate, L => L + 1
  | .matchDelete long _, L => L - (if long then 3 else 2)

/-- The step can be carried out on strings of length `L`. -/
def Step.sfits : Step → Nat → Bool
  | .append, _ => true
  | .rotate, L => decide (1 ≤ L)
  | .duplicate, L => decide (1 ≤ L)
  | .matchDelete long _, L => decide ((if long then 3 else 2) ≤ L)

/-- The steps on blocks for a step on strings of length `L`. -/
def macroStep (L : Nat) : Step → List MStep
  | .append => [.app]
  | .rotate => [.rot]
  | .duplicate =>
      .dup :: (List.replicate (L - 1) .rot ++ (.rot2 :: List.replicate (L + 1) .rot))
  | .matchDelete long b => [.mat long b]

/-- The program on blocks of a rewriting program that starts with strings of length `L`. -/
def macroProg : Nat → List Step → List MStep
  | _, [] => []
  | L, σ :: P => macroStep L σ ++ macroProg (σ.slen L) P

/-- All steps of a program can be carried out, as far as the lengths are concerned. -/
def pfits : Nat → List Step → Bool
  | _, [] => true
  | L, σ :: P => σ.sfits L && pfits (σ.slen L) P

/-- The length of the string after a program. -/
def plen : Nat → List Step → Nat
  | L, [] => L
  | L, σ :: P => plen (σ.slen L) P

/-! ## Runs on items -/

theorem iruns_nil_iff (s t : List Item) : IRuns [] s t ↔ s = t := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil s

theorem iruns_cons_iff (σ : MStep) (P : List MStep) (s t : List Item) :
    IRuns (σ :: P) s t ↔ ∃ u, IRule σ s u ∧ IRuns P u t := by
  constructor
  · intro h; cases h with | cons h1 h2 => exact ⟨_, h1, h2⟩
  · rintro ⟨u, h1, h2⟩; exact .cons h1 h2

theorem iruns_append_iff (P Q : List MStep) (s t : List Item) :
    IRuns (P ++ Q) s t ↔ ∃ u, IRuns P s u ∧ IRuns Q u t := by
  induction P generalizing s with
  | nil =>
    simp only [List.nil_append, iruns_nil_iff]
    constructor
    · intro h; exact ⟨s, rfl, h⟩
    · rintro ⟨u, rfl, h⟩; exact h
  | cons σ P ih =>
    simp only [List.cons_append, iruns_cons_iff, ih]
    constructor
    · rintro ⟨u, h1, v, h2, h3⟩; exact ⟨v, ⟨u, h1, h2⟩, h3⟩
    · rintro ⟨v, ⟨u, h1, h2⟩, h3⟩; exact ⟨u, h1, v, h2, h3⟩

theorem iruns_singleton_iff (σ : MStep) (s t : List Item) : IRuns [σ] s t ↔ IRule σ s t := by
  rw [iruns_cons_iff]
  constructor
  · rintro ⟨u, h1, h2⟩; rw [iruns_nil_iff] at h2; exact h2 ▸ h1
  · intro h; exact ⟨t, h, .nil t⟩

theorem irule_app_iff (s t : List Item) : IRule .app s t ↔ ∃ x, t = s ++ [.one x] := by
  constructor
  · intro h; cases h; exact ⟨_, rfl⟩
  · rintro ⟨x, rfl⟩; exact .app s x

theorem irule_rot_iff (s t : List Item) :
    IRule .rot s t ↔ ∃ x r, s = .one x :: r ∧ t = r ++ [.one x] := by
  constructor
  · intro h; cases h; exact ⟨_, _, rfl, rfl⟩
  · rintro ⟨x, r, rfl, rfl⟩; exact .rot x r

theorem irule_rot2_iff (s t : List Item) :
    IRule .rot2 s t ↔ ∃ x r, s = .two x :: r ∧ t = r ++ [.one x, .one x] := by
  constructor
  · intro h; cases h; exact ⟨_, _, rfl, rfl⟩
  · rintro ⟨x, r, rfl, rfl⟩; exact .rot2 x r

theorem irule_dup_iff (s t : List Item) :
    IRule .dup s t ↔ ∃ x r, s = .one x :: r ∧ t = r ++ [.two x] := by
  constructor
  · intro h; cases h; exact ⟨_, _, rfl, rfl⟩
  · rintro ⟨x, r, rfl, rfl⟩; exact .dup x r

theorem irule_matTwo_iff (b : Bool) (s t : List Item) :
    IRule (.mat false b) s t ↔ ∃ g₁ g₂, s = .one g₁ :: .one g₂ :: t ∧ (g₁ = b ∨ g₂ = b) := by
  constructor
  · intro h; cases h; exact ⟨_, _, rfl, by assumption⟩
  · rintro ⟨g₁, g₂, rfl, h⟩; exact .matTwo b g₁ g₂ t h

theorem irule_matThree_iff (b : Bool) (s t : List Item) :
    IRule (.mat true b) s t ↔
      ∃ g₁ g₂ g₃, s = .one g₁ :: .one g₂ :: .one g₃ :: t ∧ (g₁ = b ∨ g₂ = b ∨ g₃ = b) := by
  constructor
  · intro h; cases h; exact ⟨_, _, _, rfl, by assumption⟩
  · rintro ⟨g₁, g₂, g₃, rfl, h⟩; exact .matThree b g₁ g₂ g₃ t h

/-- The stored bits of a string. -/
def ones (s : List Bool) : List Item := s.map Item.one

theorem ones_append (a b : List Bool) : ones (a ++ b) = ones a ++ ones b := by simp [ones]

theorem ones_cons (x : Bool) (s : List Bool) : ones (x :: s) = .one x :: ones s := rfl

theorem ones_inj {a b : List Bool} (h : ones a = ones b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y b => simp [ones] at h
  | cons x a ih =>
    cases b with
    | nil => simp [ones] at h
    | cons y b =>
      simp only [ones, List.map_cons, List.cons.injEq, Item.one.injEq] at h
      rw [h.1, ih h.2]

theorem ones_eq_cons {s : List Bool} {x : Bool} {r : List Item} (h : ones s = .one x :: r) :
    ∃ s', s = x :: s' ∧ r = ones s' := by
  cases s with
  | nil => simp [ones] at h
  | cons y s' =>
    simp only [ones, List.map_cons, List.cons.injEq, Item.one.injEq] at h
    exact ⟨s', by rw [h.1], h.2.symm⟩

/-- A block of `k` rotations moves the first `k` stored bits to the right end. -/
theorem iruns_rotations (a : List Bool) (b t : List Item) :
    IRuns (List.replicate a.length .rot) (ones a ++ b) t ↔ t = b ++ ones a := by
  induction a generalizing b with
  | nil => simp [iruns_nil_iff, ones, eq_comm]
  | cons x a ih =>
    simp only [List.length_cons, List.replicate_succ, iruns_cons_iff, irule_rot_iff]
    constructor
    · rintro ⟨w, ⟨y, r, hs, rfl⟩, h⟩
      rw [ones_cons, List.cons_append, List.cons.injEq] at hs
      obtain ⟨hy, rfl⟩ := hs
      simp only [Item.one.injEq] at hy
      subst hy
      rw [List.append_assoc, ih] at h
      rw [h, ones_cons]
      simp
    · rintro rfl
      refine ⟨ones a ++ b ++ [.one x], ⟨x, ones a ++ b, rfl, rfl⟩, ?_⟩
      rw [List.append_assoc, ih, ones_cons]
      simp

/-- **The steps on blocks of a step have the runs of the step.** -/
theorem iruns_macroStep (σ : Step) (s : List Bool) (u : List Item) :
    IRuns (macroStep s.length σ) (ones s) u ↔ ∃ t, Rule σ s t ∧ u = ones t := by
  cases σ with
  | append =>
    simp only [macroStep, iruns_singleton_iff, irule_app_iff, rule_append_iff]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨s ++ [x], ⟨x, rfl⟩, by rw [ones_append]; rfl⟩
    · rintro ⟨t, ⟨x, rfl⟩, rfl⟩; exact ⟨x, by rw [ones_append]; rfl⟩
  | rotate =>
    simp only [macroStep, iruns_singleton_iff, irule_rot_iff, rule_rotate_iff]
    constructor
    · rintro ⟨x, r, hs, rfl⟩
      obtain ⟨s', rfl, rfl⟩ := ones_eq_cons hs
      exact ⟨s' ++ [x], ⟨x, s', rfl, rfl⟩, by rw [ones_append]; rfl⟩
    · rintro ⟨t, ⟨x, r, rfl, rfl⟩, rfl⟩
      exact ⟨x, ones r, rfl, by rw [ones_append]; rfl⟩
  | duplicate =>
    have hrw : ∀ v, IRuns (List.replicate (s.length - 1) .rot ++
          (.rot2 :: List.replicate (s.length + 1) .rot)) v u ↔
        ∃ w, IRuns (List.replicate (s.length - 1) .rot) v w ∧
          ∃ w', IRule .rot2 w w' ∧ IRuns (List.replicate (s.length + 1) .rot) w' u := by
      intro v
      rw [iruns_append_iff]
      simp only [iruns_cons_iff]
    show IRuns (.dup :: (List.replicate (s.length - 1) .rot ++
      (.rot2 :: List.replicate (s.length + 1) .rot))) (ones s) u ↔ _
    rw [iruns_cons_iff]
    simp only [hrw, irule_dup_iff, irule_rot2_iff, rule_duplicate_iff]
    constructor
    · rintro ⟨v, ⟨x, r, hs, rfl⟩, w, hrot, w', ⟨y, r', hw, rfl⟩, hcyc⟩
      obtain ⟨s', rfl, rfl⟩ := ones_eq_cons hs
      have hlen : (x :: s').length - 1 = s'.length := by simp
      rw [hlen, iruns_rotations] at hrot
      subst hrot
      simp only [List.cons_append, List.nil_append, List.cons.injEq, Item.two.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      have hcyc' : IRuns (List.replicate (s' ++ [x, x]).length .rot)
          (ones (s' ++ [x, x]) ++ []) u := by
        rw [List.append_nil, ones_append]
        have e : (s' ++ [x, x]).length = (x :: s').length + 1 := by simp
        rw [e]
        exact hcyc
      rw [iruns_rotations] at hcyc'
      exact ⟨s' ++ [x, x], ⟨x, s', rfl, rfl⟩, by rw [hcyc']; rfl⟩
    · rintro ⟨t, ⟨x, r, rfl, rfl⟩, rfl⟩
      have hlen : (x :: r).length - 1 = r.length := by simp
      refine ⟨ones r ++ [.two x], ⟨x, ones r, rfl, rfl⟩, [.two x] ++ ones r, ?_,
        ones r ++ [.one x, .one x], ⟨x, ones r, rfl, rfl⟩, ?_⟩
      · rw [hlen, iruns_rotations]
      · have h := (iruns_rotations (r ++ [x, x]) [] (ones (r ++ [x, x]))).mpr (by simp)
        rw [List.append_nil, ones_append] at h
        have e : (r ++ [x, x]).length = (x :: r).length + 1 := by simp
        rw [e] at h
        rw [ones_append]
        exact h
  | matchDelete long b =>
    cases long with
    | false =>
      simp only [macroStep, iruns_singleton_iff, irule_matTwo_iff, rule_matchTwo_iff]
      constructor
      · rintro ⟨g₁, g₂, hs, hb⟩
        obtain ⟨s', rfl, hr⟩ := ones_eq_cons hs
        obtain ⟨s'', rfl, rfl⟩ := ones_eq_cons hr.symm
        exact ⟨s'', ⟨g₁, g₂, rfl, hb⟩, rfl⟩
      · rintro ⟨t, ⟨g₁, g₂, rfl, hb⟩, rfl⟩
        exact ⟨g₁, g₂, rfl, hb⟩
    | true =>
      simp only [macroStep, iruns_singleton_iff, irule_matThree_iff, rule_matchThree_iff]
      constructor
      · rintro ⟨g₁, g₂, g₃, hs, hb⟩
        obtain ⟨s', rfl, hr⟩ := ones_eq_cons hs
        obtain ⟨s'', rfl, hr'⟩ := ones_eq_cons hr.symm
        obtain ⟨s₃, rfl, rfl⟩ := ones_eq_cons hr'.symm
        exact ⟨s₃, ⟨g₁, g₂, g₃, rfl, hb⟩, rfl⟩
      · rintro ⟨t, ⟨g₁, g₂, g₃, rfl, hb⟩, rfl⟩
        exact ⟨g₁, g₂, g₃, rfl, hb⟩

theorem rule_length {σ : Step} {s t : List Bool} (h : Rule σ s t) :
    t.length = σ.slen s.length := by
  cases h with
  | append s x => simp [Step.slen]
  | rotate x s => simp [Step.slen]
  | duplicate x s => simp [Step.slen]
  | matchTwo b g₁ g₂ s h => simp [Step.slen]
  | matchThree b g₁ g₂ g₃ s h => simp [Step.slen]

/-- **The program on blocks has the runs of the rewriting program.** -/
theorem iruns_macroProg (P : List Step) : ∀ (s : List Bool) (u : List Item),
    IRuns (macroProg s.length P) (ones s) u ↔ ∃ t, Runs P s t ∧ u = ones t := by
  induction P with
  | nil =>
    intro s u
    simp only [macroProg, iruns_nil_iff, runs_nil_iff]
    constructor
    · rintro rfl; exact ⟨s, rfl, rfl⟩
    · rintro ⟨t, rfl, rfl⟩; rfl
  | cons σ P ih =>
    intro s u
    simp only [macroProg, iruns_append_iff, runs_cons_iff, iruns_macroStep]
    constructor
    · rintro ⟨v, ⟨m, hm, rfl⟩, h⟩
      rw [← rule_length hm, ih] at h
      obtain ⟨t, ht, rfl⟩ := h
      exact ⟨t, ⟨m, hm, ht⟩, rfl⟩
    · rintro ⟨t, ⟨m, hm, ht⟩, rfl⟩
      refine ⟨ones m, ⟨m, hm, rfl⟩, ?_⟩
      rw [← rule_length hm, ih]
      exact ⟨t, ht, rfl⟩

/-! ## The kinds of the items -/

theorem SRuns.append {P Q : List MStep} {a b c : List Bool} (h : SRuns P a b)
    (h' : SRuns Q b c) : SRuns (P ++ Q) a c := by
  induction h with
  | nil => exact h'
  | cons first _ ih => exact .cons first (ih h')

theorem sruns_rotations (k : Nat) (b : List Bool) :
    SRuns (List.replicate k .rot) (List.replicate k false ++ b) (b ++ List.replicate k false) := by
  induction k generalizing b with
  | zero => simpa using SRuns.nil b
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ, List.cons_append]
    refine .cons (.rot _) ?_
    simpa [List.append_assoc] using ih (b ++ [false])

theorem sruns_macroStep (σ : Step) (L : Nat) (h : σ.sfits L = true) :
    SRuns (macroStep L σ) (List.replicate L false) (List.replicate (σ.slen L) false) := by
  cases σ with
  | append =>
    have := SRule.app (List.replicate L false)
    rw [← List.replicate_succ'] at this
    exact .cons this (.nil _)
  | rotate =>
    simp only [Step.sfits, decide_eq_true_eq] at h
    obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
    have := SRule.rot (List.replicate k false)
    rw [← List.replicate_succ'] at this
    exact .cons this (.nil _)
  | duplicate =>
    simp only [Step.sfits, decide_eq_true_eq] at h
    obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
    simp only [macroStep, Step.slen, Nat.add_sub_cancel]
    refine .cons (SRule.dup (List.replicate k false)) ?_
    refine (sruns_rotations k [true]).append ?_
    have := SRule.rot2 (List.replicate k false)
    have e : List.replicate k false ++ [false, false] = List.replicate (k + 1 + 1) false := by
      rw [List.replicate_succ', List.replicate_succ']; simp
    rw [e] at this
    exact .cons this (by simpa using sruns_rotations (k + 1 + 1) [])
  | matchDelete long b =>
    cases long with
    | false =>
      simp only [Step.sfits, decide_eq_true_eq, Bool.false_eq_true, ite_false] at h
      obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
      simp only [macroStep, Step.slen, Bool.false_eq_true, ite_false, Nat.add_sub_cancel]
      exact .cons (SRule.matTwo b (List.replicate k false)) (.nil _)
    | true =>
      simp only [Step.sfits, decide_eq_true_eq, ite_true] at h
      obtain ⟨k, rfl⟩ : ∃ k, L = k + 3 := ⟨L - 3, by omega⟩
      simp only [macroStep, Step.slen, ite_true, Nat.add_sub_cancel]
      exact .cons (SRule.matThree b (List.replicate k false)) (.nil _)

/-- The items of the program on blocks have the right kinds at every step. -/
theorem sruns_macroProg (P : List Step) : ∀ (L : Nat), pfits L P = true →
    SRuns (macroProg L P) (List.replicate L false) (List.replicate (plen L P) false) := by
  induction P with
  | nil => intro L _; exact .nil _
  | cons σ P ih =>
    intro L h
    simp only [pfits, Bool.and_eq_true] at h
    exact (sruns_macroStep σ L h.1).append (ih _ h.2)

/-! ## Word runs and feasibility -/

/-- **Word runs and feasibility.** Let `P` be a rewriting program whose steps can be carried
out on strings of the right lengths, starting with one letter and ending with one letter.
The operations of its program on blocks have a word run from the single wire `0` to the
single wire `0` exactly if the program that appends a letter and then carries out `P` is
feasible. -/
theorem wordRun_iff_feasible (P : List Step) (hfit : pfits 1 P = true) (hlen : plen 1 P = 1) :
    GRun ((progOps (macroProg 1 P)).map AOp.plain) [false] [false] ↔
      Feasible (.append :: P) := by
  have hs := sruns_macroProg P 1 hfit
  rw [hlen] at hs
  rw [progOps_iff (macroProg 1 P) hs]
  unfold Feasible
  simp only [runs_cons_iff, rule_append_iff]
  constructor
  · rintro ⟨x, z, h⟩
    have h' := (iruns_macroProg P [x] [.one z]).mp h
    obtain ⟨t, ht, he⟩ := h'
    have : t = [z] := (ones_inj (a := [z]) (b := t) he).symm
    subst this
    exact ⟨z, [x], ⟨x, rfl⟩, ht⟩
  · rintro ⟨z, u, ⟨x, rfl⟩, h⟩
    exact ⟨x, z, (iruns_macroProg P [x] [.one z]).mpr ⟨[z], h, rfl⟩⟩

end Tiling
