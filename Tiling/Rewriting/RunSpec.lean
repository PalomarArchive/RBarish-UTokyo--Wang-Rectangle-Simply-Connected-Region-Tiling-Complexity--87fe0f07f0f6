module

public import Tiling.Rewriting.Hard
import Lean.Elab.Tactic.Omega

/-!
# Certificates for runs

A run of a program with `m` steps is certified by the lengths of its `m + 1` strings and by a
table of their letters. Each step relates two consecutive rows of the table by a local
condition. This file states the condition and proves that the certificates of a word are
exactly the runs of the program that it codes.
-/

@[expose] public section

namespace Tiling

/-- Two rows have the same letter, at the position `p` of the first and `q` of the second. -/
def SameAt (row row' : Nat → Option Bool) (p q : Nat) : Prop :=
  ∃ c, row p = some c ∧ row' q = some c

/-- The local condition of a step: `a` and `b` are the lengths of the strings before and after
the step, `row` and `row'` their letters. -/
def StepSpec (σ : Step) (a b : Nat) (row row' : Nat → Option Bool) : Prop :=
  match σ with
  | .append => b = a + 1 ∧ ∀ p, p < a → SameAt row row' p p
  | .rotate => 1 ≤ a ∧ b = a ∧ (∀ p, p < a - 1 → SameAt row row' (p + 1) p) ∧
      SameAt row row' 0 (a - 1)
  | .duplicate => 1 ≤ a ∧ b = a + 1 ∧ (∀ p, p < a - 1 → SameAt row row' (p + 1) p) ∧
      SameAt row row' 0 (a - 1) ∧ SameAt row row' 0 a
  | .matchDelete false b₀ => 2 ≤ a ∧ b + 2 = a ∧ (row 0 = some b₀ ∨ row 1 = some b₀) ∧
      ∀ p, p < b → SameAt row row' (p + 2) p
  | .matchDelete true b₀ => 3 ≤ a ∧ b + 3 = a ∧
      (row 0 = some b₀ ∨ row 1 = some b₀ ∨ row 2 = some b₀) ∧
      ∀ p, p < b → SameAt row row' (p + 3) p

/-- The first `a` letters of a row. -/
def rowStr (a : Nat) (row : Nat → Option Bool) : List Bool :=
  (List.range a).map (fun p => (row p).getD false)

theorem rowStr_zero (row : Nat → Option Bool) : rowStr 0 row = [] := rfl

theorem rowStr_succ (a : Nat) (row : Nat → Option Bool) :
    rowStr (a + 1) row = rowStr a row ++ [(row a).getD false] := by
  simp [rowStr, List.range_succ]

theorem rowStr_cons (a : Nat) (row : Nat → Option Bool) :
    rowStr (a + 1) row = (row 0).getD false :: rowStr a (fun p => row (p + 1)) := by
  simp [rowStr, List.range_succ_eq_map, List.map_map, Function.comp_def]

theorem rowStr_congr (a : Nat) (row row' : Nat → Option Bool)
    (h : ∀ p, p < a → (row p).getD false = (row' p).getD false) : rowStr a row = rowStr a row' := by
  unfold rowStr
  apply List.map_congr_left
  intro p hp
  exact h p (List.mem_range.mp hp)

theorem SameAt.getD {row row' : Nat → Option Bool} {p q : Nat} (h : SameAt row row' p q) :
    (row p).getD false = (row' q).getD false := by
  obtain ⟨c, h1, h2⟩ := h
  rw [h1, h2]

/-- A local condition gives a rule between the strings of the two rows. -/
theorem StepSpec.rule {σ : Step} {a b : Nat} {row row' : Nat → Option Bool}
    (h : StepSpec σ a b row row') : Rule σ (rowStr a row) (rowStr b row') := by
  cases σ with
  | append =>
    obtain ⟨rfl, hs⟩ := h
    rw [rowStr_succ, rowStr_congr a row' row (fun p hp => (hs p hp).getD.symm)]
    exact .append _ _
  | rotate =>
    obtain ⟨ha, rfl, hs, hl⟩ := h
    obtain ⟨a', rfl⟩ : ∃ a', b = a' + 1 := ⟨b - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hs hl
    rw [rowStr_cons, rowStr_succ, ← hl.getD,
      rowStr_congr a' (fun p => row (p + 1)) row' (fun p hp => (hs p hp).getD)]
    exact .rotate _ _
  | duplicate =>
    obtain ⟨ha, rfl, hs, hl, hl'⟩ := h
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hs hl
    rw [rowStr_cons, rowStr_succ, rowStr_succ, ← hl.getD, ← hl'.getD,
      rowStr_congr a' (fun p => row (p + 1)) row' (fun p hp => (hs p hp).getD), List.append_assoc]
    exact .duplicate _ _
  | matchDelete long b₀ =>
    cases long with
    | false =>
      obtain ⟨ha, rfl, hm, hs⟩ := h
      rw [rowStr_cons, rowStr_cons,
        rowStr_congr b (fun p => row (p + 1 + 1)) row' (fun p hp => (hs p hp).getD)]
      apply Rule.matchTwo
      rcases hm with hm | hm
      · left; rw [hm]; rfl
      · right; show (row (0 + 1)).getD false = b₀; rw [hm]; rfl
    | true =>
      obtain ⟨ha, rfl, hm, hs⟩ := h
      rw [rowStr_cons, rowStr_cons, rowStr_cons,
        rowStr_congr b (fun p => row (p + 1 + 1 + 1)) row' (fun p hp => (hs p hp).getD)]
      apply Rule.matchThree
      rcases hm with hm | hm | hm
      · left; rw [hm]; rfl
      · right; left; show (row (0 + 1)).getD false = b₀; rw [hm]; rfl
      · right; right; show (row (0 + 1 + 1)).getD false = b₀; rw [hm]; rfl

/-- A rule gives the local condition for any two rows that hold the two strings. -/
theorem StepSpec.of_rule {σ : Step} {s s' : List Bool} (h : Rule σ s s')
    {row row' : Nat → Option Bool} (hrow : ∀ p c, s[p]? = some c → row p = some c)
    (hrow' : ∀ p c, s'[p]? = some c → row' p = some c) :
    StepSpec σ s.length s'.length row row' := by
  have same : ∀ p q, p < s.length → s'[q]? = s[p]? → SameAt row row' p q := by
    intro p q hp hq
    refine ⟨s[p], hrow p _ (List.getElem?_eq_getElem hp), hrow' q _ ?_⟩
    rw [hq, List.getElem?_eq_getElem hp]
  cases h with
  | append s x =>
    refine ⟨by simp, fun p hp => same p p hp ?_⟩
    rw [List.getElem?_append_left hp]
  | rotate x r =>
    refine ⟨by simp, by simp, fun p hp => same (p + 1) p (by simp at hp ⊢; omega) ?_,
      same 0 (r.length + 1 - 1) (by simp) ?_⟩
    · simp only [List.length_cons, Nat.add_sub_cancel] at hp
      rw [List.getElem?_append_left hp]; rfl
    · simp
  | duplicate x r =>
    refine ⟨by simp, by simp, fun p hp => same (p + 1) p (by simp at hp ⊢; omega) ?_,
      same 0 (r.length + 1 - 1) (by simp) ?_, same 0 (r.length + 1) (by simp) ?_⟩
    · simp only [List.length_cons, Nat.add_sub_cancel] at hp
      rw [List.getElem?_append_left hp]; rfl
    · simp
    · simp
  | matchTwo b g₁ g₂ r hm =>
    refine ⟨by simp, by simp, ?_, fun p hp => same (p + 2) p (by simp; omega) rfl⟩
    rcases hm with rfl | rfl
    · exact Or.inl (hrow 0 _ rfl)
    · exact Or.inr (hrow 1 _ rfl)
  | matchThree b g₁ g₂ g₃ r hm =>
    refine ⟨by simp, by simp, ?_, fun p hp => same (p + 3) p (by simp; omega) rfl⟩
    rcases hm with rfl | rfl | rfl
    · exact Or.inl (hrow 0 _ rfl)
    · exact Or.inr (Or.inl (hrow 1 _ rfl))
    · exact Or.inr (Or.inr (hrow 2 _ rfl))

/-- A certificate of a run: the lengths and the letters of the strings, the code of a step for
every row, and the local condition of every step. The bits of the code of the program are read
through `xb`. -/
structure RunCert (xb : Nat → Option Bool) (m : Nat) (len : Nat → Nat)
    (row : Nat → Nat → Option Bool) : Prop where
  first : len 0 = 0
  last : len m = 1
  steps : ∀ j, j < m → ∃ σ : Step,
    xb (3 * j) = σ.code[0]? ∧ xb (3 * j + 1) = σ.code[1]? ∧ xb (3 * j + 2) = σ.code[2]? ∧
      StepSpec σ (len j) (len (j + 1)) (row j) (row (j + 1))

/-- A certificate depends on the bits of the code only below `3 m`. -/
theorem RunCert.congr_bits {xb xb' : Nat → Option Bool} {m : Nat} {len : Nat → Nat}
    {row : Nat → Nat → Option Bool} (hb : ∀ i, i < 3 * m → xb i = xb' i)
    (h : RunCert xb m len row) : RunCert xb' m len row := by
  refine ⟨h.first, h.last, fun j hj => ?_⟩
  obtain ⟨σ, h0, h1, h2, hs⟩ := h.steps j hj
  exact ⟨σ, by rw [← hb _ (by omega)]; exact h0, by rw [← hb _ (by omega)]; exact h1,
    by rw [← hb _ (by omega)]; exact h2, hs⟩

theorem encodeProgram_length (P : List Step) : (encodeProgram P).length = 3 * P.length := by
  induction P with
  | nil => rfl
  | cons σ P ih => rw [encodeProgram_cons, List.length_append, Step.code_length, ih]; simp; omega

theorem encodeProgram_append (P Q : List Step) :
    encodeProgram (P ++ Q) = encodeProgram P ++ encodeProgram Q := by
  simp [encodeProgram]

/-- A word with a certificate is the code of a feasible program. -/
theorem RunCert.feasible {x : List Bool} {m : Nat} {len : Nat → Nat}
    {row : Nat → Nat → Option Bool} (hx : x.length = 3 * m)
    (h : RunCert (fun i => x[i]?) m len row) : RewritingFeasibility x := by
  -- the first `k` steps form a program with a run to the string of row `k`
  have key : ∀ k, k ≤ m → ∃ P : List Step, P.length = k ∧ encodeProgram P = x.take (3 * k) ∧
      Runs P [] (rowStr (len k) (row k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], rfl, by simp [encodeProgram], ?_⟩
      rw [h.first, rowStr_zero]; exact .nil []
    | succ k ih =>
      intro hk
      obtain ⟨P, hlen, hcode, hrun⟩ := ih (by omega)
      obtain ⟨σ, h0, h1, h2, hspec⟩ := h.steps k (by omega)
      refine ⟨P ++ [σ], by simp [hlen], ?_, ?_⟩
      · rw [encodeProgram_append, hcode]
        have hσ : encodeProgram [σ] = σ.code := by simp [encodeProgram]
        rw [hσ]
        have hc : σ.code = (x.drop (3 * k)).take 3 := by
          apply List.ext_getElem?
          intro i
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | rfl | hi
          · rw [← h0]; simp [List.getElem?_drop]
          · rw [← h1]; simp [List.getElem?_drop]
          · rw [← h2]; simp [List.getElem?_drop]
          · rw [List.getElem?_eq_none (by rw [Step.code_length]; exact hi),
              List.getElem?_eq_none (by rw [List.length_take]; omega)]
        rw [hc, show 3 * (k + 1) = 3 * k + 3 by omega, List.take_add]
      · rw [runs_append_iff]
        exact ⟨_, hrun, (runs_singleton_iff _ _ _).mpr hspec.rule⟩
  obtain ⟨P, _, hcode, hrun⟩ := key m (Nat.le_refl m)
  refine ⟨P, ?_, ?_⟩
  · rw [hcode, ← hx, List.take_length]
  · rw [h.last] at hrun
    exact ⟨_, hrun⟩

/-- The strings of a run: a list of `m + 1` strings for a program with `m` steps. -/
theorem runs_strings {P : List Step} {s t : List Bool} (h : Runs P s t) :
    ∃ str : Nat → List Bool, str 0 = s ∧ str P.length = t ∧
      ∀ j (hj : j < P.length), Rule P[j] (str j) (str (j + 1)) := by
  induction h with
  | nil s => exact ⟨fun _ => s, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | @cons σ P s u t hfirst _ ih =>
    obtain ⟨str, h0, hl, hstep⟩ := ih
    refine ⟨fun j => match j with | 0 => s | j + 1 => str j, rfl, hl, ?_⟩
    intro j hj
    cases j with
    | zero => simpa [h0] using hfirst
    | succ j => exact hstep j (by simpa using hj)

theorem length_le_of_rule {σ : Step} {s t : List Bool} (h : Rule σ s t) :
    t.length ≤ s.length + 1 := by
  cases h <;> simp <;> omega

/-- The code of a feasible program has a certificate whose rows are total and whose lengths
are at most the number of steps. -/
theorem RunCert.of_feasible {P : List Step} (h : Feasible P) :
    ∃ str : Nat → List Bool, (∀ j, j ≤ P.length → (str j).length ≤ j) ∧
      RunCert (fun i => (encodeProgram P)[i]?) P.length (fun j => (str j).length)
        (fun j p => some ((str j)[p]?.getD false)) := by
  obtain ⟨z, hrun⟩ := h
  obtain ⟨str, h0, hl, hstep⟩ := runs_strings hrun
  have hlen : ∀ j, j ≤ P.length → (str j).length ≤ j := by
    intro j
    induction j with
    | zero => intro _; rw [h0]; simp
    | succ j ih =>
      intro hj
      have := length_le_of_rule (hstep j (by omega))
      have := ih (by omega)
      omega
  refine ⟨str, hlen, ⟨by rw [h0]; rfl, by rw [hl]; rfl, ?_⟩⟩
  intro j hj
  refine ⟨P[j], ?_, ?_, ?_, ?_⟩
  · exact code_getElem? P j hj 0 (by omega)
  · exact code_getElem? P j hj 1 (by omega)
  · exact code_getElem? P j hj 2 (by omega)
  · apply StepSpec.of_rule (hstep j hj)
    · intro p c hc; simp [hc]
    · intro p c hc; simp [hc]
where
  code_getElem? (P : List Step) (j : Nat) (hj : j < P.length) (i : Nat) (hi : i < 3) :
      (encodeProgram P)[3 * j + i]? = P[j].code[i]? := by
    induction P generalizing j with
    | nil => simp at hj
    | cons σ P ih =>
      rw [encodeProgram_cons]
      cases j with
      | zero =>
        rw [List.getElem?_append_left (by rw [Step.code_length]; omega)]
        simp
      | succ j =>
        rw [List.getElem?_append_right (by rw [Step.code_length]; omega), Step.code_length,
          show 3 * (j + 1) + i - 3 = 3 * j + i by omega]
        simpa using ih j (by simpa using hj)

end Tiling
