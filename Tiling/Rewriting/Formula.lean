module

public import Tiling.Rewriting.Sweep
public import Tiling.Rewriting.SweptTable
public import Complexity.SATVariants
import Lean.Elab.Tactic.Omega

/-!
# The program of a formula

A reduction from 3-SAT to the feasibility of rewriting programs. For a formula in
conjunctive normal form with variables `v₀, …, v_{n−1}` and exactly three literals in every
clause, the addressed program `formulaQ n φ`

1. inserts `n` free bits, the assignment;
2. for every clause `ℓ₁ ∨ ℓ₂ ∨ ℓ₃` copies the values of the three variables to the left end of
   the string, with the copy gadgets `Front_i` built from the exchange gate, negates the copies
   of the negative literals, and deletes the block of the three copies, which is possible exactly
   if one of them is `1`;
3. releases the assignment, one bit at a time.

It accepts exactly if the formula is satisfiable, and it is fitting, so that its swept program is
feasible exactly if the formula is satisfiable. The file ends with two examples: a small
feasible program, and the counts of steps of the program of a formula with three clauses.
-/

@[expose] public section

namespace Tiling

open AStep Complexity.SAT

/-! ## Copying a letter to the left end -/

/-- `frontQ i` copies the letter at position `i` to the left end: `frontQ 0` duplicates the
first letter, and `frontQ (i + 1)` copies the letter at position `i + 1` behind the first
letter, then exchanges the first two letters. -/
def frontQ : Nat → List AStep
  | 0 => [dup 0]
  | i + 1 => ashift 1 (frontQ i) ++ gSwap

theorem frontQ_length (i : Nat) : (frontQ i).length = 1 + 120 * i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [frontQ, List.length_append, ashift, List.length_map, ih, gSwap_length]
    omega

/-- The copy gadget puts the letter at position `i` in front of the string. -/
theorem aexec_frontQ (i : Nat) (s : List Bool) (h : i < s.length) :
    aexec (frontQ i) s = [s[i] :: s] := by
  induction i generalizing s with
  | zero =>
    obtain ⟨y, s', rfl⟩ : ∃ y s', s = y :: s' := by
      cases s with
      | nil => simp at h
      | cons y s' => exact ⟨y, s', rfl⟩
    rfl
  | succ i ih =>
    obtain ⟨y, s', rfl⟩ : ∃ y s', s = y :: s' := by
      cases s with
      | nil => simp at h
      | cons y s' => exact ⟨y, s', rfl⟩
    have h' : i < s'.length := by simp at h; omega
    simp only [frontQ, aexec_append]
    have e1 : aexec (ashift 1 (frontQ i)) (y :: s') = [y :: s'[i] :: s'] := by
      have := aexec_shift (frontQ i) [y] s'
      simpa [ih s' h'] using this
    rw [e1]
    have e2 := aexec_gSwap [] y s'[i] s'
    simp only [List.length_nil, ashift_zero, List.nil_append] at e2
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e2]
    rfl

/-- The copy gadget fits on strings that are longer than `i`, and adds one letter. -/
theorem afits_frontQ (i n : Nat) (h : i < n) :
    afits (frontQ i) n = true ∧ alen (frontQ i) n = n + 1 := by
  induction i generalizing n with
  | zero =>
    refine ⟨?_, rfl⟩
    simp only [frontQ, afits, AStep.fits, AStep.addr, AStep.need, Bool.and_true]
    exact decide_eq_true (by omega)
  | succ i ih =>
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hi := ih n' (by omega)
    have hs := afits_shift 1 (frontQ i) n'
    have hl := alen_shift 1 (frontQ i) n' hi.1
    have hg := afits_add gSwap 2 n' gSwap_fits
    rw [gSwap_alen] at hg
    rw [show 1 + n' = n' + 1 by omega] at hs hl
    rw [hi.2, show 1 + (n' + 1) = 2 + n' by omega] at hl
    simp only [frontQ, afits_append, alen_append, hs, hi.1, hl, hg.1, hg.2, Bool.true_and]
    constructor
    · trivial
    · omega

/-! ## The part of a clause -/

/-- The value of a literal applied to a bit: the bit itself for a positive literal, its
negation for a negative one. -/
def litBit (l : Literal) (x : Bool) : Bool := if l.positive then x else !x

/-- The negation gates of a clause: `Not` at position `j` for every negative literal, where the
literals of the clause stand at the positions `j, j + 1, …`. -/
def negQ : List Literal → Nat → List AStep
  | [], _ => []
  | l :: c, j => (if l.positive then [] else ashift j gNot) ++ negQ c (j + 1)

/-- The negation gates turn the copies of the variables into the values of the literals. -/
theorem aexec_negQ (c : List Literal) (u xs r : List Bool) (hx : xs.length = c.length) :
    aexec (negQ c u.length) (u ++ xs ++ r) = [u ++ List.zipWith litBit c xs ++ r] := by
  induction c generalizing u xs with
  | nil =>
    have : xs = [] := List.eq_nil_of_length_eq_zero hx
    subst this
    simp [negQ]
  | cons l c ih =>
    obtain ⟨x, xs', rfl⟩ : ∃ x xs', xs = x :: xs' := by
      cases xs with
      | nil => simp at hx
      | cons x xs' => exact ⟨x, xs', rfl⟩
    have hx' : xs'.length = c.length := by simpa using hx
    simp only [negQ, aexec_append]
    have hfirst : aexec (if l.positive then [] else ashift u.length gNot) (u ++ x :: xs' ++ r) =
        [u ++ litBit l x :: xs' ++ r] := by
      cases hl : l.positive
      · have := aexec_gNot u x (xs' ++ r)
        simp only [hl, litBit, Bool.false_eq_true, ite_false]
        simpa [List.append_assoc] using this
      · simp [hl, litBit]
    rw [hfirst]
    have := ih (u ++ [litBit l x]) xs' hx'
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show u ++ litBit l x :: xs' ++ r = u ++ [litBit l x] ++ xs' ++ r by simp, this]
    simp

/-- The value of a variable under the assignment that a string stores. -/
def stringAssign (w : List Bool) : Assignment := fun i => w.getD i false

/-- The part of the program for a clause `ℓ₁ ∨ ℓ₂ ∨ ℓ₃`: copy the values of the three
variables to the left end, negate the copies of negative literals, and delete the block if one
of its letters is `1`. -/
def clausePartQ : Clause → List AStep
  | [l₁, l₂, l₃] => frontQ l₃.var ++ frontQ (l₂.var + 1) ++ frontQ (l₁.var + 2) ++
      negQ [l₁, l₂, l₃] 0 ++ [del 0 true true]
  | _ => []

theorem litBit_getElem (l : Literal) (w : List Bool) (h : l.var < w.length) :
    litBit l w[l.var] = evalLiteral (stringAssign w) l := by
  unfold litBit evalLiteral stringAssign
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- The part of a clause keeps the string if the clause holds under the assignment that the
string stores, and has no result otherwise. -/
theorem aexec_clausePartQ (l₁ l₂ l₃ : Literal) (w : List Bool) (h₁ : l₁.var < w.length)
    (h₂ : l₂.var < w.length) (h₃ : l₃.var < w.length) :
    aexec (clausePartQ [l₁, l₂, l₃]) w =
      if evalClause (stringAssign w) [l₁, l₂, l₃] then [w] else [] := by
  simp only [clausePartQ, aexec_append]
  rw [aexec_frontQ _ _ h₃]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [aexec_frontQ _ _ (by simp; omega)]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [aexec_frontQ _ _ (by simp; omega)]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getElem_cons_succ]
  have hneg := aexec_negQ [l₁, l₂, l₃] [] [w[l₁.var], w[l₂.var], w[l₃.var]] w rfl
  simp only [List.length_nil, List.nil_append] at hneg
  rw [show w[l₁.var] :: w[l₂.var] :: w[l₃.var] :: w = [w[l₁.var], w[l₂.var], w[l₃.var]] ++ w
    from rfl, hneg]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, litBit_getElem _ _ h₁, litBit_getElem _ _ h₂, litBit_getElem _ _ h₃]
  simp only [aexec, AStep.apply, blockLen, ite_true, List.take, List.drop, evalClause,
    List.any_cons, List.any_nil, Bool.or_false]
  cases evalLiteral (stringAssign w) l₁ <;> cases evalLiteral (stringAssign w) l₂ <;>
    cases evalLiteral (stringAssign w) l₃ <;> simp

/-- The part of a clause fits on strings that contain its variables and keeps the length. -/
theorem afits_clausePartQ (l₁ l₂ l₃ : Literal) (n : Nat) (h₁ : l₁.var < n) (h₂ : l₂.var < n)
    (h₃ : l₃.var < n) :
    afits (clausePartQ [l₁, l₂, l₃]) n = true ∧ alen (clausePartQ [l₁, l₂, l₃]) n = n := by
  have f3 := afits_frontQ l₃.var n h₃
  have f2 := afits_frontQ (l₂.var + 1) (n + 1) (by omega)
  have f1 := afits_frontQ (l₁.var + 2) (n + 1 + 1) (by omega)
  have hnot : ∀ j k, afits (ashift j gNot) (j + 1 + k) = true ∧
      alen (ashift j gNot) (j + 1 + k) = j + 1 + k := by
    intro j k
    have ha := afits_add gNot 1 k gNot_fits
    rw [gNot_alen] at ha
    have hs := afits_shift j gNot (1 + k)
    have hl := alen_shift j gNot (1 + k) ha.1
    rw [show j + (1 + k) = j + 1 + k by omega] at hs hl
    refine ⟨hs.trans ha.1, ?_⟩
    rw [hl, ha.2]
    omega
  have hneg : afits (negQ [l₁, l₂, l₃] 0) (n + 3) = true ∧ alen (negQ [l₁, l₂, l₃] 0) (n + 3) = n + 3 := by
    have a0 := hnot 0 (n + 2)
    have a1 := hnot 1 (n + 1)
    have a2 := hnot 2 n
    rw [show 0 + 1 + (n + 2) = n + 3 by omega] at a0
    rw [show 1 + 1 + (n + 1) = n + 3 by omega] at a1
    rw [show 2 + 1 + n = n + 3 by omega] at a2
    simp only [negQ, afits_append, alen_append]
    cases l₁.positive <;> cases l₂.positive <;> cases l₃.positive <;>
      simp [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, afits, alen]
  simp only [clausePartQ, afits_append, alen_append, f3.1, f3.2, f2.1, f2.2, f1.1, f1.2,
    Bool.true_and]
  rw [show n + 1 + 1 + 1 = n + 3 by omega, hneg.1, hneg.2]
  simp [afits, alen, AStep.fits, AStep.next, AStep.addr, AStep.need, blockLen]

/-! ## The program of a formula -/

/-- Every clause of the formula has exactly three literals. -/
def ThreeLiterals (φ : CNF) : Prop := ∀ c ∈ φ, c.length = 3

/-- All variables of the formula are below `n`. -/
def VarsBelow (n : Nat) (φ : CNF) : Prop := ∀ c ∈ φ, ∀ l ∈ c, l.var < n

theorem all_congr_mem {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.all_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem any_congr_mem {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.any_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

/-- The addressed program of a formula with variables `v₀, …, v_{n−1}` in which every clause
has three literals: the assignment, the parts of the clauses, and the release. -/
def formulaQ (n : Nat) (φ : CNF) : List AStep :=
  List.replicate n (ins 0) ++ φ.flatMap clausePartQ ++ (List.range n).flatMap (fun _ => releaseQ)

/-- The clause parts keep a string whose assignment satisfies all clauses, and have no result
otherwise. -/
theorem aexec_clauses (φ : CNF) (h3 : ThreeLiterals φ) (w : List Bool)
    (hb : ∀ c ∈ φ, ∀ l ∈ c, l.var < w.length) :
    aexec (φ.flatMap clausePartQ) w = if evalCNF (stringAssign w) φ then [w] else [] := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    have hc : c.length = 3 := h3 c (by simp)
    obtain ⟨l₁, l₂, l₃, rfl⟩ : ∃ l₁ l₂ l₃, c = [l₁, l₂, l₃] := by
      match c, hc with
      | [l₁, l₂, l₃], _ => exact ⟨l₁, l₂, l₃, rfl⟩
    have h3' : ThreeLiterals φ := fun c hc => h3 c (by simp [hc])
    have hb' : ∀ c ∈ φ, ∀ l ∈ c, l.var < w.length := fun c hc => hb c (by simp [hc])
    have hm : [l₁, l₂, l₃] ∈ [l₁, l₂, l₃] :: φ := List.mem_cons_self
    rw [List.flatMap_cons, aexec_append,
      aexec_clausePartQ l₁ l₂ l₃ w (hb _ hm l₁ (by simp)) (hb _ hm l₂ (by simp))
        (hb _ hm l₃ (by simp))]
    simp only [evalCNF, List.all_cons]
    by_cases he : evalClause (stringAssign w) [l₁, l₂, l₃] = true
    · simp only [he, ite_true, List.flatMap_cons, List.flatMap_nil, List.append_nil, Bool.true_and]
      exact ih h3' hb'
    · simp [he]

/-- **The program of a formula accepts exactly if the formula is satisfiable.** Here every
clause has exactly three literals and all variables are below `n`. -/
theorem formulaQ_accepts_iff (n : Nat) (φ : CNF) (h3 : ThreeLiterals φ)
    (hn : VarsBelow n φ) : AAccepts (formulaQ n φ) ↔ Satisfiable φ := by
  unfold AAccepts formulaQ
  simp only [mem_aexec_append, mem_aexec_assign, List.append_nil]
  constructor
  · rintro ⟨u, ⟨v, ⟨w, hw, hvw⟩, hv⟩, hr⟩
    rw [hvw] at hv
    have hb : ∀ c ∈ φ, ∀ l ∈ c, l.var < w.length := by
      intro c hc l hl; rw [hw]; exact hn c hc l hl
    rw [aexec_clauses φ h3 w hb] at hv
    by_cases he : evalCNF (stringAssign w) φ = true
    · exact ⟨stringAssign w, he⟩
    · simp [he] at hv
  · rintro ⟨a, ha⟩
    let w := (List.range n).map a
    have hw : w.length = n := by simp [w]
    have hagree : ∀ i, i < n → stringAssign w i = a i := by
      intro i hi
      simp [stringAssign, w, List.getD_eq_getElem?_getD, hi]
    have hb : ∀ c ∈ φ, ∀ l ∈ c, l.var < w.length := by
      intro c hc l hl; rw [hw]; exact hn c hc l hl
    have heval : evalCNF (stringAssign w) φ = evalCNF a φ := by
      unfold evalCNF
      apply all_congr_mem
      intro c hc
      unfold evalClause
      apply any_congr_mem
      intro l hl
      unfold evalLiteral
      rw [hagree l.var (hn c hc l hl)]
    refine ⟨w, ⟨w, ⟨w, hw, by simp⟩, ?_⟩, ?_⟩
    · rw [aexec_clauses φ h3 w hb, heval, ha]
      simp
    · rw [← hw, aexec_release]
      simp

/-- **The program of a formula is fitting**: every step is carried out on strings that are long
enough, and the last string is empty. -/
theorem formulaQ_fitting (n : Nat) (φ : CNF) (h3 : ThreeLiterals φ)
    (hn : VarsBelow n φ) : AFitting (formulaQ n φ) := by
  have hassign : ∀ k m, afits (List.replicate k (ins 0)) m = true ∧
      alen (List.replicate k (ins 0)) m = m + k := by
    intro k
    induction k with
    | zero => intro m; exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro m
      simp only [List.replicate_succ, afits, alen, AStep.fits, AStep.next, AStep.addr,
        AStep.need, Nat.zero_add, Nat.zero_le, decide_true, Bool.true_and]
      rw [(ih (m + 1)).1, (ih (m + 1)).2]
      exact ⟨rfl, by omega⟩
  have hclauses : ∀ ψ : CNF, ThreeLiterals ψ → VarsBelow n ψ →
      afits (ψ.flatMap clausePartQ) n = true ∧ alen (ψ.flatMap clausePartQ) n = n := by
    intro ψ
    induction ψ with
    | nil => intro _ _; exact ⟨rfl, rfl⟩
    | cons c ψ ih =>
      intro h3 hn
      have hc : c.length = 3 := h3 c (by simp)
      obtain ⟨l₁, l₂, l₃, rfl⟩ : ∃ l₁ l₂ l₃, c = [l₁, l₂, l₃] := by
        match c, hc with
        | [l₁, l₂, l₃], _ => exact ⟨l₁, l₂, l₃, rfl⟩
      have hm : [l₁, l₂, l₃] ∈ [l₁, l₂, l₃] :: ψ := List.mem_cons_self
      have hp := afits_clausePartQ l₁ l₂ l₃ n (hn _ hm l₁ (by simp))
        (hn _ hm l₂ (by simp)) (hn _ hm l₃ (by simp))
      have hr := ih (fun c hc => h3 c (by simp [hc])) (fun c hc => hn c (by simp [hc]))
      rw [List.flatMap_cons, afits_append, alen_append, hp.1, hp.2, hr.1, hr.2]
      exact ⟨rfl, rfl⟩
  have hrelease : ∀ k, afits ((List.range k).flatMap (fun _ => releaseQ)) k = true ∧
      alen ((List.range k).flatMap (fun _ => releaseQ)) k = 0 := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      have ha := afits_add releaseQ 1 k releaseQ_fits
      rw [releaseQ_alen, show 1 + k = k + 1 by omega] at ha
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, afits_append, alen_append,
        ha.1, ha.2, show 0 + k = k by omega, ih.1, ih.2]
      exact ⟨rfl, rfl⟩
  have ha := hassign n 0
  have hc := hclauses φ h3 hn
  have hr := hrelease n
  rw [Nat.zero_add] at ha
  refine ⟨?_, ?_⟩
  · simp only [formulaQ, afits_append, alen_append, ha.1, ha.2, hc.1, hc.2, hr.1, Bool.true_and]
  · simp only [formulaQ, alen_append, ha.2, hc.2, hr.2]

/-- **The swept program of the program of a formula is feasible exactly if the formula is
satisfiable.** This is the reduction from 3-SAT to the feasibility of rewriting programs, at
the level of programs. -/
theorem feasible_swept_formulaQ_iff (n : Nat) (φ : CNF) (h3 : ThreeLiterals φ)
    (hn : VarsBelow n φ) : Feasible (swept (formulaQ n φ)) ↔ Satisfiable φ :=
  (feasible_swept_iff _ (formulaQ_fitting n φ h3 hn)).trans (formulaQ_accepts_iff n φ h3 hn)

theorem release_length (k : Nat) :
    ((List.range k).flatMap (fun _ => releaseQ)).length = 12 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [releaseQ_length]
    omega

/-- The program of a formula has `n` steps for the assignment, at most
`3 (1 + 120 (n + 1)) + 31` steps for each clause, and `12 n` steps for the release. -/
theorem formulaQ_length_le (n : Nat) (φ : CNF) (h3 : ThreeLiterals φ)
    (hn : VarsBelow n φ) :
    (formulaQ n φ).length ≤ n + φ.length * (3 * (1 + 120 * (n + 1)) + 31) + 12 * n := by
  have hneg : ∀ (c : List Literal) j, (negQ c j).length ≤ 10 * c.length := by
    intro c
    induction c with
    | nil => intro j; simp [negQ]
    | cons l c ih =>
      intro j
      have := ih (j + 1)
      simp only [negQ, List.length_append, List.length_cons]
      cases l.positive <;> simp [ashift, gNot_length] <;> omega
  have hclause : ∀ ψ : CNF, ThreeLiterals ψ → VarsBelow n ψ →
      (ψ.flatMap clausePartQ).length ≤ ψ.length * (3 * (1 + 120 * (n + 1)) + 31) := by
    intro ψ
    induction ψ with
    | nil => intro _ _; simp
    | cons c ψ ih =>
      intro h3 hn
      have hc : c.length = 3 := h3 c (by simp)
      obtain ⟨l₁, l₂, l₃, rfl⟩ : ∃ l₁ l₂ l₃, c = [l₁, l₂, l₃] := by
        match c, hc with
        | [l₁, l₂, l₃], _ => exact ⟨l₁, l₂, l₃, rfl⟩
      have hm : [l₁, l₂, l₃] ∈ [l₁, l₂, l₃] :: ψ := List.mem_cons_self
      have b1 := hn _ hm l₁ (by simp)
      have b2 := hn _ hm l₂ (by simp)
      have b3 := hn _ hm l₃ (by simp)
      have hr := ih (fun c hc => h3 c (by simp [hc])) (fun c hc => hn c (by simp [hc]))
      have hn3 := hneg [l₁, l₂, l₃] 0
      simp only [List.flatMap_cons, List.length_append, clausePartQ, frontQ_length,
        List.length_cons, List.length_nil] at hr hn3 ⊢
      have e : (ψ.length + 1) * (3 * (1 + 120 * (n + 1)) + 31) =
          ψ.length * (3 * (1 + 120 * (n + 1)) + 31) + (3 * (1 + 120 * (n + 1)) + 31) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [e]
      have : 1 + 120 * l₃.var + (1 + 120 * (l₂.var + 1)) + (1 + 120 * (l₁.var + 2)) ≤
          3 * (1 + 120 * (n + 1)) := by omega
      omega
  simp only [formulaQ, List.length_append, List.length_replicate, release_length]
  have := hclause φ h3 hn
  omega

/-! ## Two examples -/

/-- The program `(A, D, A, R, M¹₂)`. -/
def exampleProgram : List Step := [.append, .duplicate, .append, .rotate, .matchDelete false true]

/-- If the two appended bits are `x` and `y`, the strings of a run are `x`, `xx`, `xxy`, `xyx`,
and then `x` if `x ∨ y`. -/
theorem runs_exampleProgram (t : List Bool) :
    Runs exampleProgram [] t ↔ ∃ x y : Bool, (x || y) = true ∧ t = [x] := by
  constructor
  · intro h
    cases h with
    | cons r1 h => cases r1 with
      | append _ x => cases h with
        | cons r2 h => cases r2 with
          | duplicate _ _ => cases h with
            | cons r3 h => cases r3 with
              | append _ y => cases h with
                | cons r4 h => cases r4 with
                  | rotate _ _ => cases h with
                    | cons r5 h => cases r5 with
                      | matchTwo _ _ _ _ hm => cases h with
                        | nil => exact ⟨x, y, by cases x <;> cases y <;> simp_all, rfl⟩
  · rintro ⟨x, y, hxy, rfl⟩
    exact .cons (.append [] x) (.cons (.duplicate x []) (.cons (.append [x, x] y)
      (.cons (.rotate x [x, y]) (.cons (.matchTwo true x y [x]
        (by cases x <;> cases y <;> simp_all)) (.nil [x])))))

/-- The program `(A, D, A, R, M¹₂)` is feasible. -/
theorem exampleProgram_feasible : Feasible exampleProgram :=
  ⟨true, (runs_exampleProgram [true]).mpr ⟨true, false, rfl, rfl⟩⟩

/-- The formula `(x ∨ y ∨ ¬z) ∧ (¬x ∨ z ∨ w) ∧ (¬y ∨ ¬z ∨ ¬w)`, with the variables `x, y, z, w`
numbered `0, 1, 2, 3`. -/
def exampleFormula : CNF :=
  [[⟨0, true⟩, ⟨1, true⟩, ⟨2, false⟩], [⟨0, false⟩, ⟨2, true⟩, ⟨3, true⟩],
    [⟨1, false⟩, ⟨2, false⟩, ⟨3, false⟩]]

/-- The example formula has ten satisfying assignments of its four variables. -/
theorem exampleFormula_count :
    ((List.range 16).filter (fun k => evalCNF (fun i => k.testBit i) exampleFormula)).length = 10 := by
  decide

/-- The program of the example formula has 2874 addressed steps. -/
theorem exampleFormula_steps : (formulaQ 4 exampleFormula).length = 2874 := by
  decide +kernel

/-- Every copy of the NAND gate contains exactly one deleting step of length three with the bit
`0`, and no other step of the program of a formula is of this form. The program of the example
formula has 285 copies of the NAND gate. -/
theorem exampleFormula_nands :
    ((formulaQ 4 exampleFormula).filter (fun σ => match σ with
      | .del _ true false => true
      | _ => false)).length = 285 := by
  decide +kernel

/-- The number of steps of a program for which `p` holds. -/
def countSteps (p : Step → Bool) (P : List Step) : Nat := (P.filter p).length

/-- The swept program of the example formula has 64,340 steps: 61,465 rotations, 1723
duplications, 290 appended bits and 862 match steps. -/
theorem exampleFormula_swept :
    (swept (formulaQ 4 exampleFormula)).length = 64340 ∧
    countSteps (fun σ => σ matches .rotate) (swept (formulaQ 4 exampleFormula)) = 61465 ∧
    countSteps (fun σ => σ matches .duplicate) (swept (formulaQ 4 exampleFormula)) = 1723 ∧
    countSteps (fun σ => σ matches .append) (swept (formulaQ 4 exampleFormula)) = 290 ∧
    countSteps (fun σ => σ matches .matchDelete _ _) (swept (formulaQ 4 exampleFormula)) = 862 := by
  decide +kernel

/-- Of the 862 match steps, three check the clauses (length three, bit `1`), 855 check the
outputs of the gates (three for every copy of the NAND gate), and four release the variables
(the step at the end of each release). -/
theorem exampleFormula_matches :
    countSteps (fun σ => σ matches .matchDelete true true) (swept (formulaQ 4 exampleFormula)) = 3 ∧
    countSteps (fun σ => σ matches .matchDelete true false)
      (swept (formulaQ 4 exampleFormula)) + 2 * 285 = 855 ∧
    countSteps (fun σ => σ matches .matchDelete false true)
      (swept (formulaQ 4 exampleFormula)) = 2 * 285 + 4 := by
  decide +kernel

end Tiling
