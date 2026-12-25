module

public import Tiling.Rewriting.Gates
public import Tiling.Rewriting.Sweep
public import Complexity.Planar.GridSat
import Lean.Elab.Tactic.Omega

/-!
# The addressed program of an occurrence table

A formula in conjunctive normal form with `M` clauses and `W` variables is given by its
occurrence table: `bits j v = (p, n)` tells whether the variable `v` occurs in the clause `j`
positively (`p`) and negatively (`n`). The addressed program of the table inserts an
assignment of `W` free bits, checks the clauses one after the other, and deletes the
assignment. It accepts exactly if some assignment satisfies every clause.

The steps of the program, their addresses and the lengths of the strings do not depend on the
table; only the bits of some deleting steps do. A clause is checked by an accumulator bit that
starts as `0` at the left end, passes the variables one by one, may become `1` at a variable
whose literal occurs in the clause and is true, and has to be `1` at the right end.
-/

@[expose] public section

namespace Tiling

open AStep
open Complexity.Planar.Grid (litSat)

/-- The source of the bit of a deleting step: a fixed bit, or one of the two bits of the
occurrence table for the current clause and variable. -/
inductive Pat where
  | lit (b : Bool)
  | pos
  | neg
  deriving DecidableEq, Repr

/-- The bit named by a source, for the table bits `(p, n)`. -/
def Pat.eval (bits : Bool × Bool) : Pat → Bool
  | .lit b => b
  | .pos => bits.1
  | .neg => bits.2

/-- A step of a template: an addressed step whose bit may come from the occurrence table. -/
inductive TStep where
  | ins (i : Nat)
  | dup (i : Nat)
  | del (i : Nat) (long : Bool) (p : Pat)
  deriving DecidableEq, Repr

namespace TStep

/-- The addressed step of a template step, for the table bits `(p, n)`. -/
def inst (bits : Bool × Bool) : TStep → AStep
  | ins i => .ins i
  | dup i => .dup i
  | del i long p => .del i long (p.eval bits)

/-- An addressed step as a template step. -/
def ofA : AStep → TStep
  | .ins i => ins i
  | .dup i => dup i
  | .del i long b => del i long (.lit b)

/-- Move the address of a template step `j` positions to the right. -/
def shift (j : Nat) : TStep → TStep
  | ins i => ins (j + i)
  | dup i => dup (j + i)
  | del i long p => del (j + i) long p

@[simp] theorem inst_ofA (bits : Bool × Bool) (σ : AStep) : (ofA σ).inst bits = σ := by
  cases σ <;> rfl

theorem inst_shift (bits : Bool × Bool) (j : Nat) (τ : TStep) :
    (τ.shift j).inst bits = (τ.inst bits).shift j := by
  cases τ <;> rfl

theorem inst_addr (bits bits' : Bool × Bool) (τ : TStep) :
    (τ.inst bits).addr = (τ.inst bits').addr := by
  cases τ <;> rfl

theorem inst_need (bits bits' : Bool × Bool) (τ : TStep) :
    (τ.inst bits).need = (τ.inst bits').need := by
  cases τ <;> rfl

theorem inst_fits (bits bits' : Bool × Bool) (τ : TStep) (n : Nat) :
    (τ.inst bits).fits n = (τ.inst bits').fits n := by
  cases τ <;> rfl

theorem inst_next (bits bits' : Bool × Bool) (τ : TStep) (n : Nat) :
    (τ.inst bits).next n = (τ.inst bits').next n := by
  cases τ <;> rfl

end TStep

/-- The addressed program of a template, for the table bits `(p, n)`. -/
def tinst (bits : Bool × Bool) (T : List TStep) : List AStep := T.map (TStep.inst bits)

/-- An addressed program as a template. -/
def tofA (Q : List AStep) : List TStep := Q.map TStep.ofA

/-- Move all addresses of a template `j` positions to the right. -/
def tshift (j : Nat) (T : List TStep) : List TStep := T.map (TStep.shift j)

@[simp] theorem tinst_tofA (bits : Bool × Bool) (Q : List AStep) : tinst bits (tofA Q) = Q := by
  simp [tinst, tofA, List.map_map, Function.comp_def]

theorem tinst_append (bits : Bool × Bool) (T T' : List TStep) :
    tinst bits (T ++ T') = tinst bits T ++ tinst bits T' := by
  simp [tinst]

theorem tinst_tshift (bits : Bool × Bool) (j : Nat) (T : List TStep) :
    tinst bits (tshift j T) = ashift j (tinst bits T) := by
  simp [tinst, tshift, ashift, List.map_map, Function.comp_def, TStep.inst_shift]

theorem afits_tinst (bits bits' : Bool × Bool) (T : List TStep) (n : Nat) :
    afits (tinst bits T) n = afits (tinst bits' T) n := by
  induction T generalizing n with
  | nil => rfl
  | cons τ T ih =>
    simp only [tinst, List.map_cons, afits] at ih ⊢
    rw [TStep.inst_fits bits bits', TStep.inst_next bits bits', ih]

theorem alen_tinst (bits bits' : Bool × Bool) (T : List TStep) (n : Nat) :
    alen (tinst bits T) n = alen (tinst bits' T) n := by
  induction T generalizing n with
  | nil => rfl
  | cons τ T ih =>
    simp only [tinst, List.map_cons, alen] at ih ⊢
    rw [TStep.inst_next bits bits', ih]

/-! ## The templates -/

/-- The selection gadget. On the window `w a`, where `w` is a copy of a variable and `a` the
accumulator, it leaves `a` or, if a literal of the variable occurs in the clause and is true,
possibly `1`. It makes `n = ¬w` and a constant `1`, inserts a free bit `e` that is forced to
`0` unless `w = 0` and the negative literal occurs, a free bit `f` that is forced to `0`
unless `w = 1` and the positive literal occurs, and replaces `e f a` by their disjunction. -/
def selectT : List TStep :=
  tofA ([dup 0] ++ ashift 1 gNot ++ [dup 0, dup 2] ++ ashift 1 gNand ++
    [dup 1, ins 1, dup 1, dup 1, del 0 false false]) ++
  [TStep.del 1 false .neg] ++
  tofA [ins 2, dup 2, dup 2, del 4 false false] ++
  [TStep.del 1 false .pos] ++
  tofA (gOr ++ gOr)

/-- The block of a variable. On the window `a w` it exchanges the accumulator and the
variable, copies the variable, and applies the selection gadget to the copy and the
accumulator; the window becomes `w a'`. -/
def blockT : List TStep :=
  tofA (gSwap ++ [dup 0]) ++ tshift 1 selectT

/-- The head of a clause: it inserts the accumulator `0` at the left end. -/
def headQ : List AStep := [ins 0, dup 0, dup 0, del 0 false false]

/-- The tail of a clause: it deletes the accumulator, which has to be `1`. -/
def tailQ : List AStep := [dup 0, del 0 false true]

/-- The release of a variable: it deletes the letter at the left end. -/
def releaseQ : List AStep := dup 0 :: gNot ++ [del 0 false true]

theorem selectT_length : selectT.length = 91 := by decide
theorem blockT_length : blockT.length = 212 := by decide +kernel
theorem releaseQ_length : releaseQ.length = 12 := by decide

theorem blockT_window : ∀ p n a w : Bool,
    aexec (tinst (p, n) blockT) [a, w] =
      if litSat p n w = true then [[w, a], [w, true]] else [[w, a]] := by
  decide +kernel

theorem blockT_fits (bits : Bool × Bool) : afits (tinst bits blockT) 2 = true := by
  rw [afits_tinst bits (false, false)]; decide +kernel

theorem blockT_alen (bits : Bool × Bool) : alen (tinst bits blockT) 2 = 2 := by
  rw [alen_tinst bits (false, false)]; decide +kernel

theorem headQ_window : aexec headQ [] = [[false]] := by decide
theorem headQ_fits : afits headQ 0 = true := by decide
theorem headQ_alen : alen headQ 0 = 1 := by decide

theorem tailQ_window : ∀ a : Bool, aexec tailQ [a] = if a = true then [[]] else [] := by decide
theorem tailQ_fits : afits tailQ 1 = true := by decide
theorem tailQ_alen : alen tailQ 1 = 0 := by decide

theorem releaseQ_window : ∀ x : Bool, aexec releaseQ [x] = [[]] := by decide
theorem releaseQ_fits : afits releaseQ 1 = true := by decide
theorem releaseQ_alen : alen releaseQ 1 = 0 := by decide

/-! ## The program -/

/-- The block of the variable `v` for the table bits `bits`. -/
def blockQ (v : Nat) (bits : Bool × Bool) : List AStep := ashift v (tinst bits blockT)

/-- The program of a clause on `W` variables with the row `row` of the occurrence table. -/
def clauseQ (W : Nat) (row : Nat → Bool × Bool) : List AStep :=
  headQ ++ ((List.range W).flatMap (fun v => blockQ v (row v)) ++ ashift W tailQ)

/-- The addressed program of the occurrence table `bits` with `M` clauses and `W`
variables. -/
def tableQ (M W : Nat) (bits : Nat → Nat → Bool × Bool) : List AStep :=
  List.replicate W (ins 0) ++
    ((List.range M).flatMap (fun j => clauseQ W (bits j)) ++
      (List.range W).flatMap (fun _ => releaseQ))

/-- The table is satisfiable: some assignment makes a literal true in every clause. -/
def TableSat (M W : Nat) (bits : Nat → Nat → Bool × Bool) : Prop :=
  ∃ a : Nat → Bool, ∀ j, j < M → ∃ v, v < W ∧ litSat (bits j v).1 (bits j v).2 (a v) = true

/-! ## Correctness -/

theorem mem_aexec_assign (W : Nat) (s t : List Bool) :
    t ∈ aexec (List.replicate W (ins 0)) s ↔ ∃ u, u.length = W ∧ t = u ++ s := by
  induction W generalizing s with
  | zero =>
    simp only [List.replicate_zero, aexec_nil, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], rfl, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      rw [List.eq_nil_of_length_eq_zero hu]; rfl
  | succ W ih =>
    simp only [List.replicate_succ, aexec_cons, List.mem_flatMap]
    have happ : (ins 0).apply s = [false :: s, true :: s] := by
      have := AStep.apply_ins [] s
      simpa using this
    rw [happ]
    constructor
    · rintro ⟨m, hm, h⟩
      rw [ih] at h
      obtain ⟨u, hu, rfl⟩ := h
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨u ++ [false], by simp [hu], by simp⟩
      · rw [List.mem_singleton] at hm; subst hm
        exact ⟨u ++ [true], by simp [hu], by simp⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨u', x, rfl⟩ : ∃ u' x, u = u' ++ [x] := by
        have hne : u ≠ [] := by intro h; subst h; simp at hu
        exact ⟨u.dropLast, u.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
      refine ⟨x :: s, by cases x <;> simp, ?_⟩
      rw [ih]
      exact ⟨u', by simpa using hu, by simp⟩

/-- The blocks of the first `k` variables move the accumulator behind them; it keeps its
value or, if one of their literals occurs in the clause and is true, may become `1`. -/
theorem mem_aexec_blocks (row : Nat → Bool × Bool) (w : List Bool) (a₀ : Bool) (k : Nat)
    (hk : k ≤ w.length) (t : List Bool) :
    t ∈ aexec ((List.range k).flatMap (fun v => blockQ v (row v))) (a₀ :: w) ↔
      ∃ x, t = w.take k ++ x :: w.drop k ∧
        (x = a₀ ∨ (x = true ∧ ∃ v, v < k ∧ litSat (row v).1 (row v).2 (w.getD v false) = true)) := by
  induction k generalizing t with
  | zero =>
    simp only [List.range_zero, List.flatMap_nil, aexec_nil, List.mem_singleton, List.take_zero,
      List.drop_zero, List.nil_append, Nat.not_lt_zero, false_and, exists_false, and_false,
      or_false]
    constructor
    · rintro rfl; exact ⟨a₀, rfl, rfl⟩
    · rintro ⟨x, rfl, rfl⟩; rfl
  | succ k ih =>
    have hk' : k < w.length := by omega
    rw [List.range_succ, List.flatMap_append, mem_aexec_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hsplit : w.drop k = w[k] :: w.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons hk']
    have hget : w.getD k false = w[k] := by
      simp [List.getD, List.getElem?_eq_getElem hk']
    have hlen : (w.take k).length = k := by rw [List.length_take]; omega
    -- the block of the variable `k` on a string with the accumulator before it
    have hblock : ∀ x : Bool, aexec (blockQ k (row k)) (w.take k ++ x :: w.drop k) =
        if litSat (row k).1 (row k).2 w[k] = true then
          [w.take (k + 1) ++ x :: w.drop (k + 1), w.take (k + 1) ++ true :: w.drop (k + 1)]
        else [w.take (k + 1) ++ x :: w.drop (k + 1)] := by
      intro x
      have hw := aexec_window (tinst (row k) blockT) (w.take k) [x, w[k]] (w.drop (k + 1))
        (blockT_fits (row k))
      rw [hlen] at hw
      have htake : w.take (k + 1) = w.take k ++ [w[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk']; rfl
      unfold blockQ
      rw [hsplit, htake]
      have e1 : w.take k ++ x :: w[k] :: w.drop (k + 1) =
          w.take k ++ [x, w[k]] ++ w.drop (k + 1) := by simp
      rw [e1, hw, show row k = ((row k).1, (row k).2) from rfl, blockT_window]
      by_cases hl : litSat (row k).1 (row k).2 w[k] = true
      · rw [ite_eq_left hl, ite_eq_left hl]
        simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
          List.nil_append]
      · rw [ite_eq_right hl, ite_eq_right hl]
        simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
          List.nil_append]
    constructor
    · rintro ⟨m, hm, h⟩
      rw [ih (by omega)] at hm
      obtain ⟨x, rfl, hx⟩ := hm
      rw [hblock] at h
      by_cases hl : litSat (row k).1 (row k).2 w[k] = true
      · rw [ite_eq_left hl] at h
        rcases List.mem_cons.mp h with rfl | h
        · refine ⟨x, rfl, ?_⟩
          rcases hx with hx | ⟨hx, v, hv, hlv⟩
          · exact Or.inl hx
          · exact Or.inr ⟨hx, v, by omega, hlv⟩
        · rw [List.mem_singleton] at h; subst h
          exact ⟨true, rfl, Or.inr ⟨rfl, k, by omega, by rw [hget]; exact hl⟩⟩
      · rw [ite_eq_right hl, List.mem_singleton] at h
        subst h
        refine ⟨x, rfl, ?_⟩
        rcases hx with hx | ⟨hx, v, hv, hlv⟩
        · exact Or.inl hx
        · exact Or.inr ⟨hx, v, by omega, hlv⟩
    · rintro ⟨x, rfl, hx⟩
      by_cases hl : litSat (row k).1 (row k).2 w[k] = true
      · -- the accumulator may become one at the variable `k`
        rcases hx with hx | ⟨hx, v, hv, hlv⟩
        · refine ⟨w.take k ++ a₀ :: w.drop k, (ih (by omega) _).mpr ⟨a₀, rfl, Or.inl rfl⟩, ?_⟩
          rw [hblock, ite_eq_left hl, hx]; simp
        · subst hx
          refine ⟨w.take k ++ a₀ :: w.drop k, (ih (by omega) _).mpr ⟨a₀, rfl, Or.inl rfl⟩, ?_⟩
          rw [hblock, ite_eq_left hl]; simp
      · rcases hx with hx | ⟨hx, v, hv, hlv⟩
        · refine ⟨w.take k ++ a₀ :: w.drop k, (ih (by omega) _).mpr ⟨a₀, rfl, Or.inl rfl⟩, ?_⟩
          rw [hblock, ite_eq_right hl, hx]; simp
        · subst hx
          have hvk : v < k := by
            rcases Nat.lt_or_ge v k with h | h
            · exact h
            · have : v = k := by omega
              subst this
              rw [hget] at hlv
              exact absurd hlv hl
          refine ⟨w.take k ++ true :: w.drop k,
            (ih (by omega) _).mpr ⟨true, rfl, Or.inr ⟨rfl, v, hvk, hlv⟩⟩, ?_⟩
          rw [hblock, ite_eq_right hl]; simp

/-- The program of a clause leaves the assignment unchanged, and it can be carried out exactly
if a literal of the clause is true. -/
theorem mem_aexec_clauseQ (row : Nat → Bool × Bool) (w t : List Bool) :
    t ∈ aexec (clauseQ w.length row) w ↔
      t = w ∧ ∃ v, v < w.length ∧ litSat (row v).1 (row v).2 (w.getD v false) = true := by
  unfold clauseQ
  rw [mem_aexec_append]
  have hhead : aexec headQ w = [false :: w] := by
    have := aexec_append_right headQ [] w headQ_fits
    simpa [headQ_window] using this
  simp only [hhead, List.mem_singleton, exists_eq_left, mem_aexec_append]
  have htail : ∀ x : Bool, aexec (ashift w.length tailQ) (w ++ [x]) =
      if x = true then [w] else [] := by
    intro x
    have := aexec_window tailQ w [x] [] tailQ_fits
    rw [List.append_nil] at this
    rw [this, tailQ_window]
    cases x <;> simp
  constructor
  · rintro ⟨m, hm, h⟩
    rw [mem_aexec_blocks row w false w.length (Nat.le_refl _)] at hm
    obtain ⟨x, rfl, hx⟩ := hm
    rw [List.take_length, List.drop_length, htail] at h
    cases x with
    | false => simp at h
    | true =>
      simp only [ite_true, List.mem_singleton] at h
      rcases hx with hx | ⟨_, v, hv, hlv⟩
      · cases hx
      · exact ⟨h, v, hv, hlv⟩
  · rintro ⟨rfl, v, hv, hlv⟩
    refine ⟨t ++ [true], ?_, ?_⟩
    · rw [mem_aexec_blocks row t false t.length (Nat.le_refl _)]
      exact ⟨true, by rw [List.take_length, List.drop_length], Or.inr ⟨rfl, v, hv, hlv⟩⟩
    · rw [htail]; simp

theorem aexec_release (w : List Bool) :
    aexec ((List.range w.length).flatMap (fun _ => releaseQ)) w = [[]] := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hconst : ∀ n : Nat, (List.range n).flatMap (fun _ => releaseQ) =
        (List.replicate n releaseQ).flatten := by
      intro n
      induction n with
      | zero => rfl
      | succ n ihn => rw [List.range_succ, List.flatMap_append, ihn, List.replicate_succ']; simp
    rw [hconst] at ih ⊢
    rw [List.length_cons, List.replicate_succ, List.flatten_cons, aexec_append]
    have hrel : aexec releaseQ (x :: w) = [w] := by
      have := aexec_append_right releaseQ [x] w releaseQ_fits
      simpa [releaseQ_window] using this
    rw [hrel]
    simpa using ih

/-- **The program of a table accepts exactly if the table is satisfiable.** -/
theorem aaccepts_tableQ_iff (M W : Nat) (bits : Nat → Nat → Bool × Bool) :
    AAccepts (tableQ M W bits) ↔ TableSat M W bits := by
  unfold AAccepts tableQ
  rw [mem_aexec_append]
  simp only [mem_aexec_assign, List.append_nil, mem_aexec_append]
  -- the clauses keep the assignment and check it
  have hclauses : ∀ (k : Nat) (w t : List Bool), w.length = W →
      (t ∈ aexec ((List.range k).flatMap (fun j => clauseQ W (bits j))) w ↔
        t = w ∧ ∀ j, j < k → ∃ v, v < W ∧
          litSat (bits j v).1 (bits j v).2 (w.getD v false) = true) := by
    intro k
    induction k with
    | zero =>
      intro w t _
      simp only [List.range_zero, List.flatMap_nil, aexec_nil, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
      · rintro ⟨rfl, _⟩; rfl
    | succ k ih =>
      intro w t hw
      rw [List.range_succ, List.flatMap_append, mem_aexec_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      constructor
      · rintro ⟨m, hm, h⟩
        rw [ih w m hw] at hm
        obtain ⟨rfl, hall⟩ := hm
        rw [← hw, mem_aexec_clauseQ] at h
        obtain ⟨rfl, v, hv, hlv⟩ := h
        refine ⟨rfl, fun j hj => ?_⟩
        rcases Nat.lt_or_ge j k with hjk | hjk
        · exact hall j hjk
        · have : j = k := by omega
          subst this
          exact ⟨v, hw ▸ hv, hlv⟩
      · rintro ⟨rfl, hall⟩
        refine ⟨t, (ih t t hw).mpr ⟨rfl, fun j hj => hall j (by omega)⟩, ?_⟩
        rw [← hw, mem_aexec_clauseQ]
        obtain ⟨v, hv, hlv⟩ := hall k (by omega)
        exact ⟨rfl, v, hw ▸ hv, hlv⟩
  constructor
  · rintro ⟨w, ⟨u, hu, hwu⟩, m, hm, _⟩
    rw [hwu, hclauses M u m hu] at hm
    exact ⟨fun v => u.getD v false, hm.2⟩
  · rintro ⟨a, ha⟩
    let w := (List.range W).map a
    have hw : w.length = W := by simp [w]
    have hget : ∀ v, v < W → w.getD v false = a v := by
      intro v hv
      simp [w, List.getD, hv]
    refine ⟨w, ⟨w, hw, rfl⟩, w, ?_, ?_⟩
    · rw [hclauses M w w hw]
      refine ⟨rfl, fun j hj => ?_⟩
      obtain ⟨v, hv, hlv⟩ := ha j hj
      exact ⟨v, hv, by rw [hget v hv]; exact hlv⟩
    · rw [← hw, aexec_release]; simp

end Tiling
