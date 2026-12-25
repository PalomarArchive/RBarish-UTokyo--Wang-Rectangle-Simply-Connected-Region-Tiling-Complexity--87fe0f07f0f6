module

public import Tiling.Rewriting.Basic
import Lean.Elab.Tactic.Omega

/-!
# Programs with addresses

An addressed step acts at a position `i` of the string, counted from `0` at the left end: it
inserts a bit of free value, duplicates a bit, or deletes a block of two or three bits in
which some letter equals a prescribed bit. The results of a step, and of a program, are
computed as lists, so that small programs can be evaluated.
-/

@[expose] public section

namespace Tiling

/-- An addressed step.

* `ins i`: `uv → uxv` with `|u| = i`; a bit `x` of free value is inserted at position `i`.
* `dup i`: `uxv → uxxv` with `|u| = i`; the bit at position `i` is duplicated.
* `del i long b`: `ugv → uv` with `|u| = i` and `|g| = 2` (`long = false`) or `3`, if some
  letter of `g` equals `b`; the block `g` is deleted. -/
inductive AStep where
  | ins (i : Nat)
  | dup (i : Nat)
  | del (i : Nat) (long : Bool) (b : Bool)
  deriving DecidableEq, Repr

/-- The length of the block that a deleting step removes. -/
def blockLen (long : Bool) : Nat := if long then 3 else 2

namespace AStep

/-- The address of a step. -/
def addr : AStep → Nat
  | ins i => i
  | dup i => i
  | del i _ _ => i

/-- The number of letters that the step needs at its address. -/
def need : AStep → Nat
  | ins _ => 0
  | dup _ => 1
  | del _ long _ => blockLen long

/-- The step can act on strings of length `n`. -/
def fits (σ : AStep) (n : Nat) : Bool := decide (σ.addr + σ.need ≤ n)

theorem fits_iff (σ : AStep) (n : Nat) : σ.fits n = true ↔ σ.addr + σ.need ≤ n := by
  simp [fits]

/-- The length of the string after the step, for a string of length `n`. -/
def next : AStep → Nat → Nat
  | ins _, n => n + 1
  | dup _, n => n + 1
  | del _ long _, n => n - blockLen long

/-- The strings that the step can produce from `s`. -/
def apply : AStep → List Bool → List (List Bool)
  | ins i, s =>
    if i ≤ s.length then [s.take i ++ false :: s.drop i, s.take i ++ true :: s.drop i] else []
  | dup i, s =>
    match s[i]? with
    | some x => [s.take i ++ x :: s.drop i]
    | none => []
  | del i long b, s =>
    if i + blockLen long ≤ s.length ∧ b ∈ (s.drop i).take (blockLen long) then
      [s.take i ++ s.drop (i + blockLen long)]
    else []

/-- Move the address of a step `j` positions to the right. -/
def shift (j : Nat) : AStep → AStep
  | ins i => ins (j + i)
  | dup i => dup (j + i)
  | del i long b => del (j + i) long b

@[simp] theorem shift_addr (j : Nat) (σ : AStep) : (σ.shift j).addr = j + σ.addr := by
  cases σ <;> rfl

@[simp] theorem shift_need (j : Nat) (σ : AStep) : (σ.shift j).need = σ.need := by
  cases σ <;> rfl

theorem apply_ins (u v : List Bool) :
    (ins u.length).apply (u ++ v) = [u ++ false :: v, u ++ true :: v] := by
  simp [apply]

theorem apply_dup (u : List Bool) (x : Bool) (v : List Bool) :
    (dup u.length).apply (u ++ x :: v) = [u ++ x :: x :: v] := by
  simp [apply]

theorem apply_del (u g v : List Bool) (long : Bool) (b : Bool) (hg : g.length = blockLen long) :
    (del u.length long b).apply (u ++ g ++ v) = if b ∈ g then [u ++ v] else [] := by
  have h1 : u.length + blockLen long ≤ (u ++ g ++ v).length := by
    simp [List.length_append, hg]
  have h2 : ((u ++ g ++ v).drop u.length).take (blockLen long) = g := by
    rw [List.append_assoc, List.drop_left, ← hg, List.take_left]
  have h3 : (u ++ g ++ v).take u.length = u := by
    rw [List.append_assoc, List.take_left]
  have h4 : (u ++ g ++ v).drop (u.length + blockLen long) = v := by
    rw [← hg, ← List.length_append, List.drop_left]
  simp only [apply, h1, h2, h3, h4, true_and]

/-- The length of every result. -/
theorem length_of_mem_apply {σ : AStep} {s t : List Bool} (h : t ∈ σ.apply s) :
    t.length = σ.next s.length ∧ σ.fits s.length = true := by
  cases σ with
  | ins i =>
    simp only [apply] at h
    by_cases hi : i ≤ s.length
    · rw [ite_eq_left hi] at h
      have hl : ∀ x : Bool, (s.take i ++ x :: s.drop i).length = s.length + 1 := by
        intro x
        simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
        omega
      refine ⟨?_, (fits_iff _ _).mpr (by simp only [addr, need]; omega)⟩
      rcases List.mem_cons.mp h with rfl | h
      · exact hl false
      · rw [List.mem_singleton] at h; subst h; exact hl true
    · rw [ite_eq_right hi] at h; simp at h
  | dup i =>
    simp only [apply] at h
    rcases hx : s[i]? with _ | x
    · rw [hx] at h; simp at h
    · rw [hx] at h
      have hi : i < s.length := by
        rcases Nat.lt_or_ge i s.length with h' | h'
        · exact h'
        · rw [List.getElem?_eq_none h'] at hx; cases hx
      refine ⟨?_, (fits_iff _ _).mpr (by simp only [addr, need]; omega)⟩
      rw [List.mem_singleton] at h; subst h
      simp only [List.length_append, List.length_take, List.length_cons, List.length_drop, next]
      omega
  | del i long b =>
    simp only [apply] at h
    by_cases hi : i + blockLen long ≤ s.length ∧ b ∈ (s.drop i).take (blockLen long)
    · rw [ite_eq_left hi] at h
      refine ⟨?_, (fits_iff _ _).mpr (by simp only [addr, need]; omega)⟩
      rw [List.mem_singleton] at h; subst h
      simp only [List.length_append, List.length_take, List.length_drop, next]
      omega
    · rw [ite_eq_right hi] at h; simp at h

/-- Shifting the address by the length of a prefix lets the step act behind that prefix. -/
theorem apply_shift (σ : AStep) (u s : List Bool) :
    (σ.shift u.length).apply (u ++ s) = (σ.apply s).map (u ++ ·) := by
  cases σ with
  | ins i =>
    simp only [shift, apply, List.length_append, Nat.add_le_add_iff_left]
    split
    · next hi =>
      simp [List.take_append, List.drop_append, List.take_of_length_le, List.drop_of_length_le]
    · rfl
  | dup i =>
    simp only [shift, apply]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    cases s[i]? with
    | none => rfl
    | some x =>
      simp [List.take_append, List.drop_append, List.take_of_length_le, List.drop_of_length_le]
  | del i long b =>
    simp only [shift, apply, List.length_append]
    have e1 : (u ++ s).drop (u.length + i) = s.drop i := by
      rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left]
    have e2 : (u ++ s).drop (u.length + i + blockLen long) = s.drop (i + blockLen long) := by
      rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append]
      congr 1; omega
    have e3 : (u ++ s).take (u.length + i) = u ++ s.take i := by
      rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
    rw [e1, e2, e3]
    by_cases h : i + blockLen long ≤ s.length ∧ b ∈ (s.drop i).take (blockLen long)
    · have h' : u.length + i + blockLen long ≤ u.length + s.length ∧
          b ∈ (s.drop i).take (blockLen long) := ⟨by omega, h.2⟩
      simp [h, h', List.append_assoc]
    · have h' : ¬ (u.length + i + blockLen long ≤ u.length + s.length ∧
          b ∈ (s.drop i).take (blockLen long)) := fun hh => h ⟨by omega, hh.2⟩
      simp [h, h']

/-- A step that fits in a prefix acts on that prefix alone. -/
theorem apply_append (σ : AStep) (p r : List Bool) (h : σ.fits p.length = true) :
    σ.apply (p ++ r) = (σ.apply p).map (· ++ r) := by
  simp only [fits, decide_eq_true_eq] at h
  cases σ with
  | ins i =>
    simp only [addr, need, Nat.add_zero] at h
    have h' : i ≤ (p ++ r).length := by simp [List.length_append]; omega
    simp only [apply, h, h', ite_true, List.map_cons, List.map_nil]
    rw [List.take_append_of_le_length h, List.drop_append_of_le_length h]
    simp [List.append_assoc]
  | dup i =>
    simp only [addr, need] at h
    have hi : i < p.length := by omega
    simp only [apply]
    rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
    simp only [List.map_cons, List.map_nil]
    rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
    simp [List.append_assoc]
  | del i long b =>
    simp only [addr, need] at h
    simp only [apply]
    have e1 : ((p ++ r).drop i).take (blockLen long) = (p.drop i).take (blockLen long) := by
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
      rw [List.length_drop]; omega
    have e2 : (p ++ r).take i = p.take i := List.take_append_of_le_length (by omega)
    have e3 : (p ++ r).drop (i + blockLen long) = p.drop (i + blockLen long) ++ r :=
      List.drop_append_of_le_length h
    rw [e1, e2, e3]
    have hl : i + blockLen long ≤ p.length + r.length := by omega
    by_cases hb : b ∈ (p.drop i).take (blockLen long)
    · simp [h, hl, hb, List.length_append, List.append_assoc]
    · simp [hb]

end AStep

theorem flatMap_congr_mem {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a (List.mem_cons_self ..),
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- The strings that an addressed program can produce from `s`. -/
def aexec : List AStep → List Bool → List (List Bool)
  | [], s => [s]
  | σ :: Q, s => (σ.apply s).flatMap (aexec Q)

/-- All steps of the program fit, starting with strings of length `n`. -/
def afits : List AStep → Nat → Bool
  | [], _ => true
  | σ :: Q, n => σ.fits n && afits Q (σ.next n)

/-- The length of the strings after the program, starting with strings of length `n`. -/
def alen : List AStep → Nat → Nat
  | [], n => n
  | σ :: Q, n => alen Q (σ.next n)

/-- Move all addresses of a program `j` positions to the right. -/
def ashift (j : Nat) (Q : List AStep) : List AStep := Q.map (AStep.shift j)

@[simp] theorem aexec_nil (s : List Bool) : aexec [] s = [s] := rfl

theorem aexec_cons (σ : AStep) (Q : List AStep) (s : List Bool) :
    aexec (σ :: Q) s = (σ.apply s).flatMap (aexec Q) := rfl

theorem aexec_append (Q Q' : List AStep) (s : List Bool) :
    aexec (Q ++ Q') s = (aexec Q s).flatMap (aexec Q') := by
  induction Q generalizing s with
  | nil => simp [aexec]
  | cons σ Q ih =>
    simp only [List.cons_append, aexec_cons, List.flatMap_assoc]
    congr 1
    funext t
    exact ih t

theorem mem_aexec_append {Q Q' : List AStep} {s t : List Bool} :
    t ∈ aexec (Q ++ Q') s ↔ ∃ u, u ∈ aexec Q s ∧ t ∈ aexec Q' u := by
  rw [aexec_append, List.mem_flatMap]

theorem afits_append (Q Q' : List AStep) (n : Nat) :
    afits (Q ++ Q') n = (afits Q n && afits Q' (alen Q n)) := by
  induction Q generalizing n with
  | nil => simp [afits, alen]
  | cons σ Q ih => simp [afits, alen, ih, Bool.and_assoc]

theorem alen_append (Q Q' : List AStep) (n : Nat) :
    alen (Q ++ Q') n = alen Q' (alen Q n) := by
  induction Q generalizing n with
  | nil => rfl
  | cons σ Q ih => simp [alen, ih]

/-- The length of every result of a program. -/
theorem length_of_mem_aexec {Q : List AStep} {s t : List Bool} (h : t ∈ aexec Q s) :
    t.length = alen Q s.length := by
  induction Q generalizing s with
  | nil => simp only [aexec, List.mem_singleton] at h; subst h; rfl
  | cons σ Q ih =>
    rw [aexec_cons, List.mem_flatMap] at h
    obtain ⟨u, hu, ht⟩ := h
    rw [ih ht, (AStep.length_of_mem_apply hu).1]
    rfl

/-- A shifted program acts behind a prefix of the corresponding length. -/
theorem aexec_shift (Q : List AStep) (u s : List Bool) :
    aexec (ashift u.length Q) (u ++ s) = (aexec Q s).map (u ++ ·) := by
  induction Q generalizing s with
  | nil => rfl
  | cons σ Q ih =>
    simp only [ashift, List.map_cons, aexec_cons, AStep.apply_shift, List.flatMap_map,
      List.map_flatMap]
    congr 1
    funext t
    exact ih t

theorem aexec_shift' (j : Nat) (Q : List AStep) (u s : List Bool) (hj : u.length = j) :
    aexec (ashift j Q) (u ++ s) = (aexec Q s).map (u ++ ·) := by
  subst hj; exact aexec_shift Q u s

/-- A program all of whose steps fit in a prefix acts on that prefix alone. -/
theorem aexec_append_right (Q : List AStep) (p r : List Bool) (h : afits Q p.length = true) :
    aexec Q (p ++ r) = (aexec Q p).map (· ++ r) := by
  induction Q generalizing p with
  | nil => rfl
  | cons σ Q ih =>
    simp only [afits, Bool.and_eq_true] at h
    simp only [aexec_cons, AStep.apply_append σ p r h.1, List.flatMap_map, List.map_flatMap]
    apply flatMap_congr_mem
    intro q hq
    apply ih
    rw [(AStep.length_of_mem_apply hq).1]
    exact h.2

/-- A program that fits in a window of length `k` acts on that window alone, with any letters
before and behind it. -/
theorem aexec_window (Q : List AStep) (u p r : List Bool) (h : afits Q p.length = true) :
    aexec (ashift u.length Q) (u ++ p ++ r) = (aexec Q p).map (fun q => u ++ q ++ r) := by
  rw [List.append_assoc, aexec_shift, aexec_append_right Q p r h, List.map_map]
  apply List.map_congr_left
  intro q _
  simp [List.append_assoc]

theorem afits_shift (j : Nat) (Q : List AStep) (n : Nat) :
    afits (ashift j Q) (j + n) = afits Q n := by
  induction Q generalizing n with
  | nil => rfl
  | cons σ Q ih =>
    simp only [ashift, List.map_cons, afits]
    have h1 : (σ.shift j).fits (j + n) = σ.fits n := by
      simp only [AStep.fits, AStep.shift_addr, AStep.shift_need]
      apply decide_eq_decide.mpr
      omega
    by_cases hf : σ.fits n = true
    · have h2 : (σ.shift j).next (j + n) = j + σ.next n := by
        simp only [AStep.fits, decide_eq_true_eq] at hf
        cases σ <;> simp only [AStep.shift, AStep.next, AStep.addr, AStep.need] at hf ⊢ <;> omega
      rw [h1, h2]
      exact congrArg _ (ih (σ.next n))
    · rw [h1]
      simp [hf]

theorem alen_shift (j : Nat) (Q : List AStep) (n : Nat) (h : afits Q n = true) :
    alen (ashift j Q) (j + n) = j + alen Q n := by
  induction Q generalizing n with
  | nil => rfl
  | cons σ Q ih =>
    simp only [afits, Bool.and_eq_true] at h
    simp only [ashift, List.map_cons, alen]
    have h2 : (σ.shift j).next (j + n) = j + σ.next n := by
      have hf := h.1
      simp only [AStep.fits, decide_eq_true_eq] at hf
      cases σ <;> simp only [AStep.shift, AStep.next, AStep.addr, AStep.need] at hf ⊢ <;> omega
    rw [h2]
    exact ih (σ.next n) h.2

/-- Fitting is monotone in the length of the string. -/
theorem afits_add (Q : List AStep) (n k : Nat) (h : afits Q n = true) :
    afits Q (n + k) = true ∧ alen Q (n + k) = alen Q n + k := by
  induction Q generalizing n with
  | nil => exact ⟨rfl, rfl⟩
  | cons σ Q ih =>
    simp only [afits, Bool.and_eq_true] at h
    have hf := h.1
    simp only [AStep.fits, decide_eq_true_eq] at hf
    have h1 : σ.fits (n + k) = true := by
      simp only [AStep.fits, decide_eq_true_eq]; omega
    have h2 : σ.next (n + k) = σ.next n + k := by
      cases σ <;> simp only [AStep.next, AStep.addr, AStep.need] at hf ⊢ <;> omega
    simp only [afits, alen, h1, h2, Bool.true_and]
    exact ih (σ.next n) h.2

end Tiling
