module

public import Tiling.Rewriting.Addressed
import Lean.Elab.Tactic.Omega

/-!
# Sweeps

An addressed step is replaced by steps that act only at the two ends of the string. The
string carries one additional bit at its right end, the spare bit, which is appended first and
never deleted. A sweep rotates the whole string once, rotates the letters before the address
to the right end, carries out the step at the left end, and rotates the remaining letters.
-/

@[expose] public section

namespace Tiling

/-- The step at the left end that corresponds to an addressed step. -/
def AStep.front : AStep → Step
  | .ins _ => .append
  | .dup _ => .duplicate
  | .del _ long b => .matchDelete long b

/-- The sweep of the addressed step `σ` on strings of length `n` (not counting the spare
bit). -/
def sweep (n : Nat) (σ : AStep) : List Step :=
  List.replicate (n + 1) .rotate ++ (List.replicate σ.addr .rotate ++
    (σ.front :: List.replicate (n + 1 - σ.addr - σ.need) .rotate))

/-- The sweeps of the steps of an addressed program, starting with strings of length `n`. -/
def sweeps : Nat → List AStep → List Step
  | _, [] => []
  | n, σ :: Q => sweep n σ ++ sweeps (σ.next n) Q

/-- The swept program of an addressed program: append the spare bit, then sweep every
step. -/
def swept (Q : List AStep) : List Step :=
  .append :: sweeps 0 Q

/-- A sweep carries out its addressed step on the string before the spare bit. -/
theorem runs_sweep (σ : AStep) (w : List Bool) (z : Bool) (t : List Bool)
    (hfit : σ.fits w.length = true) :
    Runs (sweep w.length σ) (w ++ [z]) t ↔ ∃ w', w' ∈ σ.apply w ∧ t = w' ++ [z] := by
  rw [AStep.fits_iff] at hfit
  unfold sweep
  rw [runs_append_iff]
  have hrev : ∀ m, Runs (List.replicate (w.length + 1) .rotate) (w ++ [z]) m ↔ m = w ++ [z] := by
    intro m
    have := runs_rotations' (w.length + 1) (w ++ [z]) [] m (by simp)
    simpa using this
  simp only [hrev, exists_eq_left]
  -- split the string at the address
  obtain ⟨u, v, hw, hu⟩ : ∃ u v, w = u ++ v ∧ u.length = σ.addr :=
    ⟨w.take σ.addr, w.drop σ.addr, (List.take_append_drop _ _).symm, by
      rw [List.length_take]; omega⟩
  subst hw
  rw [List.length_append] at hfit ⊢
  rw [runs_append_iff]
  have hrot : ∀ m, Runs (List.replicate σ.addr .rotate) (u ++ v ++ [z]) m ↔
      m = v ++ [z] ++ u := by
    intro m
    have := runs_rotations' σ.addr u (v ++ [z]) m hu
    simpa [List.append_assoc] using this
  simp only [hrot, exists_eq_left, runs_cons_iff]
  cases σ with
  | ins i =>
    simp only [AStep.addr] at hu
    subst hu
    simp only [AStep.front, AStep.need, AStep.addr, rule_append_iff]
    rw [AStep.apply_ins]
    have hlen : u.length + v.length + 1 - u.length - 0 = (v ++ [z]).length := by
      simp; omega
    constructor
    · rintro ⟨m, ⟨x, rfl⟩, h⟩
      rw [hlen, List.append_assoc, runs_rotations] at h
      subst h
      cases x
      · exact ⟨u ++ false :: v, by simp, by simp [List.append_assoc]⟩
      · exact ⟨u ++ true :: v, by simp, by simp [List.append_assoc]⟩
    · rintro ⟨w', hw', rfl⟩
      have hx : ∃ x, w' = u ++ x :: v := by
        rcases List.mem_cons.mp hw' with rfl | h
        · exact ⟨false, rfl⟩
        · rw [List.mem_singleton] at h; exact ⟨true, h⟩
      obtain ⟨x, rfl⟩ := hx
      refine ⟨v ++ [z] ++ u ++ [x], ⟨x, rfl⟩, ?_⟩
      rw [hlen, List.append_assoc, runs_rotations]
      simp [List.append_assoc]
  | dup i =>
    simp only [AStep.addr] at hu
    subst hu
    simp only [AStep.addr, AStep.need] at hfit
    simp only [AStep.front, AStep.need, AStep.addr, rule_duplicate_iff]
    obtain ⟨x, v', rfl⟩ : ∃ x v', v = x :: v' := by
      cases v with
      | nil => simp only [List.length_nil] at hfit; omega
      | cons x v' => exact ⟨x, v', rfl⟩
    rw [AStep.apply_dup]
    have hlen : u.length + (x :: v').length + 1 - u.length - 1 = (v' ++ [z]).length := by
      simp only [List.length_cons, List.length_append, List.length_nil]; omega
    constructor
    · rintro ⟨m, ⟨y, r, hs, rfl⟩, h⟩
      simp only [List.cons_append, List.cons.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      rw [hlen, List.append_assoc, runs_rotations] at h
      subst h
      exact ⟨u ++ x :: x :: v', by simp, by simp [List.append_assoc]⟩
    · rintro ⟨w', hw', rfl⟩
      rw [List.mem_singleton] at hw'
      subst hw'
      refine ⟨v' ++ [z] ++ u ++ [x, x], ⟨x, v' ++ [z] ++ u, by simp, by simp⟩, ?_⟩
      rw [hlen, List.append_assoc, runs_rotations]
      simp [List.append_assoc]
  | del i long b =>
    simp only [AStep.addr] at hu
    subst hu
    simp only [AStep.addr, AStep.need] at hfit
    simp only [AStep.front, AStep.need, AStep.addr]
    -- split off the block
    obtain ⟨g, v', hv, hg⟩ : ∃ g v', v = g ++ v' ∧ g.length = blockLen long :=
      ⟨v.take (blockLen long), v.drop (blockLen long), (List.take_append_drop _ _).symm, by
        rw [List.length_take]; omega⟩
    subst hv
    have happ := AStep.apply_del u g v' long b hg
    rw [← List.append_assoc, happ]
    have hlen : u.length + (g ++ v').length + 1 - u.length - blockLen long =
        (v' ++ [z]).length := by
      simp [hg]; omega
    rw [hlen]
    cases long with
    | false =>
      simp only [blockLen, Bool.false_eq_true, ite_false] at hg
      obtain ⟨g₁, g₂, rfl⟩ : ∃ g₁ g₂, g = [g₁, g₂] := by
        match g, hg with
        | [g₁, g₂], _ => exact ⟨g₁, g₂, rfl⟩
      simp only [rule_matchTwo_iff]
      constructor
      · rintro ⟨m, ⟨a, c, hs, hc⟩, h⟩
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        rw [runs_rotations] at h
        subst h
        have hb : b ∈ [g₁, g₂] := by
          rcases hc with h | h
          · simp [h]
          · simp [h]
        refine ⟨u ++ v', by simp [hb], by simp [List.append_assoc]⟩
      · rintro ⟨w', hw', rfl⟩
        by_cases hb : b ∈ [g₁, g₂]
        · rw [ite_eq_left hb, List.mem_singleton] at hw'
          subst hw'
          refine ⟨v' ++ [z] ++ u, ⟨g₁, g₂, by simp, ?_⟩, ?_⟩
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
            rcases hb with h | h
            · exact Or.inl h.symm
            · exact Or.inr h.symm
          · rw [runs_rotations, List.append_assoc]
        · rw [ite_eq_right hb] at hw'
          simp at hw'
    | true =>
      simp only [blockLen, ite_true] at hg
      obtain ⟨g₁, g₂, g₃, rfl⟩ : ∃ g₁ g₂ g₃, g = [g₁, g₂, g₃] := by
        match g, hg with
        | [g₁, g₂, g₃], _ => exact ⟨g₁, g₂, g₃, rfl⟩
      simp only [rule_matchThree_iff]
      constructor
      · rintro ⟨m, ⟨a, c, d, hs, hc⟩, h⟩
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
        rw [runs_rotations] at h
        subst h
        have hb : b ∈ [g₁, g₂, g₃] := by
          rcases hc with h | h | h
          · simp [h]
          · simp [h]
          · simp [h]
        refine ⟨u ++ v', by simp [hb], by simp [List.append_assoc]⟩
      · rintro ⟨w', hw', rfl⟩
        by_cases hb : b ∈ [g₁, g₂, g₃]
        · rw [ite_eq_left hb, List.mem_singleton] at hw'
          subst hw'
          refine ⟨v' ++ [z] ++ u, ⟨g₁, g₂, g₃, by simp, ?_⟩, ?_⟩
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
            rcases hb with h | h | h
            · exact Or.inl h.symm
            · exact Or.inr (Or.inl h.symm)
            · exact Or.inr (Or.inr h.symm)
          · rw [runs_rotations, List.append_assoc]
        · rw [ite_eq_right hb] at hw'
          simp at hw'

/-- The sweeps of a program carry out the program on the string before the spare bit. -/
theorem runs_sweeps (Q : List AStep) (w : List Bool) (z : Bool) (t : List Bool)
    (hfit : afits Q w.length = true) :
    Runs (sweeps w.length Q) (w ++ [z]) t ↔ ∃ w', w' ∈ aexec Q w ∧ t = w' ++ [z] := by
  induction Q generalizing w with
  | nil =>
    simp only [sweeps, runs_nil_iff, aexec_nil, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨w, rfl, rfl⟩
    · rintro ⟨w', rfl, rfl⟩; rfl
  | cons σ Q ih =>
    simp only [afits, Bool.and_eq_true] at hfit
    simp only [sweeps, runs_append_iff, aexec_cons, List.mem_flatMap]
    constructor
    · rintro ⟨m, hm, h⟩
      rw [runs_sweep σ w z m hfit.1] at hm
      obtain ⟨w₁, hw₁, rfl⟩ := hm
      have hl := (AStep.length_of_mem_apply hw₁).1
      rw [← hl] at h
      rw [ih w₁ (by rw [hl]; exact hfit.2)] at h
      obtain ⟨w', hw', rfl⟩ := h
      exact ⟨w', ⟨w₁, hw₁, hw'⟩, rfl⟩
    · rintro ⟨w', ⟨w₁, hw₁, hw'⟩, rfl⟩
      have hl := (AStep.length_of_mem_apply hw₁).1
      refine ⟨w₁ ++ [z], (runs_sweep σ w z _ hfit.1).mpr ⟨w₁, hw₁, rfl⟩, ?_⟩
      rw [← hl]
      rw [ih w₁ (by rw [hl]; exact hfit.2)]
      exact ⟨w', hw', rfl⟩

/-- An addressed program accepts if its steps can be carried out starting and ending with the
empty string. -/
def AAccepts (Q : List AStep) : Prop := [] ∈ aexec Q []

/-- An addressed program is fitting: every step is carried out on strings that are long
enough, and the last string is empty. -/
def AFitting (Q : List AStep) : Prop := afits Q 0 = true ∧ alen Q 0 = 0

/-- The swept program of a fitting addressed program is feasible exactly if the addressed
program accepts. -/
theorem feasible_swept_iff (Q : List AStep) (hQ : AFitting Q) :
    Feasible (swept Q) ↔ AAccepts Q := by
  unfold Feasible swept AAccepts
  simp only [runs_cons_iff, rule_append_iff]
  constructor
  · rintro ⟨x, m, ⟨z, rfl⟩, h⟩
    have := (runs_sweeps Q [] z [x] hQ.1).mp h
    obtain ⟨w', hw', he⟩ := this
    have hl := length_of_mem_aexec hw'
    rw [show ([] : List Bool).length = 0 from rfl, hQ.2] at hl
    have : w' = [] := List.eq_nil_of_length_eq_zero hl
    subst this
    exact hw'
  · intro h
    exact ⟨false, [] ++ [false], ⟨false, rfl⟩, (runs_sweeps Q [] false [false] hQ.1).mpr
      ⟨[], h, rfl⟩⟩

end Tiling
