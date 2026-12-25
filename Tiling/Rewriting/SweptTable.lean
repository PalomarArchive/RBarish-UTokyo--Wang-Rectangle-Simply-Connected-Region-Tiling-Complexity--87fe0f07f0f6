module

public import Tiling.Rewriting.Table
import Lean.Elab.Tactic.Omega

/-!
# The swept program of an occurrence table

The addressed program of a table is fitting, so its swept program is feasible exactly if the
table is satisfiable. The swept program is also written as a concatenation of sweeps over the
variables and the clauses, which is the form in which it is emitted by a machine.
-/

@[expose] public section

namespace Tiling

open AStep

theorem ashift_zero (Q : List AStep) : ashift 0 Q = Q := by
  induction Q with
  | nil => rfl
  | cons σ Q ih =>
    simp only [ashift, List.map_cons] at ih ⊢
    rw [ih]
    cases σ <;> simp [AStep.shift]

/-! ## Fitting -/

theorem afits_assign (W n : Nat) :
    afits (List.replicate W (ins 0)) n = true ∧ alen (List.replicate W (ins 0)) n = n + W := by
  induction W generalizing n with
  | zero => exact ⟨rfl, rfl⟩
  | succ W ih =>
    simp only [List.replicate_succ, afits, alen, AStep.fits, AStep.addr, AStep.need, AStep.next]
    obtain ⟨h1, h2⟩ := ih (n + 1)
    refine ⟨by simp [h1], by rw [h2]; omega⟩

/-- A program that fits in a window fits behind `j` letters and before `r` letters. -/
theorem afits_window (Q : List AStep) (k k' j r : Nat) (hf : afits Q k = true)
    (hl : alen Q k = k') :
    afits (ashift j Q) (j + k + r) = true ∧ alen (ashift j Q) (j + k + r) = j + k' + r := by
  obtain ⟨h1, h2⟩ := afits_add Q k r hf
  rw [Nat.add_assoc, afits_shift, alen_shift j Q (k + r) h1, h2, hl]
  exact ⟨h1, by omega⟩

theorem afits_flatMap_range (F : Nat → List AStep) (n k : Nat)
    (h : ∀ v, v < k → afits (F v) n = true ∧ alen (F v) n = n) :
    afits ((List.range k).flatMap F) n = true ∧ alen ((List.range k).flatMap F) n = n := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (fun v hv => h v (by omega))
    obtain ⟨h3, h4⟩ := h k (by omega)
    rw [List.range_succ, List.flatMap_append, afits_append, alen_append, h1, h2]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h3, h4]
    exact ⟨rfl, trivial⟩

theorem afits_blockQ (W v : Nat) (bits : Bool × Bool) (hv : v < W) :
    afits (blockQ v bits) (W + 1) = true ∧ alen (blockQ v bits) (W + 1) = W + 1 := by
  have := afits_window (tinst bits blockT) 2 2 v (W - 1 - v) (blockT_fits bits) (blockT_alen bits)
  rw [show v + 2 + (W - 1 - v) = W + 1 by omega] at this
  exact this

theorem afits_clauseQ (W : Nat) (row : Nat → Bool × Bool) :
    afits (clauseQ W row) W = true ∧ alen (clauseQ W row) W = W := by
  unfold clauseQ
  have hhead := afits_add headQ 0 W headQ_fits
  rw [Nat.zero_add, headQ_alen] at hhead
  have hblocks := afits_flatMap_range (fun v => blockQ v (row v)) (W + 1) W
    (fun v hv => afits_blockQ W v (row v) hv)
  have htail := afits_window tailQ 1 0 W 0 tailQ_fits tailQ_alen
  simp only [Nat.add_zero] at htail
  rw [afits_append, afits_append, alen_append, alen_append, hhead.1, hhead.2,
    show 1 + W = W + 1 by omega, hblocks.1, hblocks.2, htail.1, htail.2]
  exact ⟨rfl, rfl⟩

theorem afits_release (k r : Nat) :
    afits ((List.range k).flatMap (fun _ => releaseQ)) (r + k) = true ∧
      alen ((List.range k).flatMap (fun _ => releaseQ)) (r + k) = r := by
  induction k generalizing r with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (r + 1)
    have h3 := afits_add releaseQ 1 r releaseQ_fits
    rw [releaseQ_alen] at h3
    rw [List.range_succ, List.flatMap_append, afits_append, alen_append,
      show r + (k + 1) = r + 1 + k by omega, h1, h2]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      show r + 1 = 1 + r by omega, h3.1, h3.2]
    exact ⟨rfl, by omega⟩

/-- The addressed program of a table is fitting. -/
theorem afitting_tableQ (M W : Nat) (bits : Nat → Nat → Bool × Bool) :
    AFitting (tableQ M W bits) := by
  unfold AFitting tableQ
  have h1 := afits_assign W 0
  have h2 := afits_flatMap_range (fun j => clauseQ W (bits j)) W M
    (fun j _ => afits_clauseQ W (bits j))
  have h3 := afits_release W 0
  rw [Nat.zero_add] at h1 h3
  rw [afits_append, afits_append, alen_append, alen_append, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  exact ⟨rfl, rfl⟩

/-- **The swept program of a table is feasible exactly if the table is satisfiable.** -/
theorem feasible_swept_tableQ_iff (M W : Nat) (bits : Nat → Nat → Bool × Bool) :
    Feasible (swept (tableQ M W bits)) ↔ TableSat M W bits :=
  (feasible_swept_iff _ (afitting_tableQ M W bits)).trans (aaccepts_tableQ_iff M W bits)

/-! ## The sweeps of the parts -/

theorem sweeps_append (Q Q' : List AStep) (n : Nat) :
    sweeps n (Q ++ Q') = sweeps n Q ++ sweeps (alen Q n) Q' := by
  induction Q generalizing n with
  | nil => rfl
  | cons σ Q ih => simp only [List.cons_append, sweeps, alen, ih, List.append_assoc]

theorem sweeps_flatMap_range (F : Nat → List AStep) (n k : Nat)
    (h : ∀ v, v < k → alen (F v) n = n) :
    sweeps n ((List.range k).flatMap F) = (List.range k).flatMap (fun v => sweeps n (F v)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hl : alen ((List.range k).flatMap F) n = n := by
      clear ih
      induction k with
      | zero => rfl
      | succ k ih' =>
        rw [List.range_succ, List.flatMap_append, alen_append, ih' (fun v hv => h v (by omega))]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact h k (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, sweeps_append,
      ih (fun v hv => h v (by omega)), hl]
    simp

theorem sweeps_assign (W n : Nat) :
    sweeps n (List.replicate W (ins 0)) = (List.range W).flatMap (fun v => sweep (n + v) (ins 0)) := by
  induction W generalizing n with
  | zero => rfl
  | succ W ih =>
    rw [List.replicate_succ, sweeps, AStep.next, ih, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    congr 1
    apply flatMap_congr_mem
    intro v _
    rw [show n + 1 + v = n + (v + 1) by omega]

theorem sweeps_release (k r : Nat) :
    sweeps (r + k) ((List.range k).flatMap (fun _ => releaseQ)) =
      (List.range k).flatMap (fun v => sweeps (r + k - v) releaseQ) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    have hl := (afits_release k (r + 1)).2
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, sweeps_append,
      show r + (k + 1) = r + 1 + k by omega, hl, ih (r + 1)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    rw [show r + 1 + k - k = r + 1 by omega]

/-- The sweeps of the program of a clause. -/
theorem sweeps_clauseQ (W : Nat) (row : Nat → Bool × Bool) :
    sweeps W (clauseQ W row) =
      sweeps W headQ ++ ((List.range W).flatMap (fun v => sweeps (W + 1) (blockQ v (row v))) ++
        sweeps (W + 1) (ashift W tailQ)) := by
  unfold clauseQ
  have hhead := afits_add headQ 0 W headQ_fits
  rw [Nat.zero_add, headQ_alen] at hhead
  have hblocks := afits_flatMap_range (fun v => blockQ v (row v)) (W + 1) W
    (fun v hv => afits_blockQ W v (row v) hv)
  rw [sweeps_append, sweeps_append, hhead.2, show 1 + W = W + 1 by omega, hblocks.2,
    sweeps_flatMap_range _ _ _ (fun v hv => (afits_blockQ W v (row v) hv).2)]

/-- The swept program of a table, as a concatenation of sweeps. -/
def sweptTable (M W : Nat) (bits : Nat → Nat → Bool × Bool) : List Step :=
  .append ::
    ((List.range W).flatMap (fun v => sweep v (ins 0)) ++
      ((List.range M).flatMap (fun j =>
          sweeps W headQ ++ ((List.range W).flatMap (fun v => sweeps (W + 1) (blockQ v (bits j v))) ++
            sweeps (W + 1) (ashift W tailQ))) ++
        (List.range W).flatMap (fun v => sweeps (W - v) releaseQ)))

theorem swept_tableQ (M W : Nat) (bits : Nat → Nat → Bool × Bool) :
    swept (tableQ M W bits) = sweptTable M W bits := by
  unfold swept tableQ sweptTable
  have h1 := afits_assign W 0
  have h2 := afits_flatMap_range (fun j => clauseQ W (bits j)) W M
    (fun j _ => afits_clauseQ W (bits j))
  rw [Nat.zero_add] at h1
  rw [sweeps_append, sweeps_append, h1.2, h2.2, sweeps_assign,
    sweeps_flatMap_range _ _ _ (fun j _ => (afits_clauseQ W (bits j)).2)]
  have h3 := sweeps_release W 0
  rw [Nat.zero_add] at h3
  rw [h3]
  congr 2
  · apply flatMap_congr_mem
    intro v _
    rw [Nat.zero_add]
  · congr 1
    apply flatMap_congr_mem
    intro j _
    exact sweeps_clauseQ W (bits j)

end Tiling
