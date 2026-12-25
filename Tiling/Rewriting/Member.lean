module

public import Tiling.Rewriting.RunCheck
import Lean.Elab.Tactic.Omega

/-!
# Feasibility of rewriting programs is in NP

A certificate for the code of a program is a run, written as the lengths and the letters of
its strings. The verifier of `Tiling.RunV` accepts exactly the certificates of runs that end
with one bit.
-/

@[expose] public section

namespace Tiling

open Complexity Complexity.Planar Complexity.Planar.Chk Complexity.StackTableauEmitter

/-- The local condition of a step looks at the rows only below the two lengths. -/
theorem StepSpec.congr {σ : Step} {a b : Nat} {row row' row₂ row₂' : Nat → Option Bool}
    (h1 : ∀ p, p < a → row p = row₂ p) (h2 : ∀ p, p < b → row' p = row₂' p)
    (h : StepSpec σ a b row row') : StepSpec σ a b row₂ row₂' := by
  have same : ∀ p q, p < a → q < b → SameAt row row' p q → SameAt row₂ row₂' p q := by
    rintro p q hp hq ⟨c, hc1, hc2⟩
    exact ⟨c, by rw [← h1 p hp]; exact hc1, by rw [← h2 q hq]; exact hc2⟩
  cases σ with
  | append =>
    obtain ⟨hb, hs⟩ := h
    exact ⟨hb, fun p hp => same p p hp (by omega) (hs p hp)⟩
  | rotate =>
    obtain ⟨ha, hb, hs, hl⟩ := h
    exact ⟨ha, hb, fun p hp => same (p + 1) p (by omega) (by omega) (hs p hp),
      same 0 (a - 1) (by omega) (by omega) hl⟩
  | duplicate =>
    obtain ⟨ha, hb, hs, hl, hl'⟩ := h
    exact ⟨ha, hb, fun p hp => same (p + 1) p (by omega) (by omega) (hs p hp),
      same 0 (a - 1) (by omega) (by omega) hl, same 0 a (by omega) (by omega) hl'⟩
  | matchDelete long b₀ =>
    cases long with
    | false =>
      obtain ⟨ha, hb, hm, hs⟩ := h
      refine ⟨ha, hb, ?_, fun p hp => same (p + 2) p (by omega) hp (hs p hp)⟩
      rcases hm with hm | hm
      · left; rw [← h1 0 (by omega)]; exact hm
      · right; rw [← h1 1 (by omega)]; exact hm
    | true =>
      obtain ⟨ha, hb, hm, hs⟩ := h
      refine ⟨ha, hb, ?_, fun p hp => same (p + 3) p (by omega) hp (hs p hp)⟩
      rcases hm with hm | hm | hm
      · left; rw [← h1 0 (by omega)]; exact hm
      · right; left; rw [← h1 1 (by omega)]; exact hm
      · right; right; rw [← h1 2 (by omega)]; exact hm

namespace RunV

/-- The length of a certificate, as an expression in the guessed length. -/
def certE : NumExpr 2 :=
  .add (.mul (.add (.var 0) (.const 1)) (.add (.var 0) (.const 2)))
    (.mul (.add (.var 0) (.const 1)) (.add (.var 0) (.const 1)))

theorem certE_eval (env : Env 2) : certE.eval env = certLen (env 0) := rfl

theorem certLen_mono (a b : Nat) (h : a ≤ b) : certLen a ≤ certLen b := by
  unfold certLen
  exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul (by omega) (by omega))

theorem certLen_le (n : Nat) : certLen n ≤ powerBound 3 2 n := by
  rw [powerBound_eq, Nat.pow_two]
  unfold certLen
  have h1 : (n + 1) * (n + 2) = (n + 1) * (n + 1) + (n + 1) := by
    rw [show n + 2 = (n + 1) + 1 from rfl, Nat.mul_succ]
  have h2 : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_self _
  omega

/-- The certificate with the lengths `len` and the letters `bit`. -/
def encodeCert (L : Nat) (len : Nat → Nat) (bit : Nat → Nat → Bool) : List Bool :=
  (List.range ((L + 1) * (L + 2))).map (fun p => decide (p % (L + 2) < len (p / (L + 2)))) ++
    (List.range ((L + 1) * (L + 1))).map (fun p => bit (p / (L + 1)) (p % (L + 1)))

theorem encodeCert_length (L : Nat) (len : Nat → Nat) (bit : Nat → Nat → Bool) :
    (encodeCert L len bit).length = certLen L := by
  simp [encodeCert, certLen]

theorem lt_mul_of_lt {q i A B : Nat} (hq : q < A) (hi : i < B) : q * B + i < A * B := by
  have := Nat.mul_le_mul_right B (show q + 1 ≤ A by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

theorem encodeCert_field (L : Nat) (len : Nat → Nat) (bit : Nat → Nat → Bool) {q i : Nat}
    (hq : q < L + 1) (hi : i < L + 2) :
    (encodeCert L len bit)[q * (L + 2) + i]? = some (decide (i < len q)) := by
  have hlt : q * (L + 2) + i < (L + 1) * (L + 2) := lt_mul_of_lt hq hi
  obtain ⟨d1, d2⟩ := Vf.divmod_aux (q := q) hi
  unfold encodeCert
  rw [List.getElem?_append_left (by simpa using hlt)]
  simp [hlt, d1, d2]

theorem encodeCert_bit (L : Nat) (len : Nat → Nat) (bit : Nat → Nat → Bool) {j p : Nat}
    (hj : j < L + 1) (hp : p < L + 1) :
    (encodeCert L len bit)[(L + 1) * (L + 2) + (j * (L + 1) + p)]? = some (bit j p) := by
  have hlt : j * (L + 1) + p < (L + 1) * (L + 1) := lt_mul_of_lt hj hp
  obtain ⟨d1, d2⟩ := Vf.divmod_aux (q := j) hp
  unfold encodeCert
  rw [List.getElem?_append_right (by simp)]
  simp [hlt, d1, d2]

/-- A word on which the verifier holds is the code of a feasible program. -/
theorem sound (x w : List Bool) (h : Spec (pairWords x w) x.length) :
    RewritingFeasibility x := by
  obtain ⟨hdiv, _, hmain⟩ := h
  have hm : 3 * (x.length / 3) = x.length := by
    have := hdiv (x.length / 3) (by omega)
    omega
  have hc := hmain (x.length / 3) (by omega) hm
  exact RunCert.feasible hm.symm (hc.congr_bits (fun i hi => Vf.pw_x x w (by omega)))

/-- The code of a feasible program has a certificate on which the verifier holds. -/
theorem complete (P : List Step) (hf : Feasible P) :
    ∃ w : List Bool, w.length = certLen (encodeProgram P).length ∧
      Spec (pairWords (encodeProgram P) w) (encodeProgram P).length := by
  obtain ⟨str, hlen, hcert⟩ := RunCert.of_feasible hf
  have hL : (encodeProgram P).length = 3 * P.length := encodeProgram_length P
  generalize hx : encodeProgram P = x at hL hcert
  generalize hLdef : x.length = L at hL
  let len : Nat → Nat := fun j => if j ≤ P.length then (str j).length else 0
  let bit : Nat → Nat → Bool := fun j p => (str j)[p]?.getD false
  have hlenlt : ∀ q, len q < L + 2 := by
    intro q
    simp only [len]
    split
    · next hq => have := hlen q hq; omega
    · omega
  have hfield : ∀ q, q < L + 1 →
      tval (pairWords x (encodeCert L len bit)) (fieldOff L q) (L + 2) = len q ∧
        FieldWF (pairWords x (encodeCert L len bit)) (fieldOff L q) (L + 2) := by
    intro q hq
    apply Vf.field_of_bits (hlenlt q)
    intro i hi
    rw [show fieldOff L q + i = 2 * x.length + 1 + (q * (L + 2) + i) by
      rw [hLdef]; unfold fieldOff; omega, Vf.pw_w, encodeCert_field L len bit hq hi]
  have hrow : ∀ j p, j < L + 1 → p < L + 1 →
      rowU (pairWords x (encodeCert L len bit)) L j p = some (bit j p) := by
    intro j p hj hp
    unfold rowU
    rw [show rowOff L j + p = 2 * x.length + 1 + ((L + 1) * (L + 2) + (j * (L + 1) + p)) by
      rw [hLdef]; unfold rowOff; omega, Vf.pw_w, encodeCert_bit L len bit hj hp]
  refine ⟨encodeCert L len bit, encodeCert_length L len bit, ?_, ?_, ?_⟩
  · intro t _; omega
  · intro q hq; exact (hfield q hq).2
  · intro m hm h3
    have hmP : m = P.length := by omega
    subst hmP
    have hlenU : ∀ j, j ≤ P.length →
        lenU (pairWords x (encodeCert L len bit)) L j = (str j).length := by
      intro j hj
      unfold lenU
      rw [(hfield j (by omega)).1]
      simp [len, hj]
    refine ⟨?_, ?_, ?_⟩
    · rw [hlenU 0 (by omega)]; exact hcert.first
    · rw [hlenU P.length (Nat.le_refl _)]; exact hcert.last
    · intro j hj
      obtain ⟨σ, h0, h1, h2, hs⟩ := hcert.steps j hj
      have hbit : ∀ i, i < 3 * P.length →
          (pairWords x (encodeCert L len bit))[L + 1 + i]? = x[i]? := by
        intro i hi
        rw [← hLdef]
        exact Vf.pw_x x _ (by omega)
      refine ⟨σ, by rw [hbit _ (by omega)]; exact h0, by rw [hbit _ (by omega)]; exact h1,
        by rw [hbit _ (by omega)]; exact h2, ?_⟩
      rw [hlenU j (by omega), hlenU (j + 1) (by omega)]
      apply StepSpec.congr _ _ hs
      · intro p hp
        have := hlen j (by omega)
        exact (hrow j p (by omega) (by omega)).symm
      · intro p hp
        have := hlen (j + 1) (by omega)
        exact (hrow (j + 1) p (by omega) (by omega)).symm

end RunV

/-- **Feasibility of prefix-to-suffix rewriting programs is in NP.** -/
theorem rewritingFeasibility_inNP : InNP RewritingFeasibility := by
  apply inNP_of_checks (S := 6) RunV.certLen RunV.certE RunV.runV RunV.certE_eval
    RunV.certLen_mono 3 2 RunV.certLen_le
  intro x
  constructor
  · rintro ⟨P, rfl, hf⟩
    obtain ⟨w, hw, hs⟩ := RunV.complete P hf
    exact ⟨w, hw, (RunV.holds_runV _ _).mpr hs⟩
  · rintro ⟨w, _, hv⟩
    exact RunV.sound x w ((RunV.holds_runV _ _).mp hv)

/-- **Feasibility of prefix-to-suffix rewriting programs is NP-complete.** -/
theorem rewritingFeasibility_np_complete : NPComplete RewritingFeasibility :=
  ⟨rewritingFeasibility_inNP, rewritingFeasibility_np_hard⟩

end Tiling
