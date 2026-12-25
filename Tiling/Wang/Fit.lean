module

public import Tiling.Wang.Shape
public import Tiling.Wang.Macro
import Lean.Elab.Tactic.Omega

/-!
# The operations of a program can be carried out

The conditions on the numbers of wires that the board of a list of operations needs do not
depend on the place of the main bundle, and they keep holding if the main bundle has further
wires at its right end. For the gadgets, the conditions are therefore checked by evaluation
for one place and the smallest number of wires, and they follow for all places.

This file shows that the operations of the program on blocks of a rewriting program satisfy
the conditions, if the strings of the rewriting program never become empty. As a consequence,
a word that describes the board of the program is a yes-instance of the tiling problem for the
five tiles exactly if the rewriting program is feasible.
-/

@[expose] public section

namespace Tiling

/-! ## Moving the main bundle -/

theorem Op.ok_shift (o : Op) (a b d e : Nat) (h : o.ok a b) : o.ok (a + d) (b + d + e) := by
  cases o <;> simp only [Op.ok] at h ⊢ <;> omega

theorem plS_shift (m s a b : Nat) (h : plS m a b = true) : plS (m + s) (a + s) (b + s) = true := by
  simp only [plS, decide_eq_true_eq] at h ⊢
  omega

theorem ovS_shift (s a b a' b' : Nat) (h : ovS a b a' b' = true) :
    ovS (a + s) (b + s) (a' + s) (b' + s) = true := by
  simp only [ovS, decide_eq_true_eq] at h ⊢
  omega

theorem plN_shift (m s a b : Nat) (h : plN m a b = true) : plN (m + s) (a + s) (b + s) = true := by
  simp only [plN, decide_eq_true_eq] at h ⊢
  omega

theorem ovN_shift (s a b a' b' : Nat) (h : ovN a b a' b' = true) :
    ovN (a + s) (b + s) (a' + s) (b' + s) = true := by
  simp only [ovN, decide_eq_true_eq] at h ⊢
  omega

theorem GOp.nlo_shift (g : GOp) (ℓ r d : Nat) (h : g.fit ℓ r) : g.nlo (ℓ + d) = g.nlo ℓ + d := by
  cases g with
  | elem o => exact o.nlo_add ℓ r d h.2.2
  | join C => rfl
  | cut τ n => simp only [GOp.nlo]; omega

theorem GOp.nhi_shift (g : GOp) (ℓ r d : Nat) (h : g.fit ℓ r) : g.nhi (r + d) = g.nhi r + d := by
  cases g with
  | elem o => exact o.nhi_add ℓ r d h.2.2
  | join C => simp only [GOp.nhi]; omega
  | cut τ n => rfl

/-- The conditions of an operation hold at every place to the south, and with further wires
at the right end of the main bundle. -/
theorem GOp.fit_shift (g : GOp) (ℓ r d e : Nat) (h : g.fit ℓ r) : g.fit (ℓ + d) (r + d + e) := by
  cases g with
  | elem o => exact ⟨by have := h.1; omega, by have := h.2.1; omega, o.ok_shift ℓ r d e h.2.2⟩
  | join C =>
    obtain ⟨hℓ, hr, hside, hlo, hhi, hplen⟩ := h
    have hok := sideOK_trackOK C _ _ hside
    have e1 : r + d + e + 2 + pbase C = r + 2 + pbase C + (d + e) := by omega
    have e2 : r + d + e = r + (d + e) := by omega
    refine ⟨by omega, by omega, ?_, ?_, ?_, hplen⟩
    · rw [e1, e2]
      exact sideOK_shift (d + e) (fun a b h => plS_shift r (d + e) a b h)
        (fun a b a' b' h => ovS_shift (d + e) a b a' b' h) C _ _ hside
    · rw [e1, onlo_add C _ _ (d + e) hok, hlo]
      omega
    · rw [e1, onhi_add C _ _ (d + e) hok, hhi]
      omega
  | cut τ n =>
    obtain ⟨hℓ, hr, hside, hfin⟩ := h
    have hok := sideOK_trackOK τ _ _ hside
    have e1 : ℓ + d + n + 4 = ℓ + n + 4 + d := by omega
    have e2 : ℓ + d + n = ℓ + n + d := by omega
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [e1, e2]
      exact sideOK_shift d (fun a b h => plN_shift (ℓ + n + 4) d a b h)
        (fun a b a' b' h => ovN_shift d a b a' b' h) τ _ _ hside
    · rw [e2, onlo_add τ _ _ d hok, onhi_add τ _ _ d hok, hfin]

theorem gfit_shift : ∀ (gs : List GOp) (ℓ r d e : Nat), gfit gs ℓ r →
    gfit gs (ℓ + d) (r + d + e) := by
  intro gs
  induction gs with
  | nil => intro ℓ r d e _; trivial
  | cons g gs ih =>
    intro ℓ r d e h
    refine ⟨g.fit_shift ℓ r d e h.1, ?_⟩
    rw [g.nlo_shift ℓ r d h.1, show r + d + e = r + (d + e) by omega,
      g.nhi_shift ℓ r (d + e) h.1, ← Nat.add_assoc]
    exact ih _ _ d e h.2

theorem gnlo_shift : ∀ (gs : List GOp) (ℓ r d : Nat), gfit gs ℓ r →
    gnlo gs (ℓ + d) = gnlo gs ℓ + d := by
  intro gs
  induction gs with
  | nil => intro ℓ r d _; rfl
  | cons g gs ih =>
    intro ℓ r d h
    simp only [gnlo]
    rw [g.nlo_shift ℓ r d h.1]
    exact ih _ _ d h.2

theorem gnhi_shift : ∀ (gs : List GOp) (ℓ r d : Nat), gfit gs ℓ r →
    gnhi gs (r + d) = gnhi gs r + d := by
  intro gs
  induction gs with
  | nil => intro ℓ r d _; rfl
  | cons g gs ih =>
    intro ℓ r d h
    simp only [gnhi]
    rw [g.nhi_shift ℓ r d h.1]
    exact ih _ _ d h.2

/-! ## The conditions as truth values -/

/-- The conditions of an operation, as a truth value. -/
def GOp.fitb : GOp → Nat → Nat → Bool
  | .elem o, ℓ, r => decide (1 ≤ ℓ) && (decide (ℓ < r) && o.okb ℓ r)
  | .join C, ℓ, r => decide (1 ≤ ℓ) && (decide (ℓ < r) &&
      (sideOK (plS r) ovS C (r + 2 + pbase C) (r + 2 + pbase C) &&
      (decide (onlo C (r + 2 + pbase C) = r + 4) &&
      (decide (onhi C (r + 2 + pbase C) = r + 4 + patchLen C) && decide (1 ≤ patchLen C)))))
  | .cut τ n, ℓ, r => decide (1 ≤ ℓ) && (decide (ℓ + n + 4 < r) &&
      (sideOK (plN (ℓ + n + 4)) ovN τ ℓ (ℓ + n) && decide (onlo τ ℓ = onhi τ (ℓ + n))))

theorem GOp.fit_of_fitb {g : GOp} {ℓ r : Nat} (h : g.fitb ℓ r = true) : g.fit ℓ r := by
  cases g with
  | elem o =>
    simp only [GOp.fitb, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, h.2.1, (o.okb_iff ℓ r).mp h.2.2⟩
  | join C =>
    simp only [GOp.fitb, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  | cut τ n =>
    simp only [GOp.fitb, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h

/-- The conditions of a list of operations, as a truth value. -/
def gfitb : List GOp → Nat → Nat → Bool
  | [], _, _ => true
  | g :: gs, ℓ, r => g.fitb ℓ r && gfitb gs (g.nlo ℓ) (g.nhi r)

theorem gfit_of_gfitb : ∀ (gs : List GOp) (ℓ r : Nat), gfitb gs ℓ r = true → gfit gs ℓ r := by
  intro gs
  induction gs with
  | nil => intro ℓ r _; trivial
  | cons g gs ih =>
    intro ℓ r h
    simp only [gfitb, Bool.and_eq_true] at h
    exact ⟨GOp.fit_of_fitb h.1, ih _ _ h.2⟩

/-- **A list of operations that is checked for one place can be carried out at all places.**
If the list satisfies the conditions for the main bundle with the wires `1, …, m`, moves the
left end by `a` wires and leaves `c` wires, then it satisfies the conditions for every main
bundle with at least `m` wires, moves the left end by `a` wires and changes the number of
wires by `c - m`. -/
theorem gadget_fit (G : List GOp) (m a c : Nat) (hbase : gfitb G 1 (1 + m) = true)
    (ha : gnlo G 1 = 1 + a) (hc : gnhi G (1 + m) = 1 + c) (ℓ r : Nat) (hℓ : 1 ≤ ℓ)
    (hr : ℓ + m ≤ r) : gfit G ℓ r ∧ gnlo G ℓ = ℓ + a ∧ gnhi G r + m = r + c := by
  have hfit := gfit_of_gfitb G 1 (1 + m) hbase
  have h1 := gfit_shift G 1 (1 + m) (ℓ - 1) (r - ℓ - m) hfit
  have h2 := gnlo_shift G 1 (1 + m) (ℓ - 1) hfit
  have h3 := gnhi_shift G 1 (1 + m) (ℓ - 1 + (r - ℓ - m)) hfit
  rw [show 1 + (ℓ - 1) = ℓ by omega] at h1 h2
  rw [show 1 + m + (ℓ - 1) + (r - ℓ - m) = r by omega] at h1
  rw [show 1 + m + (ℓ - 1 + (r - ℓ - m)) = r by omega] at h3
  exact ⟨h1, by omega, by omega⟩

/-! ## The gadgets -/

/-- The plain operations of a list of annotated operations. -/
def plainOps (G : List AOp) : List GOp := G.map AOp.plain

theorem plainOps_append (A B : List AOp) : plainOps (A ++ B) = plainOps A ++ plainOps B :=
  List.map_append

/-- The number of wires of a string of items with the kinds `sh`: a stored bit has twelve wires
and a stored pair has seventeen. -/
def shLen : List Bool → Nat
  | [] => 0
  | k :: sh => (if k then 17 else 12) + shLen sh

theorem shLen_append (a b : List Bool) : shLen (a ++ b) = shLen a + shLen b := by
  induction a with
  | nil => simp [shLen]
  | cons k a ih => simp only [List.cons_append, shLen, ih]; omega

theorem shLen_pos {sh : List Bool} (h : sh ≠ []) : 12 ≤ shLen sh := by
  cases sh with
  | nil => exact absurd rfl h
  | cons k sh => simp only [shLen]; split <;> omega

theorem shLen_replicate (L : Nat) : shLen (List.replicate L false) = 12 * L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [List.replicate_succ]
    simp only [shLen, ih, Bool.false_eq_true, ite_false]
    omega

set_option maxRecDepth 100000 in
theorem start_base : gfitb (plainOps startOps) 1 (1 + 1) = true ∧
    gnlo (plainOps startOps) 1 = 1 + 1 ∧ gnhi (plainOps startOps) (1 + 1) = 1 + 13 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem gApp_base : gfitb (plainOps gApp) 1 (1 + 1) = true ∧
    gnlo (plainOps gApp) 1 = 1 + 0 ∧ gnhi (plainOps gApp) (1 + 1) = 1 + 13 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem gRot_base : gfitb (plainOps gRot) 1 (1 + 12) = true ∧
    gnlo (plainOps gRot) 1 = 1 + 12 ∧ gnhi (plainOps gRot) (1 + 12) = 1 + 24 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem gDup_base : gfitb (plainOps gDup) 1 (1 + 12) = true ∧
    gnlo (plainOps gDup) 1 = 1 + 12 ∧ gnhi (plainOps gDup) (1 + 12) = 1 + 29 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem gRotPair_base : gfitb (plainOps gRotPair) 1 (1 + 17) = true ∧
    gnlo (plainOps gRotPair) 1 = 1 + 17 ∧ gnhi (plainOps gRotPair) (1 + 17) = 1 + 41 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem gMatch_two_base : ∀ b : Bool, gfitb (plainOps (gMatch false b)) 1 (1 + 25) = true ∧
    gnlo (plainOps (gMatch false b)) 1 = 1 + 24 ∧
    gnhi (plainOps (gMatch false b)) (1 + 25) = 1 + 25 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem gMatch_three_base : ∀ b : Bool, gfitb (plainOps (gMatch true b)) 1 (1 + 37) = true ∧
    gnlo (plainOps (gMatch true b)) 1 = 1 + 36 ∧
    gnhi (plainOps (gMatch true b)) (1 + 37) = 1 + 37 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem end_base : gfitb (closeOps (plainOps endOps)) 1 (1 + 12) = true ∧
    gnlo (closeOps (plainOps endOps)) 1 = 1 + 25 ∧
    gnhi (closeOps (plainOps endOps)) (1 + 12) = 1 + 25 := by
  decide +kernel

/-- **The gadget of a step can be carried out** on a main bundle that consists of the blocks
of the items, if neither the string of items before the step nor the one behind it is
empty. -/
theorem mstep_fit {σ : MStep} {sh sh' : List Bool} (h : SRule σ sh sh') (hne : sh ≠ [])
    (hne' : sh' ≠ []) (ℓ r : Nat) (hℓ : 1 ≤ ℓ) (hr : r = ℓ + shLen sh) :
    gfit (plainOps σ.ops) ℓ r ∧ 1 ≤ gnlo (plainOps σ.ops) ℓ ∧
      gnhi (plainOps σ.ops) r = gnlo (plainOps σ.ops) ℓ + shLen sh' := by
  cases h with
  | app sh =>
    have hp := shLen_pos hne
    obtain ⟨h1, h2, h3⟩ := gadget_fit _ 1 0 13 gApp_base.1 gApp_base.2.1 gApp_base.2.2 ℓ r hℓ
      (by omega)
    refine ⟨h1, ?_, ?_⟩
    · show 1 ≤ gnlo (plainOps gApp) ℓ
      omega
    · show gnhi (plainOps gApp) r = gnlo (plainOps gApp) ℓ + shLen (sh ++ [false])
      rw [shLen_append]
      simp only [shLen, Bool.false_eq_true, ite_false]
      omega
  | rot sh =>
    simp only [shLen, Bool.false_eq_true, ite_false] at hr
    obtain ⟨h1, h2, h3⟩ := gadget_fit _ 12 12 24 gRot_base.1 gRot_base.2.1 gRot_base.2.2 ℓ r hℓ
      (by omega)
    refine ⟨h1, ?_, ?_⟩
    · show 1 ≤ gnlo (plainOps gRot) ℓ
      omega
    · show gnhi (plainOps gRot) r = gnlo (plainOps gRot) ℓ + shLen (sh ++ [false])
      rw [shLen_append]
      simp only [shLen, Bool.false_eq_true, ite_false]
      omega
  | rot2 sh =>
    simp only [shLen, ite_true] at hr
    obtain ⟨h1, h2, h3⟩ := gadget_fit _ 17 17 41 gRotPair_base.1 gRotPair_base.2.1
      gRotPair_base.2.2 ℓ r hℓ (by omega)
    refine ⟨h1, ?_, ?_⟩
    · show 1 ≤ gnlo (plainOps gRotPair) ℓ
      omega
    · show gnhi (plainOps gRotPair) r = gnlo (plainOps gRotPair) ℓ + shLen (sh ++ [false, false])
      rw [shLen_append]
      simp only [shLen, Bool.false_eq_true, ite_false]
      omega
  | dup sh =>
    simp only [shLen, Bool.false_eq_true, ite_false] at hr
    obtain ⟨h1, h2, h3⟩ := gadget_fit _ 12 12 29 gDup_base.1 gDup_base.2.1 gDup_base.2.2 ℓ r hℓ
      (by omega)
    refine ⟨h1, ?_, ?_⟩
    · show 1 ≤ gnlo (plainOps gDup) ℓ
      omega
    · show gnhi (plainOps gDup) r = gnlo (plainOps gDup) ℓ + shLen (sh ++ [true])
      rw [shLen_append]
      simp only [shLen, ite_true]
      omega
  | matTwo b sh =>
    have hp := shLen_pos hne'
    simp only [shLen, Bool.false_eq_true, ite_false] at hr
    obtain ⟨h1, h2, h3⟩ := gadget_fit _ 25 24 25 (gMatch_two_base b).1 (gMatch_two_base b).2.1
      (gMatch_two_base b).2.2 ℓ r hℓ (by omega)
    refine ⟨h1, ?_, ?_⟩
    · show 1 ≤ gnlo (plainOps (gMatch false b)) ℓ
      omega
    · show gnhi (plainOps (gMatch false b)) r = gnlo (plainOps (gMatch false b)) ℓ + shLen sh'
      omega
  | matThree b sh =>
    have hp := shLen_pos hne'
    simp only [shLen, Bool.false_eq_true, ite_false] at hr
    obtain ⟨h1, h2, h3⟩ := gadget_fit _ 37 36 37 (gMatch_three_base b).1
      (gMatch_three_base b).2.1 (gMatch_three_base b).2.2 ℓ r hℓ (by omega)
    refine ⟨h1, ?_, ?_⟩
    · show 1 ≤ gnlo (plainOps (gMatch true b)) ℓ
      omega
    · show gnhi (plainOps (gMatch true b)) r = gnlo (plainOps (gMatch true b)) ℓ + shLen sh'
      omega

/-! ## Programs -/

/-- A run on kinds in which no string of items is empty. -/
inductive PRuns : List MStep → List Bool → List Bool → Prop where
  | nil (sh : List Bool) : PRuns [] sh sh
  | cons {σ : MStep} {P : List MStep} {sh sh' sh'' : List Bool} (first : SRule σ sh sh')
      (ne : sh ≠ []) (ne' : sh' ≠ []) (rest : PRuns P sh' sh'') : PRuns (σ :: P) sh sh''

theorem PRuns.append {P Q : List MStep} {a b c : List Bool} (h : PRuns P a b)
    (h' : PRuns Q b c) : PRuns (P ++ Q) a c := by
  induction h with
  | nil => exact h'
  | cons first ne ne' _ ih => exact .cons first ne ne' (ih h')

/-- **The gadgets of a program can be carried out.** -/
theorem body_fit {M : List MStep} {sh sh' : List Bool} (h : PRuns M sh sh') :
    ∀ (ℓ r : Nat), 1 ≤ ℓ → r = ℓ + shLen sh →
      gfit (plainOps (bodyOps M)) ℓ r ∧ 1 ≤ gnlo (plainOps (bodyOps M)) ℓ ∧
        gnhi (plainOps (bodyOps M)) r = gnlo (plainOps (bodyOps M)) ℓ + shLen sh' := by
  induction h with
  | nil sh => intro ℓ r hℓ hr; exact ⟨trivial, hℓ, hr⟩
  | cons first ne ne' rest ih =>
    intro ℓ r hℓ hr
    obtain ⟨h1, h2, h3⟩ := mstep_fit first ne ne' ℓ r hℓ hr
    obtain ⟨h4, h5, h6⟩ := ih _ _ h2 h3
    rw [bodyOps_cons, plainOps_append, gfit_append, gnlo_append, gnhi_append]
    exact ⟨⟨h1, h4⟩, h5, h6⟩

/-- No string of the program is empty: every step leaves at least one letter. -/
def ppos : Nat → List Step → Bool
  | _, [] => true
  | L, σ :: P => decide (1 ≤ σ.slen L) && ppos (σ.slen L) P

theorem replicate_ne_nil {n : Nat} (h : 1 ≤ n) : List.replicate n false ≠ [] := by
  intro h'
  have := congrArg List.length h'
  simp at this
  omega

theorem pruns_rotations (k : Nat) (b : List Bool) :
    PRuns (List.replicate k .rot) (List.replicate k false ++ b) (b ++ List.replicate k false) := by
  induction k generalizing b with
  | zero => simpa using PRuns.nil b
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ, List.cons_append]
    refine .cons (.rot _) (by simp) (by simp) ?_
    simpa [List.append_assoc] using ih (b ++ [false])

theorem pruns_macroStep (σ : Step) (L : Nat) (h : σ.sfits L = true) (hL : 1 ≤ L)
    (hL' : 1 ≤ σ.slen L) :
    PRuns (macroStep L σ) (List.replicate L false) (List.replicate (σ.slen L) false) := by
  cases σ with
  | append =>
    have := SRule.app (List.replicate L false)
    rw [← List.replicate_succ'] at this
    exact .cons this (replicate_ne_nil hL) (replicate_ne_nil (by omega)) (.nil _)
  | rotate =>
    obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
    have := SRule.rot (List.replicate k false)
    rw [← List.replicate_succ'] at this
    exact .cons this (by simp) (replicate_ne_nil (by omega)) (.nil _)
  | duplicate =>
    obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
    simp only [macroStep, Step.slen, Nat.add_sub_cancel]
    refine .cons (SRule.dup (List.replicate k false)) (by simp) (by simp) ?_
    refine (pruns_rotations k [true]).append ?_
    have := SRule.rot2 (List.replicate k false)
    have e : List.replicate k false ++ [false, false] = List.replicate (k + 1 + 1) false := by
      rw [List.replicate_succ', List.replicate_succ']; simp
    rw [e] at this
    exact .cons this (by simp) (replicate_ne_nil (by omega))
      (by simpa using pruns_rotations (k + 1 + 1) [])
  | matchDelete long b =>
    cases long with
    | false =>
      simp only [Step.sfits, decide_eq_true_eq, Bool.false_eq_true, ite_false] at h
      obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
      simp only [Step.slen, Bool.false_eq_true, ite_false, Nat.add_sub_cancel] at hL'
      simp only [macroStep, Step.slen, Bool.false_eq_true, ite_false, Nat.add_sub_cancel]
      exact .cons (SRule.matTwo b (List.replicate k false)) (by simp) (replicate_ne_nil hL')
        (.nil _)
    | true =>
      simp only [Step.sfits, decide_eq_true_eq, ite_true] at h
      obtain ⟨k, rfl⟩ : ∃ k, L = k + 3 := ⟨L - 3, by omega⟩
      simp only [Step.slen, ite_true, Nat.add_sub_cancel] at hL'
      simp only [macroStep, Step.slen, ite_true, Nat.add_sub_cancel]
      exact .cons (SRule.matThree b (List.replicate k false)) (by simp) (replicate_ne_nil hL')
        (.nil _)

theorem pruns_macroProg (P : List Step) : ∀ (L : Nat), 1 ≤ L → pfits L P = true →
    ppos L P = true →
    PRuns (macroProg L P) (List.replicate L false) (List.replicate (plen L P) false) := by
  induction P with
  | nil => intro L _ _ _; exact .nil _
  | cons σ P ih =>
    intro L hL h hp
    simp only [pfits, ppos, Bool.and_eq_true, decide_eq_true_eq] at h hp
    exact (pruns_macroStep σ L h.1 hL hp.1).append (ih _ hp.1 h.2 hp.2)

/-- **The operations of a program satisfy the conditions of the shape.** -/
theorem boardFit_prog (P : List Step) (hfit : pfits 1 P = true) (hpos : ppos 1 P = true)
    (hlen : plen 1 P = 1) (ℓ₀ : Nat) (hℓ : 1 ≤ ℓ₀) :
    BoardFit (plainOps (progOps (macroProg 1 P))) ℓ₀ := by
  have hruns := pruns_macroProg P 1 (Nat.le_refl 1) hfit hpos
  rw [hlen] at hruns
  obtain ⟨s1, s2, s3⟩ := gadget_fit _ 1 1 13 start_base.1 start_base.2.1 start_base.2.2 ℓ₀
    (ℓ₀ + 1) hℓ (by omega)
  have hs3 : gnhi (plainOps startOps) (ℓ₀ + 1) = ℓ₀ + 13 := by omega
  obtain ⟨b1, b2, b3⟩ := body_fit hruns (ℓ₀ + 1) (ℓ₀ + 13) (by omega)
    (by simp only [List.replicate, shLen, Bool.false_eq_true, ite_false])
  have hb3 : gnhi (plainOps (bodyOps (macroProg 1 P))) (ℓ₀ + 13) =
      gnlo (plainOps (bodyOps (macroProg 1 P))) (ℓ₀ + 1) + 12 := by
    rw [b3]
    simp only [List.replicate, shLen, Bool.false_eq_true, ite_false]
  obtain ⟨e1, e2, e3⟩ := gadget_fit _ 12 25 25 end_base.1 end_base.2.1 end_base.2.2
    (gnlo (plainOps (bodyOps (macroProg 1 P))) (ℓ₀ + 1))
    (gnhi (plainOps (bodyOps (macroProg 1 P))) (ℓ₀ + 13)) b2 (by omega)
  have hops : closeOps (plainOps (progOps (macroProg 1 P))) =
      plainOps startOps ++ (plainOps (bodyOps (macroProg 1 P)) ++ closeOps (plainOps endOps)) := by
    simp [closeOps, plainOps, progOps, List.append_assoc]
  unfold BoardFit
  rw [hops]
  simp only [gfit_append, gnlo_append, gnhi_append]
  rw [s2, hs3]
  refine ⟨⟨s1, b1, e1⟩, ?_⟩
  omega

/-- **Tilings and feasibility.** Let `P` be a rewriting program whose steps can be carried out
on strings of the right lengths, starting with one letter, never reaching the empty string and
ending with one letter. A word that describes the board of the program on blocks of `P` is a
yes-instance of the tiling problem for the five tiles exactly if the program that appends a
letter and then carries out `P` is feasible. -/
theorem wangTiling_iff_feasible (P : List Step) (hfit : pfits 1 P = true)
    (hpos : ppos 1 P = true) (hlen : plen 1 P = 1) (X₀ ℓ₀ : Nat) (hX : 1 ≤ X₀) (hℓ : 1 ≤ ℓ₀)
    (u : List Bool)
    (henc : Encodes u (boardOf (plainOps (progOps (macroProg 1 P))) X₀ ℓ₀)) :
    WangTiling fiveTiles u ↔ Feasible (.append :: P) := by
  have hbf := boardFit_prog P hfit hpos hlen ℓ₀ hℓ
  rw [henc.wangTiling_iff (boardOf_wf _ X₀ ℓ₀ hX hbf), boardOf_sat_iff _ X₀ ℓ₀ hX hbf.ok]
  have := wordRun_iff_feasible P hfit hlen
  exact ⟨fun h => this.mp h.2, fun h => ⟨boardOf_isRegion _ X₀ ℓ₀ hX hbf, this.mpr h⟩⟩

end Tiling
