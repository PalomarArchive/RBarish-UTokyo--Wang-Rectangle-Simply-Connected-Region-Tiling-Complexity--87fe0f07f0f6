module

public import Tiling.Poly.Fixpoint
public import Tiling.Poly.Layout
import Lean.Elab.Tactic.Omega

/-!
# Stages: a word extended by the closure of a rule

A stage extends a word `v` of length `n` by a bitmap of size `M n`: the inflationary fixed
point of a rule, which for a monotone rule is the least set of positions that is closed under
the rule. The rule is a formula `ψ` with bounded existential quantifiers in the variables `k`,
a position of the bitmap, and `n`; it is evaluated on the whole word, so that it can test the
bits of `v` (at the positions below `n`) and the bits of the bitmap that are already set (the
bit `k'` at the position `n + k'`).

`stage M ψ v` is computed in polynomial time (`polyTime_stage`). It has the right shape
(`staged_stage`): its first `n` letters are those of `v`. Its bitmap is described by two
statements, which together determine it when the rule is monotone:

* `stage_induction`: a property of positions that is preserved by the rule holds for all ones
  of the bitmap (soundness);
* `stage_closed`: where the rule holds on the result, the bitmap has a one (completeness).

Stages are composed with `polyTime_comp`; a stage can test the bits of the earlier bitmaps for
`0`, which gives stratified negation. The size `M` has to be monotone in `n`, so that the
length `n + M n` of a word determines where its bitmap starts.
-/

@[expose] public section

namespace Tiling.Poly

open Complexity Complexity.StackTableauEmitter

/-! ## Words with equal bits -/

/-- Two words of the same length that agree on whether the position `p` holds a one agree at
the position `p`. -/
theorem getElem?_eq_of_true_iff {a b : List Bool} (hlen : a.length = b.length) {p : Nat}
    (h : a[p]? = some true ↔ b[p]? = some true) : a[p]? = b[p]? := by
  by_cases hp : p < a.length
  · have hp' : p < b.length := hlen ▸ hp
    rw [List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hp'] at h ⊢
    simp only [Option.some.injEq] at h ⊢
    cases ha : a[p] <;> cases hb : b[p] <;> simp_all
  · have hp' : ¬ p < b.length := hlen ▸ hp
    rw [List.getElem?_eq_none_iff.mpr (by omega), List.getElem?_eq_none_iff.mpr (by omega)]

/-- The word `w` starts with the word `u`. -/
def Extends (u w : Word) : Prop := ∀ p, p < u.length → w[p]? = u[p]?

theorem Extends.refl (u : Word) : Extends u u := fun _ _ => rfl

/-- A word that starts with `u` is at least as long as `u`. -/
theorem Extends.length_le {u w : Word} (h : Extends u w) : u.length ≤ w.length := by
  apply Classical.byContradiction
  intro hlt
  have h1 := h w.length (by omega)
  rw [List.getElem?_eq_none_iff.mpr (Nat.le_refl _), List.getElem?_eq_getElem (by omega)] at h1
  exact absurd h1 (by simp)

theorem Extends.trans {u v w : Word} (h1 : Extends u v) (h2 : Extends v w) : Extends u w :=
  fun p hp => (h2 p (Nat.lt_of_lt_of_le hp h1.length_le)).trans (h1 p hp)

/-- The ones of `u` are the ones of a word that starts with `u` at the positions below the
length of `u`. -/
theorem Extends.one_iff {u w : Word} (h : Extends u w) (p : Nat) :
    (p < u.length ∧ w[p]? = some true) ↔ u[p]? = some true := by
  constructor
  · rintro ⟨hp, h1⟩
    rw [← h p hp]
    exact h1
  · intro h1
    have hp : p < u.length := (List.getElem?_eq_some_iff.mp h1).1
    exact ⟨hp, by rw [h p hp]; exact h1⟩

/-- The positions below the length of `u` that do not hold a one in a word that starts with
`u`. -/
theorem Extends.notOne_iff {u w : Word} (h : Extends u w) (p : Nat) :
    (u.length ≤ p ∨ w[p]? ≠ some true) ↔ u[p]? ≠ some true := by
  constructor
  · rintro (hc | hc) hu
    · have := (List.getElem?_eq_some_iff.mp hu).1
      omega
    · exact hc ((h.one_iff p).mpr hu).2
  · intro hu
    by_cases hp : p < u.length
    · exact Or.inr (fun hw => hu ((h.one_iff p).mp ⟨hp, hw⟩))
    · exact Or.inl (by omega)

theorem extends_append (u t : Word) : Extends u (u ++ t) :=
  fun _ hp => List.getElem?_append_left hp

/-! ## Monotone sizes -/

/-- The size `M n` does not decrease when `n` grows. -/
def MonoSize (M : NumExpr 1) : Prop :=
  ∀ a b : Nat, a ≤ b → M.eval (fun _ => a) ≤ M.eval (fun _ => b)

theorem MonoSize.const (c : Nat) : MonoSize (.const c) := fun _ _ _ => Nat.le_refl _

theorem MonoSize.var (i : Fin 1) : MonoSize (.var i) := fun _ _ h => h

theorem MonoSize.add {A B : NumExpr 1} (hA : MonoSize A) (hB : MonoSize B) :
    MonoSize (.add A B) := fun a b h => Nat.add_le_add (hA a b h) (hB a b h)

theorem MonoSize.mul {A B : NumExpr 1} (hA : MonoSize A) (hB : MonoSize B) :
    MonoSize (.mul A B) := fun a b h => Nat.mul_le_mul (hA a b h) (hB a b h)

/-- A monotone size determines the length of the first part of a word. -/
theorem MonoSize.inj {M : NumExpr 1} (hM : MonoSize M) {n m : Nat}
    (h : n + M.eval (fun _ => n) = m + M.eval (fun _ => m)) : n = m :=
  add_mono_inj (fun n => M.eval (fun _ => n)) hM h

/-! ## The shape of the words of a stage -/

/-- The word `w` consists of the letters of `v` and a bitmap of size `M |v|`. -/
structure Staged (M : NumExpr 1) (v w : Word) : Prop where
  /-- The length of the word. -/
  len : w.length = v.length + M.eval (fun _ => v.length)
  /-- The first part is `v`. -/
  pre : ∀ p, p < v.length → w[p]? = v[p]?

/-- A staged word starts with `v`. -/
theorem Staged.extends {M : NumExpr 1} {v w : Word} (h : Staged M v w) : Extends v w := h.pre

/-- The padded word is staged. -/
theorem staged_pad (M : NumExpr 1) (v : Word) : Staged M v (pad M v) :=
  ⟨length_pad M v, fun _ hp => getElem?_pad_left M v hp⟩

/-- The bitmap of the padded word is empty. -/
theorem pad_bitmap (M : NumExpr 1) (v : Word) (k : Nat) :
    ¬ (pad M v)[v.length + k]? = some true := by
  rw [pad_eq_true]
  intro h
  have := (List.getElem?_eq_some_iff.mp h).1
  omega

/-! ## Recovering the length of the first part -/

namespace Fm

/-- The number `tot` is `n + M n` for the value `n` of the new variable `0`, and `body`
holds. In a formula on a staged word whose length is `tot`, this binds the length of the first
part. -/
def exLen {m : Nat} (M : NumExpr 1) (tot : NumExpr m) (body : Fm (m + 1)) : Fm m :=
  .ex (.add tot (.const 1))
    (.and (Fm.eq tot.lift (.add (.var 0) (M.rename (fun _ => 0)))) body)

/-- For a monotone size, the bound variable of `exLen` is the length of the first part. -/
theorem eval_exLen {m : Nat} {M : NumExpr 1} (hM : MonoSize M) (u : List Bool)
    (tot : NumExpr m) (body : Fm (m + 1)) (env : Env m) {n : Nat}
    (h : tot.eval env = n + M.eval (fun _ => n)) :
    (exLen M tot body).eval u env ↔ body.eval u (extend n env) := by
  simp only [exLen, eval_ex, eval_and, eval_eq, NumExpr.eval, NumExpr.eval_lift,
    NumExpr.eval_rename, extend_zero]
  constructor
  · rintro ⟨i, _, hi, hb⟩
    have hin : i = n := hM.inj (hi.symm.trans h)
    subst hin
    exact hb
  · intro hb
    exact ⟨n, by omega, h, hb⟩

end Fm

/-! ## The rule of a stage -/

/-- The substitution that turns a position `j` of the word into the position `j - n` of the
bitmap. -/
def stageSubst : Fin 2 → NumExpr 3 :=
  Fin.cases (.sub (.var 1) (.var 0)) (fun _ => .var 0)

/-- The rule `ψ` of a bitmap as a rule on the whole word: at the position `j` of a word of
length `n + M n`, the position `j` lies in the bitmap and `ψ` holds at `(j - n, n)`. -/
def stageRule (M : NumExpr 1) (ψ : Fm 2) : Fm 2 :=
  .ex (.add (.var 1) (.const 1))
    (.and (Fm.eq (.var 2) (.add (.var 0) (M.rename (fun _ => 0))))
      (.and (.le (.var 0) (.var 1)) (Fm.substF stageSubst ψ)))

theorem eval_stageRule (M : NumExpr 1) (ψ : Fm 2) (w : Word) (j len : Nat) :
    (stageRule M ψ).eval w (extend j (fun _ => len)) ↔
      ∃ n, n < len + 1 ∧ len = n + M.eval (fun _ => n) ∧ n ≤ j ∧
        ψ.eval w (extend (j - n) (fun _ => n)) := by
  have henv : ∀ n, (fun i => (stageSubst i).eval (extend n (extend j (fun _ => len)))) =
      extend (j - n) (fun _ => n) := by
    intro n
    funext i
    cases i using Fin.cases with
    | zero => simp [stageSubst, NumExpr.eval]
    | succ i => rfl
  simp only [stageRule, Fm.eval_ex, Fm.eval_and, Fm.eval_eq, Fm.eval_le, Fm.eval_substF,
    NumExpr.eval, NumExpr.eval_rename, extend_zero, extend_at_one, extend_at_two, henv]

/-- The rule on a staged word: the length of the word determines the length of its first
part. -/
theorem Staged.rule_iff {M : NumExpr 1} (hM : MonoSize M) {v w : Word} (h : Staged M v w)
    (ψ : Fm 2) (j : Nat) :
    (stageRule M ψ).eval w (extend j (fun _ => w.length)) ↔
      v.length ≤ j ∧ ψ.eval w (extend (j - v.length) (fun _ => v.length)) := by
  rw [eval_stageRule]
  constructor
  · rintro ⟨n, _, hlen, hj, hψ⟩
    have hn : n = v.length := hM.inj (hlen.symm.trans h.len)
    subst hn
    exact ⟨hj, hψ⟩
  · rintro ⟨hj, hψ⟩
    exact ⟨v.length, by rw [h.len]; omega, h.len, hj, hψ⟩

/-- A round of the rule keeps the shape. -/
theorem Staged.of_grow {M : NumExpr 1} (hM : MonoSize M) {v w : Word} (h : Staged M v w)
    (ψ : Fm 2) : Staged M v (grow (stageRule M ψ) w) := by
  refine ⟨by rw [length_grow, h.len], fun p hp => ?_⟩
  rw [← h.pre p hp]
  apply getElem?_eq_of_true_iff (length_grow _ _)
  rw [grow_eq_true]
  constructor
  · rintro (h1 | ⟨_, h2⟩)
    · exact h1
    · have := ((h.rule_iff hM ψ p).mp h2).1
      omega
  · exact Or.inl

/-- The bitmap after a round of the rule: the old ones and the positions at which the rule
holds. -/
theorem Staged.grow_bit {M : NumExpr 1} (hM : MonoSize M) {v w : Word} (h : Staged M v w)
    (ψ : Fm 2) {k : Nat} (hk : k < M.eval (fun _ => v.length)) :
    (grow (stageRule M ψ) w)[v.length + k]? = some true ↔
      w[v.length + k]? = some true ∨ ψ.eval w (extend k (fun _ => v.length)) := by
  rw [grow_eq_true, h.rule_iff hM, Nat.add_sub_cancel_left]
  constructor
  · rintro (h1 | ⟨_, _, h2⟩)
    · exact Or.inl h1
    · exact Or.inr h2
  · rintro (h1 | h2)
    · exact Or.inl h1
    · exact Or.inr ⟨by rw [h.len]; omega, by omega, h2⟩

/-! ## Stages -/

/-- **A stage**: the word `v` followed by the bitmap of size `M |v|` that is the closure of
the rule `ψ`. -/
def stage (M : NumExpr 1) (ψ : Fm 2) (v : Word) : Word :=
  growFix (stageRule M ψ) (pad M v)

/-- **A stage is computed in polynomial time.** -/
theorem polyTime_stage (M : NumExpr 1) (ψ : Fm 2) : PolyTime (stage M ψ) := by
  have h : PolyTime (fun v => growFix (stageRule M ψ) (pad M v)) :=
    polyTime_comp (polyTime_growFix (stageRule M ψ)) (polyTime_pad M)
  exact h

/-- The length of the result of a stage. -/
@[simp] theorem length_stage (M : NumExpr 1) (ψ : Fm 2) (v : Word) :
    (stage M ψ v).length = v.length + M.eval (fun _ => v.length) := by
  rw [stage, length_growFix, length_pad]

/-- The result of a stage is staged: it starts with `v`. -/
theorem staged_stage {M : NumExpr 1} (hM : MonoSize M) (ψ : Fm 2) (v : Word) :
    Staged M v (stage M ψ v) :=
  growFix_induction (φ := stageRule M ψ) (fun w => Staged M v w) (staged_pad M v)
    (fun _ hw => hw.of_grow hM ψ)

/-- **Soundness of a stage.** Let `P` be a property of the positions of the bitmap. If, on
every staged word all of whose ones in the bitmap satisfy `P`, the rule holds only at positions
that satisfy `P`, then all ones of the bitmap of the stage satisfy `P`. -/
theorem stage_induction {M : NumExpr 1} (hM : MonoSize M) (ψ : Fm 2) (v : Word)
    (P : Nat → Prop)
    (hstep : ∀ w, Staged M v w →
      (∀ k, k < M.eval (fun _ => v.length) → w[v.length + k]? = some true → P k) →
      ∀ k, k < M.eval (fun _ => v.length) → ψ.eval w (extend k (fun _ => v.length)) → P k) :
    ∀ k, k < M.eval (fun _ => v.length) → (stage M ψ v)[v.length + k]? = some true → P k := by
  have inv : Staged M v (stage M ψ v) ∧ ∀ k, k < M.eval (fun _ => v.length) →
      (stage M ψ v)[v.length + k]? = some true → P k := by
    apply growFix_induction (φ := stageRule M ψ) (fun w => Staged M v w ∧
      ∀ k, k < M.eval (fun _ => v.length) → w[v.length + k]? = some true → P k)
    · exact ⟨staged_pad M v, fun k _ h => absurd h (pad_bitmap M v k)⟩
    · rintro w ⟨hw, hs⟩
      refine ⟨hw.of_grow hM ψ, fun k hk h => ?_⟩
      rcases (hw.grow_bit hM ψ hk).mp h with h1 | h1
      · exact hs k hk h1
      · exact hstep w hw hs k hk h1
  exact inv.2

/-- **Completeness of a stage**: where the rule holds on the result, the bitmap has a one. -/
theorem stage_closed {M : NumExpr 1} (hM : MonoSize M) (ψ : Fm 2) (v : Word) {k : Nat}
    (hk : k < M.eval (fun _ => v.length))
    (h : ψ.eval (stage M ψ v) (extend k (fun _ => v.length))) :
    (stage M ψ v)[v.length + k]? = some true := by
  have hst := staged_stage hM ψ v
  have hfix : grow (stageRule M ψ) (stage M ψ v) = stage M ψ v := grow_growFix _ _
  have := (hst.grow_bit hM ψ hk).mpr (Or.inr h)
  rw [hfix] at this
  exact this

/-- **The bitmap of a stage is exact.** Let `T` be a set of positions of the bitmap. If the
rule is sound for `T` (on a staged word whose bitmap lies in `T`, the rule holds only at
positions of `T`) and complete for `T` (a staged word that is closed under the rule contains
`T`), then the bitmap of the stage is `T`. -/
theorem stage_exact {M : NumExpr 1} (hM : MonoSize M) (ψ : Fm 2) (v : Word) (T : Nat → Prop)
    (hsound : ∀ w, Staged M v w →
      (∀ k, k < M.eval (fun _ => v.length) → w[v.length + k]? = some true → T k) →
      ∀ k, k < M.eval (fun _ => v.length) → ψ.eval w (extend k (fun _ => v.length)) → T k)
    (hcomplete : ∀ w, Staged M v w →
      (∀ k, k < M.eval (fun _ => v.length) → ψ.eval w (extend k (fun _ => v.length)) →
        w[v.length + k]? = some true) →
      ∀ k, k < M.eval (fun _ => v.length) → T k → w[v.length + k]? = some true)
    {k : Nat} (hk : k < M.eval (fun _ => v.length)) :
    (stage M ψ v)[v.length + k]? = some true ↔ T k :=
  ⟨stage_induction hM ψ v T hsound k hk,
    hcomplete _ (staged_stage hM ψ v) (fun _ hk' h => stage_closed hM ψ v hk' h) k hk⟩

end Tiling.Poly
