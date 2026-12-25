module

public import Tiling.Poly.Stage
import Lean.Elab.Tactic.Omega

/-!
# Relations defined by rules

A relation between four numbers at most `n` is stored behind a word of length `n` as a bitmap:
the quadruple `(a, b, c, d)` at the position `cpos n a b c d`. Relations of smaller arity are
relations whose first arguments are `0`: the pair `(c, d)` then has the position
`n + c (n + 1) + d`.

`relStage body v` extends the word `v` by the relation that is defined by the rule `body`, a
formula in the variables `d`, `c`, `b`, `a` (the variables `0` to `3`) and `n` (the variable
`4`) that is evaluated on the whole word: it can test the letters of `v` and the quadruples
that are already present. The stage is computed in polynomial time (`polyTime_relStage`), and
the relation is described without any arithmetic of positions:

* `relStage_induction`: a property of quadruples that is preserved by the rule holds for all
  quadruples of the relation (soundness);
* `relStage_closed`: a quadruple that satisfies the rule on the result belongs to the relation
  (completeness);
* `relStage_exact`: the relation is a given set of quadruples if the rule is sound and complete
  for this set.

A formula on the result reads the relation with `Fm.one (cposE n a b c d)` and tests the absence
of a quadruple with `Fm.notOne (cposE n a b c d)`, where `n` is bound by `Fm.exLen quadsM`.
-/

@[expose] public section

namespace Tiling.Poly

open Complexity Complexity.StackTableauEmitter

/-! ## The layout -/

/-- The number of quadruples of numbers at most `n`. -/
def quads (n : Nat) : Nat := (n + 1) * (n + 1) * (n + 1) * (n + 1)

theorem quads_mono (n m : Nat) (h : n ≤ m) : quads n ≤ quads m := by
  unfold quads
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
    (by omega)

theorem quads_pos (n : Nat) : 0 < quads n := by
  unfold quads
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)

/-- The position of the quadruple `(a, b, c, d)` behind a word of length `n`. -/
def cpos (n a b c d : Nat) : Nat := n + idx4 (n + 1) a b c d

theorem le_cpos (n a b c d : Nat) : n ≤ cpos n a b c d := Nat.le_add_right _ _

theorem cpos_lt {n a b c d : Nat} (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) (hd : d ≤ n) :
    cpos n a b c d < n + quads n := by
  have := idx4_lt (W := n + 1) (a := a) (b := b) (c := c) (d := d) (by omega) (by omega)
    (by omega) (by omega)
  unfold cpos quads
  omega

theorem cpos_inj {n a b c d a' b' c' d' : Nat} (hb : b ≤ n) (hc : c ≤ n) (hd : d ≤ n)
    (hb' : b' ≤ n) (hc' : c' ≤ n) (hd' : d' ≤ n)
    (h : cpos n a b c d = cpos n a' b' c' d') : a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  unfold cpos at h
  exact idx4_inj (W := n + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)

/-- The position of a pair, as a quadruple that starts with two zeros. -/
theorem cpos_zero_zero (n c d : Nat) : cpos n 0 0 c d = n + (c * (n + 1) + d) := by
  simp [cpos, idx4]

/-- The numeric expression of `quads`. -/
def quadsE {m : Nat} (n : NumExpr m) : NumExpr m :=
  .mul (.mul (.mul (.add n (.const 1)) (.add n (.const 1))) (.add n (.const 1)))
    (.add n (.const 1))

@[simp] theorem eval_quadsE {m : Nat} (n : NumExpr m) (env : Env m) :
    (quadsE n).eval env = quads (n.eval env) := rfl

/-- The numeric expression of `cpos`. -/
def cposE {m : Nat} (n a b c d : NumExpr m) : NumExpr m :=
  .add n (idx4E (.add n (.const 1)) a b c d)

@[simp] theorem eval_cposE {m : Nat} (n a b c d : NumExpr m) (env : Env m) :
    (cposE n a b c d).eval env =
      cpos (n.eval env) (a.eval env) (b.eval env) (c.eval env) (d.eval env) := rfl

/-- The size of the bitmap as a numeric expression in the length of the word. -/
def quadsM : NumExpr 1 := quadsE (.var 0)

theorem monoSize_quadsM : MonoSize quadsM := fun a b h => quads_mono a b h

/-- The bit of the quadruple `(a, b, c, d)` in `w` is a one. -/
def CBit (w : Word) (n a b c d : Nat) : Prop := w[cpos n a b c d]? = some true

/-- The quadruples of a word are those of every word that starts with it. -/
theorem Extends.cbit {v w : Word} (h : Extends v w) {n a b c d : Nat}
    (hlt : cpos n a b c d < v.length) : CBit w n a b c d ↔ CBit v n a b c d := by
  unfold CBit
  rw [h _ hlt]

/-! ## The rule of a relation -/

/-- The variables of the rule of a relation inside the rule of the bitmap: the four numbers
keep their places, and the length of the word moves behind the position. -/
def relRen : Fin 5 → Fin 6 := fun i => if h : i.val < 4 then ⟨i.val, by omega⟩ else 5

theorem extend_relRen (a b c d k n : Nat) :
    (fun i => extend d (extend c (extend b (extend a (extend k (fun _ => n))))) (relRen i)) =
      extend d (extend c (extend b (extend a (fun _ => n)))) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl

/-- The rule `body` of a relation as a rule of the bitmap: the position `k` is the position of
a quadruple `(a, b, c, d)` of numbers at most `n` that satisfies `body`. -/
def relRule (body : Fm 5) : Fm 2 :=
  Fm.ex4 (.add (.var 1) (.const 1))
    (.and (Fm.eq (.var 4) (idx4E (.add (.var 5) (.const 1)) (.var 3) (.var 2) (.var 1) (.var 0)))
      (body.rename relRen))

theorem eval_relRule (body : Fm 5) (w : Word) (k n : Nat) :
    (relRule body).eval w (extend k (fun _ => n)) ↔
      ∃ a, a < n + 1 ∧ ∃ b, b < n + 1 ∧ ∃ c, c < n + 1 ∧ ∃ d, d < n + 1 ∧
        k = idx4 (n + 1) a b c d ∧
          body.eval w (extend d (extend c (extend b (extend a (fun _ => n))))) := by
  simp only [relRule, Fm.eval_and, Fm.eval_eq, Fm.eval_ex4, Fm.eval_rename, eval_idx4E,
    NumExpr.eval, extend_zero, extend_at_one, extend_at_two, extend_at_three, extend_at_four,
    extend_at_five, extend_relRen]

/-! ## The stage of a relation -/

/-- **The stage of a relation**: the word `v` followed by the bitmap of the relation between
four numbers at most `|v|` that is the closure of the rule `body`. -/
def relStage (body : Fm 5) (v : Word) : Word := stage quadsM (relRule body) v

/-- **The stage of a relation is computed in polynomial time.** -/
theorem polyTime_relStage (body : Fm 5) : PolyTime (relStage body) :=
  polyTime_stage quadsM (relRule body)

/-- The result of the stage of a relation starts with `v`. -/
theorem staged_relStage (body : Fm 5) (v : Word) : Staged quadsM v (relStage body v) :=
  staged_stage monoSize_quadsM (relRule body) v

theorem length_relStage (body : Fm 5) (v : Word) :
    (relStage body v).length = v.length + quads v.length :=
  (staged_relStage body v).len

theorem idx4_lt_quadsM {n a b c d : Nat} (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) (hd : d ≤ n) :
    idx4 (n + 1) a b c d < quadsM.eval (fun _ => n) :=
  idx4_lt (by omega) (by omega) (by omega) (by omega)

/-- **Soundness of the stage of a relation.** Let `T` be a property of quadruples. If, on
every staged word all of whose quadruples satisfy `T`, the rule holds only for quadruples that
satisfy `T`, then all quadruples of the relation satisfy `T`. -/
theorem relStage_induction (body : Fm 5) (v : Word) (T : Nat → Nat → Nat → Nat → Prop)
    (hstep : ∀ w, Staged quadsM v w →
      (∀ a b c d, a ≤ v.length → b ≤ v.length → c ≤ v.length → d ≤ v.length →
        CBit w v.length a b c d → T a b c d) →
      ∀ a b c d, a ≤ v.length → b ≤ v.length → c ≤ v.length → d ≤ v.length →
        body.eval w (extend d (extend c (extend b (extend a (fun _ => v.length))))) →
        T a b c d)
    {a b c d : Nat} (ha : a ≤ v.length) (hb : b ≤ v.length) (hc : c ≤ v.length)
    (hd : d ≤ v.length) (h : CBit (relStage body v) v.length a b c d) : T a b c d := by
  have key := stage_induction monoSize_quadsM (relRule body) v
    (fun k => ∀ a b c d, a ≤ v.length → b ≤ v.length → c ≤ v.length → d ≤ v.length →
      k = idx4 (v.length + 1) a b c d → T a b c d)
    (by
      intro w hw hs k _ hψ a' b' c' d' ha' hb' hc' hd' hk'
      rw [eval_relRule] at hψ
      obtain ⟨a, ha, b, hb, c, hc, d, hd, hk, hbody⟩ := hψ
      obtain ⟨rfl, rfl, rfl, rfl⟩ := idx4_inj (W := v.length + 1) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (hk.symm.trans hk')
      exact hstep w hw
        (fun a b c d ha hb hc hd hbit =>
          hs _ (idx4_lt_quadsM ha hb hc hd) hbit a b c d ha hb hc hd rfl)
        a b c d ha' hb' hc' hd' hbody)
  exact key _ (idx4_lt_quadsM ha hb hc hd) h a b c d ha hb hc hd rfl

/-- **Completeness of the stage of a relation**: a quadruple that satisfies the rule on the
result belongs to the relation. -/
theorem relStage_closed (body : Fm 5) (v : Word) {a b c d : Nat} (ha : a ≤ v.length)
    (hb : b ≤ v.length) (hc : c ≤ v.length) (hd : d ≤ v.length)
    (h : body.eval (relStage body v)
      (extend d (extend c (extend b (extend a (fun _ => v.length)))))) :
    CBit (relStage body v) v.length a b c d := by
  apply stage_closed monoSize_quadsM (relRule body) v (idx4_lt_quadsM ha hb hc hd)
  rw [eval_relRule]
  exact ⟨a, by omega, b, by omega, c, by omega, d, by omega, rfl, h⟩

/-- **The relation of a stage is exact.** Let `T` be a set of quadruples. If the rule is sound
for `T` (on a staged word whose quadruples lie in `T`, the rule holds only for quadruples of
`T`) and complete for `T` (a staged word that is closed under the rule contains `T`), then
the relation of the stage is `T`. -/
theorem relStage_exact (body : Fm 5) (v : Word) (T : Nat → Nat → Nat → Nat → Prop)
    (hsound : ∀ w, Staged quadsM v w →
      (∀ a b c d, a ≤ v.length → b ≤ v.length → c ≤ v.length → d ≤ v.length →
        CBit w v.length a b c d → T a b c d) →
      ∀ a b c d, a ≤ v.length → b ≤ v.length → c ≤ v.length → d ≤ v.length →
        body.eval w (extend d (extend c (extend b (extend a (fun _ => v.length))))) →
        T a b c d)
    (hcomplete : ∀ w, Staged quadsM v w →
      (∀ a b c d, a ≤ v.length → b ≤ v.length → c ≤ v.length → d ≤ v.length →
        body.eval w (extend d (extend c (extend b (extend a (fun _ => v.length))))) →
        CBit w v.length a b c d) →
      ∀ a b c d, a ≤ v.length → b ≤ v.length → c ≤ v.length → d ≤ v.length → T a b c d →
        CBit w v.length a b c d)
    {a b c d : Nat} (ha : a ≤ v.length) (hb : b ≤ v.length) (hc : c ≤ v.length)
    (hd : d ≤ v.length) : CBit (relStage body v) v.length a b c d ↔ T a b c d :=
  ⟨relStage_induction body v T hsound ha hb hc hd,
    hcomplete _ (staged_relStage body v)
      (fun _ _ _ _ ha hb hc hd h => relStage_closed body v ha hb hc hd h) a b c d ha hb hc hd⟩

end Tiling.Poly
