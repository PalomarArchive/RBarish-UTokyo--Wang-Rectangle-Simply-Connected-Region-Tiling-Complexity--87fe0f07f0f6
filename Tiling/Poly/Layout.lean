module

public import Tiling.Poly.Formula
import Lean.Elab.Tactic.Omega

/-!
# Layouts of bitmaps

A relation between numbers below `W` is stored as a bitmap: the tuple `(a, b)` at the position
`a W + b`, and the tuple `(a, b, c, d)` at the position `((a W + b) W + c) W + d`. This file
provides the arithmetic of these positions (bounds and injectivity), their numeric expressions,
quantifiers over pairs and quadruples of numbers below a bound, and the fact that a length of the
form `n + f n` with a monotone `f` determines `n`: the length of a word that consists of an input
of length `n` and a bitmap of size `f n` determines where the bitmap starts.
-/

@[expose] public section

namespace Tiling.Poly

open Complexity Complexity.StackTableauEmitter

/-! ## Positions in base `W` -/

/-- A digit below `W` behind a number below `A` gives a number below `A W`. -/
theorem radix_lt {W A a b : Nat} (ha : a < A) (hb : b < W) : a * W + b < A * W := by
  have := Nat.mul_le_mul_right W (show a + 1 ≤ A from ha)
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- A number determines its last digit in base `W` and the number in front of it. -/
theorem radix_inj {W a b a' b' : Nat} (hb : b < W) (hb' : b' < W)
    (h : a * W + b = a' * W + b') : a = a' ∧ b = b' := by
  rcases Nat.lt_trichotomy a a' with h1 | h1 | h1
  · have := Nat.mul_le_mul_right W (show a + 1 ≤ a' from h1)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · subst h1
    exact ⟨rfl, by omega⟩
  · have := Nat.mul_le_mul_right W (show a' + 1 ≤ a from h1)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

/-- The position of the pair `(a, b)` in a bitmap over pairs of numbers below `W`. -/
def idx2 (W a b : Nat) : Nat := a * W + b

theorem idx2_lt {W a b : Nat} (ha : a < W) (hb : b < W) : idx2 W a b < W * W :=
  radix_lt ha hb

theorem idx2_inj {W a b a' b' : Nat} (hb : b < W) (hb' : b' < W)
    (h : idx2 W a b = idx2 W a' b') : a = a' ∧ b = b' :=
  radix_inj hb hb' h

/-- The position of the quadruple `(a, b, c, d)` in a bitmap over quadruples of numbers
below `W`. -/
def idx4 (W a b c d : Nat) : Nat := ((a * W + b) * W + c) * W + d

theorem idx4_lt {W a b c d : Nat} (ha : a < W) (hb : b < W) (hc : c < W) (hd : d < W) :
    idx4 W a b c d < W * W * W * W :=
  radix_lt (radix_lt (radix_lt ha hb) hc) hd

theorem idx4_inj {W a b c d a' b' c' d' : Nat} (hb : b < W) (hc : c < W) (hd : d < W)
    (hb' : b' < W) (hc' : c' < W) (hd' : d' < W)
    (h : idx4 W a b c d = idx4 W a' b' c' d') : a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  obtain ⟨h1, e4⟩ := radix_inj hd hd' h
  obtain ⟨h2, e3⟩ := radix_inj hc hc' h1
  obtain ⟨e1, e2⟩ := radix_inj hb hb' h2
  exact ⟨e1, e2, e3, e4⟩

/-- A length `n + f n` with a monotone `f` determines `n`. -/
theorem add_mono_inj (f : Nat → Nat) (hf : ∀ n m, n ≤ m → f n ≤ f m) {n m : Nat}
    (h : n + f n = m + f m) : n = m := by
  rcases Nat.lt_or_ge n m with h1 | h1
  · have := hf n m (Nat.le_of_lt h1)
    omega
  · have := hf m n h1
    omega

/-! ## Numeric expressions -/

/-- The numeric expression of `idx2`. -/
def idx2E {m : Nat} (W a b : NumExpr m) : NumExpr m := .add (.mul a W) b

@[simp] theorem eval_idx2E {m : Nat} (W a b : NumExpr m) (env : Env m) :
    (idx2E W a b).eval env = idx2 (W.eval env) (a.eval env) (b.eval env) := rfl

/-- The numeric expression of `idx4`. -/
def idx4E {m : Nat} (W a b c d : NumExpr m) : NumExpr m :=
  .add (.mul (.add (.mul (.add (.mul a W) b) W) c) W) d

@[simp] theorem eval_idx4E {m : Nat} (W a b c d : NumExpr m) (env : Env m) :
    (idx4E W a b c d).eval env =
      idx4 (W.eval env) (a.eval env) (b.eval env) (c.eval env) (d.eval env) := rfl

/-! ## Quantifiers over tuples -/

namespace Fm

/-- Two numbers below `W` satisfy `body`; they are the variables `1` and `0` of `body`. -/
def ex2 {m : Nat} (W : NumExpr m) (body : Fm (m + 1 + 1)) : Fm m :=
  .ex W (.ex W.lift body)

@[simp] theorem eval_ex2 {m : Nat} (u : List Bool) (W : NumExpr m) (body : Fm (m + 1 + 1))
    (env : Env m) :
    (ex2 W body).eval u env ↔ ∃ a, a < W.eval env ∧ ∃ b, b < W.eval env ∧
      body.eval u (extend b (extend a env)) := by
  simp only [ex2, eval_ex, NumExpr.eval_lift]

/-- Four numbers below `W` satisfy `body`; they are the variables `3`, `2`, `1` and `0` of
`body`. -/
def ex4 {m : Nat} (W : NumExpr m) (body : Fm (m + 1 + 1 + 1 + 1)) : Fm m :=
  .ex W (.ex W.lift (.ex W.lift.lift (.ex W.lift.lift.lift body)))

@[simp] theorem eval_ex4 {m : Nat} (u : List Bool) (W : NumExpr m)
    (body : Fm (m + 1 + 1 + 1 + 1)) (env : Env m) :
    (ex4 W body).eval u env ↔ ∃ a, a < W.eval env ∧ ∃ b, b < W.eval env ∧
      ∃ c, c < W.eval env ∧ ∃ d, d < W.eval env ∧
        body.eval u (extend d (extend c (extend b (extend a env)))) := by
  simp only [ex4, eval_ex, NumExpr.eval_lift]

end Fm

end Tiling.Poly
