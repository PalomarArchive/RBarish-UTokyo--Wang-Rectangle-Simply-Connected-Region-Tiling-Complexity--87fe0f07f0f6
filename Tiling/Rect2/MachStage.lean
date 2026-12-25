module

public import Tiling.Rect2.MachWords
public import Tiling.Poly.Logic
import Lean.Elab.Tactic.Omega

/-!
# One stage of a relation behind the input, and a test of every cell

The machines for tilings by one rectangle, for rows, and for the classes of bricks compute one
relation between four numbers by the stage of a monotone rule behind the input word, padded
with `k` zeros (`relWord`), and then test a formula at every cell of the input
(`inP_of_cellCheck`) or compute a new word by one round.

* `inSW_relWord`: formulas on the word of the stage read the cells of the input with the guard
  `|pad u|`;
* `relF`: the formula that reads a quadruple of the relation;
* `inP_of_cellCheck`: if the yes-instances are the words such that every cell of the input
  satisfies a formula on the word of the stage, the language is in P.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Decoding positions -/

theorem pos_of_lt_mul {W j k : Nat} (h : j < k * W) : 0 < W := by
  rcases Nat.eq_zero_or_pos W with hW | hW
  · subst hW; rw [Nat.mul_zero] at h; omega
  · exact hW

/-- Every number below `W²` is the position of a pair of numbers below `W`. -/
theorem exists_idx2 {W j : Nat} (h : j < W * W) : ∃ a b, a < W ∧ b < W ∧ j = idx2 W a b := by
  have hW := pos_of_lt_mul h
  refine ⟨j / W, j % W, (Nat.div_lt_iff_lt_mul hW).mpr h, Nat.mod_lt _ hW, ?_⟩
  unfold idx2
  exact (Nat.div_add_mod' j W).symm

theorem le_quads (n : Nat) : (n + 1) * (n + 1) ≤ quads n := by
  unfold quads
  have h : 1 ≤ (n + 1) * (n + 1) := Nat.mul_pos (by omega) (by omega)
  have := Nat.mul_le_mul_left ((n + 1) * (n + 1)) h
  rw [Nat.mul_one, ← Nat.mul_assoc] at this
  exact this

/-! ## The word of a stage -/

/-- The word `u`, padded with `k` zeros, followed by the bitmap of the relation that is the
closure of the rule `body`. -/
def relWord (k : Nat) (body : Fm 5) (u : Word) : Word := relStage body (pad (.const k) u)

theorem polyTime_relWord (k : Nat) (body : Fm 5) : PolyTime (relWord k body) := by
  have h : PolyTime (fun u => relStage body (pad (.const k) u)) :=
    polyTime_comp (polyTime_relStage body) (polyTime_pad _)
  exact h

/-- The length of the padded input. -/
theorem length_pad_const (k : Nat) (u : Word) : (pad (.const k) u).length = u.length + k := by
  rw [length_pad]; rfl

/-- A word that starts with the padded input reads its cells. -/
theorem inSW_of_staged {k : Nat} {u w : Word} (hw : Staged quadsM (pad (.const k) u) w)
    (x y : Nat) : InSW w (pad (.const k) u).length x y ↔ wordCells u ((x : Int), (y : Int)) :=
  inSW_of_extends_pad _ hw.extends x y

/-- The word of the stage reads the cells of the input. -/
theorem inSW_relWord (k : Nat) (body : Fm 5) (u : Word) (x y : Nat) :
    InSW (relWord k body u) (pad (.const k) u).length x y ↔ wordCells u ((x : Int), (y : Int)) :=
  inSW_of_staged (staged_relStage body _) x y

/-- The word of the stage does not read cells outside the input. -/
theorem outSW_iff {k : Nat} {u w : Word} (hw : Staged quadsM (pad (.const k) u) w) (x y : Nat) :
    OutSW w (pad (.const k) u).length x y ↔ ¬ wordCells u ((x : Int), (y : Int)) := by
  rw [outSW_iff_not, inSW_of_staged hw]

/-! ## Reading the relation -/

section relF

variable {p : Nat}

/-- The quadruple `(a, b, c, d)` belongs to the relation stored behind a word of length `n`. -/
def relF (n a b c d : NumExpr p) : Fm p := Fm.one (cposE n a b c d)

@[simp] theorem eval_relF (w : Word) (n a b c d : NumExpr p) (env : Env p) :
    (relF n a b c d).eval w env ↔
      CBit w (n.eval env) (a.eval env) (b.eval env) (c.eval env) (d.eval env) := by
  simp only [relF, Fm.eval_one, eval_cposE]
  rfl

/-- The quadruple `(a, b, c, d)` does not belong to the relation. -/
def notRelF (n a b c d : NumExpr p) : Fm p := Fm.notOne (cposE n a b c d)

@[simp] theorem eval_notRelF (w : Word) (n a b c d : NumExpr p) (env : Env p) :
    (notRelF n a b c d).eval w env ↔
      ¬ CBit w (n.eval env) (a.eval env) (b.eval env) (c.eval env) (d.eval env) := by
  simp only [notRelF, Fm.eval_notOne, eval_cposE]
  rfl

end relF

/-! ## A test of every cell -/

/-- The variables of a condition on a cell inside the cell test. -/
def okRen : Fin 3 → Fin 5 := fun i => ⟨i.val, by omega⟩

theorem extend_okRen (y x n j len : Nat) :
    (fun i => extend y (extend x (extend n (extend j (fun _ => len)))) (okRen i)) =
      extend y (extend x (fun _ => n)) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

/-- The cell test: at the position `j` of a pair `(x, y)`, the cell `(x, y)` is outside the
set or satisfies `ok`, a formula in the variables `y`, `x` and `n` (the variables `0`, `1`,
`2`), where `n` is the length of the padded input. -/
def cellCheckF (ok : Fm 3) : Fm 2 :=
  Fm.exLen quadsM (.var 1)
    (.or (.le (.mul (.add (.var 0) (.const 1)) (.add (.var 0) (.const 1))) (.var 1))
      (Fm.ex2 (.add (.var 0) (.const 1))
        (.and (Fm.eq (.var 3) (idx2E (.add (.var 2) (.const 1)) (.var 1) (.var 0)))
          (.or (outSF (.var 2) (.var 1) (.var 0)) (ok.rename okRen)))))

/-- **A condition on every cell is decided in polynomial time.** If the yes-instances are the
words `u` such that every cell of `u` satisfies the formula `ok` on the word of the stage of a
relation (behind `u` padded with `k` zeros), the language is in P. -/
theorem inP_of_cellCheck (k : Nat) (body : Fm 5) (ok : Fm 3) {P : Word → Prop}
    (hP : ∀ u, P u ↔ ∀ x y : Nat, x ≤ (pad (.const k) u).length →
      y ≤ (pad (.const k) u).length → InSW (relWord k body u) (pad (.const k) u).length x y →
      ok.eval (relWord k body u) (extend y (extend x (fun _ => (pad (.const k) u).length)))) :
    InP P := by
  have hL : InP (fun w : Word => ∀ j, j < w.length →
      (cellCheckF ok).eval w (extend j (fun _ => w.length))) :=
    inP_of_forall_formula (.var 0) (cellCheckF ok) (fun _ => Iff.rfl)
  refine InP.congr (InP.comp hL (polyTime_relWord k body)) (fun u => ?_)
  rw [hP u]
  generalize hv : pad (.const k) u = v
  have hw : relWord k body u = relStage body v := by rw [← hv]; rfl
  rw [hw]
  generalize hn : v.length = n
  have hlen : (relStage body v).length = n + quadsM.eval (fun _ => n) := by
    rw [length_relStage, hn]; rfl
  have hq := le_quads n
  have key : ∀ j, (cellCheckF ok).eval (relStage body v)
      (extend j (fun _ => (relStage body v).length)) ↔
      ((n + 1) * (n + 1) ≤ j ∨ ∃ x, x < n + 1 ∧ ∃ y, y < n + 1 ∧ j = idx2 (n + 1) x y ∧
        (OutSW (relStage body v) n x y ∨
          ok.eval (relStage body v) (extend y (extend x (fun _ => n))))) := by
    intro j
    unfold cellCheckF
    rw [Fm.eval_exLen monoSize_quadsM _ _ _ _
      (by simp only [NumExpr.eval, extend_at_one]; exact hlen)]
    simp only [Fm.eval_or, Fm.eval_le, Fm.eval_ex2, Fm.eval_and, Fm.eval_eq, eval_idx2E,
      eval_outSF, Fm.eval_rename, extend_okRen, NumExpr.eval, extend_zero, extend_at_one,
      extend_at_two, extend_at_three]
  constructor
  · intro h x y hx hy hin
    have hj : idx2 (n + 1) x y < (n + 1) * (n + 1) := idx2_lt (by omega) (by omega)
    have hj' : idx2 (n + 1) x y < (relStage body v).length := by
      rw [hlen]
      show _ < n + quads n
      omega
    have := (key _).mp (h _ hj')
    rcases this with h1 | ⟨x', hx', y', hy', he, h2⟩
    · omega
    · obtain ⟨rfl, rfl⟩ := idx2_inj (W := n + 1) (a := x) (b := y) (a' := x') (b' := y')
        (by omega) hy' he
      rcases h2 with h2 | h2
      · exact absurd hin ((outSW_iff_not _ _ _ _).mp h2)
      · exact h2
  · intro h j _
    rw [key]
    by_cases hj : (n + 1) * (n + 1) ≤ j
    · exact Or.inl hj
    · obtain ⟨x, y, hx, hy, rfl⟩ := exists_idx2 (Nat.lt_of_not_le hj)
      refine Or.inr ⟨x, hx, y, hy, rfl, ?_⟩
      by_cases hin : InSW (relStage body v) n x y
      · exact Or.inr (h x y (by omega) (by omega) hin)
      · exact Or.inl ((outSW_iff_not _ _ _ _).mpr hin)

end Tiling.Rect2
