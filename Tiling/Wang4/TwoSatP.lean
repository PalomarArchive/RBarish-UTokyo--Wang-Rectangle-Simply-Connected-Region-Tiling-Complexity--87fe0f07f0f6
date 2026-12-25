module

public import Tiling.Wang4.Four
public import Tiling.Wang4.TwoSat
import Lean.Elab.Tactic.Omega

/-!
# Satisfiability of formulas in 2-CNF over the edges of a word, in polynomial time

The variables are the edges of the grid, named by a cell and a flag (`Cell × Bool`), as for the
formula of a tiling problem. A literal `((c, h), v)` of the cell `c = (x, y)` has the code
`(4x + 2h + v, y)` (`codeP`, `codeY`, `litOf`), so that a pair of literals is a quadruple of
numbers. The literals reached from a literal in the graph of the implications of a formula
form the stage of a monotone rule (`reachBody`): a literal reaches itself, and the reached
literals are closed under the edges, which a formula `edgeF` describes in terms of the codes.

**The satisfiability of the formulas of the words is decided in polynomial time**
(`inP_of_twoSat`): if the edges of the formula `F u` of every word `u` are described by
`edgeF`, and the variables of `F u` have coordinates at most `|u|`, then the words with a
satisfiable formula form a language in P. The test is the criterion that no variable has two
literals that reach each other.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## A condition on every pair of coordinates -/

/-- The test of a condition `ok` (in the variables `y`, `x`, `n`) on every pair of numbers
at most `n`. -/
def allCheckF (ok : Fm 3) : Fm 2 :=
  Fm.exLen quadsM (.var 1)
    (.or (.le (.mul (.add (.var 0) (.const 1)) (.add (.var 0) (.const 1))) (.var 1))
      (Fm.ex2 (.add (.var 0) (.const 1))
        (.and (Fm.eq (.var 3) (idx2E (.add (.var 2) (.const 1)) (.var 1) (.var 0)))
          (ok.rename okRen))))

/-- **A condition on every pair of numbers is decided in polynomial time**, on the word of
the stage of a relation behind the input padded by `M`. -/
theorem inP_of_allCheck (M : NumExpr 1) (body : Fm 5) (ok : Fm 3) {P : Word → Prop}
    (hP : ∀ u, P u ↔ ∀ x y : Nat, x ≤ (pad M u).length → y ≤ (pad M u).length →
      ok.eval (relStage body (pad M u)) (extend y (extend x (fun _ => (pad M u).length)))) :
    InP P := by
  have hL : InP (fun w : Word => ∀ j, j < w.length →
      (allCheckF ok).eval w (extend j (fun _ => w.length))) :=
    inP_of_forall_formula (.var 0) (allCheckF ok) (fun _ => Iff.rfl)
  have hf : PolyTime (fun u => relStage body (pad M u)) :=
    polyTime_comp (polyTime_relStage body) (polyTime_pad _)
  refine InP.congr (InP.comp hL hf) (fun u => ?_)
  rw [hP u]
  generalize pad M u = v
  generalize hn : v.length = n
  have hlen : (relStage body v).length = n + quadsM.eval (fun _ => n) := by
    rw [length_relStage, hn]; rfl
  have hq := le_quads n
  have key : ∀ j, (allCheckF ok).eval (relStage body v)
      (extend j (fun _ => (relStage body v).length)) ↔
      ((n + 1) * (n + 1) ≤ j ∨ ∃ x, x < n + 1 ∧ ∃ y, y < n + 1 ∧ j = idx2 (n + 1) x y ∧
        ok.eval (relStage body v) (extend y (extend x (fun _ => n)))) := by
    intro j
    unfold allCheckF
    rw [Fm.eval_exLen monoSize_quadsM _ _ _ _ (by simp only [NumExpr.eval, extend_at_one]; exact hlen)]
    simp only [Fm.eval_or, Fm.eval_le, Fm.eval_ex2, Fm.eval_and, Fm.eval_eq, eval_idx2E,
      Fm.eval_rename, extend_okRen, NumExpr.eval, extend_zero, extend_at_one, extend_at_two,
      extend_at_three]
  constructor
  · intro h x y hx hy
    have hj : idx2 (n + 1) x y < (n + 1) * (n + 1) := idx2_lt (by omega) (by omega)
    have hj' : idx2 (n + 1) x y < (relStage body v).length := by
      rw [hlen]
      show _ < n + quads n
      omega
    rcases (key _).mp (h _ hj') with h1 | ⟨x', hx', y', hy', he, h2⟩
    · omega
    · obtain ⟨rfl, rfl⟩ := idx2_inj (W := n + 1) (a := x) (b := y) (a' := x') (b' := y')
        (by omega) hy' he
      exact h2
  · intro h j _
    rw [key]
    by_cases hj : (n + 1) * (n + 1) ≤ j
    · exact Or.inl hj
    · obtain ⟨x, y, hx, hy, rfl⟩ := exists_idx2 (Nat.lt_of_not_le hj)
      exact Or.inr ⟨x, hx, y, hy, rfl, h x y (by omega) (by omega)⟩

/-! ## Codes of literals -/

/-- A literal on the edges: an edge named by a cell and a flag, and a truth value. -/
abbrev ELit := TwoSat.Lit (Cell × Bool)

/-- The number of a truth value. -/
def bitN (b : Bool) : Nat := if b then 1 else 0

theorem bitN_le (b : Bool) : bitN b ≤ 1 := by cases b <;> decide

/-- The first number of the code of a literal. -/
def codeP (l : ELit) : Nat := 4 * l.1.1.1.toNat + 2 * bitN l.1.2 + bitN l.2

/-- The second number of the code of a literal. -/
def codeY (l : ELit) : Nat := l.1.1.2.toNat

/-- The literal with the code `(p, y)`. -/
def litOf (p y : Nat) : ELit :=
  (((((p / 4 : Nat) : Int), (y : Int)), p / 2 % 2 == 1), p % 2 == 1)

theorem bitN_beq (k : Nat) (h : k ≤ 1) : bitN (k == 1) = k := by
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl <;> rfl

theorem codeP_litOf (p y : Nat) : codeP (litOf p y) = p := by
  unfold codeP litOf
  simp only [Int.toNat_natCast]
  rw [bitN_beq _ (by omega), bitN_beq _ (by omega)]
  omega

theorem codeY_litOf (p y : Nat) : codeY (litOf p y) = y := by
  unfold codeY litOf
  simp only [Int.toNat_natCast]

theorem litOf_inj {p y p' y' : Nat} (h : litOf p y = litOf p' y') : p = p' ∧ y = y' := by
  have h1 := congrArg codeP h
  have h2 := congrArg codeY h
  rw [codeP_litOf, codeP_litOf] at h1
  rw [codeY_litOf, codeY_litOf] at h2
  exact ⟨h1, h2⟩

theorem litOf_code {l : ELit} (h1 : 0 ≤ l.1.1.1) (h2 : 0 ≤ l.1.1.2) :
    litOf (codeP l) (codeY l) = l := by
  obtain ⟨⟨⟨X, Y⟩, h⟩, v⟩ := l
  simp only at h1 h2
  unfold litOf codeP codeY
  simp only
  have e1 : (4 * X.toNat + 2 * bitN h + bitN v) / 4 = X.toNat := by
    have := bitN_le h; have := bitN_le v; omega
  have e2 : (4 * X.toNat + 2 * bitN h + bitN v) / 2 % 2 = bitN h := by
    have := bitN_le h; have := bitN_le v; omega
  have e3 : (4 * X.toNat + 2 * bitN h + bitN v) % 2 = bitN v := by
    have := bitN_le h; have := bitN_le v; omega
  rw [e1, e2, e3, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
  cases h <;> cases v <;> rfl

/-- The literals of the variable of the cell `(x, y)` with the flag `h`: the code of the
literal with the value `v` is `(4x + 2h + v, y)`. -/
theorem litOf_var (x y h v : Nat) (hh : h ≤ 1) (hv : v ≤ 1) :
    litOf (4 * x + 2 * h + v) y = ((((x : Int), (y : Int)), h == 1), v == 1) := by
  unfold litOf
  have e1 : (4 * x + 2 * h + v) / 4 = x := by omega
  have e2 : (4 * x + 2 * h + v) / 2 % 2 = h := by omega
  have e3 : (4 * x + 2 * h + v) % 2 = v := by omega
  rw [e1, e2, e3]

theorem litOf_var1 (x y h : Nat) (hh : h ≤ 1) :
    litOf (4 * x + 2 * h + 1) y = ((((x : Int), (y : Int)), h == 1), true) := by
  rw [litOf_var x y h 1 hh (Nat.le_refl 1)]
  rfl

theorem litOf_var0 (x y h : Nat) (hh : h ≤ 1) :
    litOf (4 * x + 2 * h) y = ((((x : Int), (y : Int)), h == 1), false) := by
  have := litOf_var x y h 0 hh (Nat.zero_le 1)
  rw [Nat.add_zero] at this
  rw [this]
  rfl

/-! ## The reachability stage -/

/-- The variables of the rule of the edges inside the rule of the reachability. -/
def reachRen : Fin 5 → Fin 7
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 6

theorem extend_reachRen (q p d c b a n : Nat) :
    (fun i => extend q (extend p (extend d (extend c (extend b (extend a (fun _ => n))))))
      (reachRen i)) = extend d (extend c (extend q (extend p (fun _ => n)))) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl

/-- The rule of the reachability: `(a, b)` reaches `(c, d)` if the two codes are equal, or if
`(a, b)` reaches a code `(p, q)` from which an edge leads to `(c, d)`. -/
def reachBody (edgeF : Fm 5) : Fm 5 :=
  .or (.and (Fm.eq (.var 3) (.var 1)) (Fm.eq (.var 2) (.var 0)))
    (Fm.ex2 (.add (.var 4) (.const 1))
      (.and (Fm.one (cposE (.var 6) (.var 5) (.var 4) (.var 1) (.var 0)))
        (edgeF.rename reachRen)))

theorem eval_reachBody (edgeF : Fm 5) (w : Word) (a b c d n : Nat) :
    (reachBody edgeF).eval w (extend d (extend c (extend b (extend a (fun _ => n))))) ↔
      (a = c ∧ b = d) ∨ ∃ p, p < n + 1 ∧ ∃ q, q < n + 1 ∧ CBit w n a b p q ∧
        edgeF.eval w (extend d (extend c (extend q (extend p (fun _ => n))))) := by
  simp only [reachBody, Fm.eval_or, Fm.eval_and, Fm.eval_eq, Fm.eval_ex2, Fm.eval_one,
    eval_cposE, Fm.eval_rename, extend_reachRen, NumExpr.eval, extend_zero, extend_at_one,
    extend_at_two, extend_at_three, extend_at_four, extend_at_five, extend_at_six]
  rfl

/-- The test of the two literals of the variable of the cell `(x, y)` with the flag `h`: they
do not reach each other. The variables are `y`, `x` and `n`. -/
def twoSatCaseF (h : Nat) : Fm 3 :=
  .or (Fm.notOne (cposE (.var 2)
        (.add (.add (.mul (.const 4) (.var 1)) (.const (2 * h))) (.const 1)) (.var 0)
        (.add (.mul (.const 4) (.var 1)) (.const (2 * h))) (.var 0)))
    (Fm.notOne (cposE (.var 2)
        (.add (.mul (.const 4) (.var 1)) (.const (2 * h))) (.var 0)
        (.add (.add (.mul (.const 4) (.var 1)) (.const (2 * h))) (.const 1)) (.var 0)))

theorem eval_twoSatCaseF (h : Nat) (w : Word) (x y n : Nat) :
    (twoSatCaseF h).eval w (extend y (extend x (fun _ => n))) ↔
      ¬ (CBit w n (4 * x + 2 * h + 1) y (4 * x + 2 * h) y ∧
        CBit w n (4 * x + 2 * h) y (4 * x + 2 * h + 1) y) := by
  simp only [twoSatCaseF, Fm.eval_or, Fm.eval_notOne, eval_cposE, NumExpr.eval, extend_zero,
    extend_at_one, extend_at_two]
  unfold CBit
  constructor
  · rintro (h1 | h1) ⟨b1, b2⟩
    · exact h1 b1
    · exact h1 b2
  · intro hno
    by_cases b1 : (w[cpos n (4 * x + 2 * h + 1) y (4 * x + 2 * h) y]? = some true)
    · exact Or.inr fun b2 => hno ⟨b1, b2⟩
    · exact Or.inl b1

/-- The test of the variables of the cell `(x, y)` (if their codes are admissible). -/
def twoSatOkF : Fm 3 :=
  .or (Fm.lt (.var 2) (.add (.mul (.const 4) (.var 1)) (.const 3)))
    (.and (twoSatCaseF 0) (twoSatCaseF 1))

theorem eval_twoSatOkF (w : Word) (x y n : Nat) :
    twoSatOkF.eval w (extend y (extend x (fun _ => n))) ↔
      (n < 4 * x + 3 ∨ ∀ h, h ≤ 1 →
        ¬ (CBit w n (4 * x + 2 * h + 1) y (4 * x + 2 * h) y ∧
          CBit w n (4 * x + 2 * h) y (4 * x + 2 * h + 1) y)) := by
  unfold twoSatOkF
  rw [Fm.eval_or, Fm.eval_and, eval_twoSatCaseF, eval_twoSatCaseF]
  simp only [Fm.eval_lt, NumExpr.eval, extend_zero, extend_at_one, extend_at_two]
  constructor
  · rintro (h | ⟨h0, h1⟩)
    · exact Or.inl h
    · refine Or.inr fun hh hle => ?_
      have : hh = 0 ∨ hh = 1 := by omega
      rcases this with rfl | rfl
      · exact h0
      · exact h1
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨h 0 (by omega), h 1 (by omega)⟩

/-- **2-SAT on the formulas of words is in P.** If the edges of the graph of the implications
of the formula `F u` of every word `u` are described by the formula `edgeF` on the codes of
the literals, and every variable of `F u` has coordinates between `0` and `|u|`, the words with
a satisfiable formula form a language in P. -/
theorem inP_of_twoSat (M : NumExpr 1) (edgeF : Fm 5) (F : Word → TwoSat.Formula (Cell × Bool))
    (hB : ∀ u, 4 * u.length + 3 ≤ (pad M u).length)
    (hvars : ∀ u (v : Cell × Bool), v ∈ TwoSat.vars (F u) →
      0 ≤ v.1.1 ∧ v.1.1 ≤ u.length ∧ 0 ≤ v.1.2 ∧ v.1.2 ≤ u.length)
    (hedge : ∀ u w, Extends (pad M u) w → ∀ p q c d, p ≤ (pad M u).length →
      q ≤ (pad M u).length → c ≤ (pad M u).length → d ≤ (pad M u).length →
      (edgeF.eval w (extend d (extend c (extend q (extend p (fun _ => (pad M u).length))))) ↔
        TwoSat.Edge (F u) (litOf p q) (litOf c d)))
    {P : Word → Prop} (hP : ∀ u, P u ↔ TwoSat.Satisfiable (F u)) : InP P := by
  apply inP_of_allCheck M (reachBody edgeF) twoSatOkF
  intro u
  rw [hP u, TwoSat.satisfiable_iff]
  have hBu := hB u
  have hedgeu := hedge u
  generalize pad M u = v at hBu hedgeu ⊢
  -- the relation of the stage
  have exact : ∀ a b c d, a ≤ v.length → b ≤ v.length → c ≤ v.length → d ≤ v.length →
      (CBit (relStage (reachBody edgeF) v) v.length a b c d ↔
        TwoSat.Reach (F u) (litOf a b) (litOf c d)) := by
    intro a b c d ha hb hc hd
    refine relStage_exact (reachBody edgeF) v
      (fun a b c d => TwoSat.Reach (F u) (litOf a b) (litOf c d)) ?_ ?_ ha hb hc hd
    · intro w hw hs a b c d ha hb hc hd hbody
      rw [eval_reachBody] at hbody
      rcases hbody with ⟨rfl, rfl⟩ | ⟨p, hp, q, hq, hbit, hedg⟩
      · exact TwoSat.Reach.refl
      · have h1 := hs a b p q ha hb (by omega) (by omega) hbit
        have h2 := (hedgeu w hw.extends p q c d (by omega) (by omega) hc hd).mp hedg
        exact TwoSat.Reach.step h1 h2
    · intro w hw hcl a b c d ha hb hc hd hreach
      have key : ∀ m, TwoSat.Reach (F u) (litOf a b) m → ∀ c d, c ≤ v.length → d ≤ v.length →
          m = litOf c d → CBit w v.length a b c d := by
        intro m hm
        induction hm with
        | refl =>
          intro c d hc hd he
          obtain ⟨rfl, rfl⟩ := litOf_inj he
          apply hcl a b a b ha hb ha hb
          rw [eval_reachBody]
          exact Or.inl ⟨rfl, rfl⟩
        | @step m' m path edge ih =>
          intro c d hc hd he
          obtain ⟨hx0, hxu, hy0, hyu⟩ := hvars u _ (TwoSat.mem_vars_of_edge edge)
          have hm' := litOf_code (l := m') hx0 hy0
          have hx : m'.1.1.1.toNat ≤ u.length := by omega
          have hy : m'.1.1.2.toNat ≤ u.length := by omega
          have hp : codeP m' ≤ v.length := by
            have := bitN_le m'.1.2
            have := bitN_le m'.2
            unfold codeP
            omega
          have hq : codeY m' ≤ v.length := by
            unfold codeY
            omega
          have hbit := ih (codeP m') (codeY m') hp hq hm'.symm
          apply hcl a b c d ha hb hc hd
          rw [eval_reachBody]
          refine Or.inr ⟨codeP m', by omega, codeY m', by omega, hbit, ?_⟩
          rw [hedgeu w hw.extends _ _ c d hp hq hc hd, hm', ← he]
          exact edge
      exact key _ hreach c d hc hd rfl
  constructor
  · intro h x y hx hy
    rw [eval_twoSatOkF]
    by_cases hx3 : v.length < 4 * x + 3
    · exact Or.inl hx3
    · refine Or.inr fun hh hle ⟨b1, b2⟩ => ?_
      rw [exact _ _ _ _ (by omega) hy (by omega) hy, litOf_var1 x y hh hle,
        litOf_var0 x y hh hle] at b1
      rw [exact _ _ _ _ (by omega) hy (by omega) hy, litOf_var1 x y hh hle,
        litOf_var0 x y hh hle] at b2
      exact h _ ⟨b1, b2⟩
  · intro h var ⟨r1, r2⟩
    rcases TwoSat.eq_or_mem_vars_of_reach r1 with e | hmem
    · have : (true : Bool) = false := congrArg Prod.snd e
      exact absurd this (by decide)
    obtain ⟨hx0, hxu, hy0, hyu⟩ := hvars u var hmem
    obtain ⟨⟨X, Y⟩, hflag⟩ := var
    simp only at hx0 hxu hy0 hyu
    have hX : X.toNat ≤ u.length := by omega
    have hY : Y.toNat ≤ u.length := by omega
    have hx := (eval_twoSatOkF _ _ _ _).mp (h X.toNat Y.toNat (by omega) (by omega))
    rcases hx with hx | hx
    · omega
    · apply hx (bitN hflag) (bitN_le _)
      have e1 := litOf_var1 X.toNat Y.toNat (bitN hflag) (bitN_le _)
      have e0 := litOf_var0 X.toNat Y.toNat (bitN hflag) (bitN_le _)
      have hb : (bitN hflag == 1) = hflag := by cases hflag <;> rfl
      rw [hb, Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hy0] at e1 e0
      have b1 := bitN_le hflag
      rw [exact _ _ _ _ (by omega) (by omega) (by omega) (by omega),
        exact _ _ _ _ (by omega) (by omega) (by omega) (by omega), e1, e0]
      exact ⟨r1, r2⟩

end Tiling.Wang4
