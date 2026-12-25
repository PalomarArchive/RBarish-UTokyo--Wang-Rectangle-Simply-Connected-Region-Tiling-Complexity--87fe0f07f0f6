module

public import Tiling.Rect2.MachBarSem
public import Tiling.Rect2.MachWindow
import Lean.Elab.Tactic.Omega

/-!
# A bar and a second rectangle: the first two windows of a round

A round of the machine for a bar and a second rectangle works on a word whose data part
describes the current set `D`. Its first two windows hold:

* window `0` (no recursion): `(0, x, y, 0)` if some cell of `D` comes before the cell `(x, y)`;
  `(1, x, y, 0)` if some cell of `D` in a short row comes before `(x, y)`; `(2, 0, 0, 0)` if `D`
  has a cell in a short row. Short rows have fewer than `r m` cells, so that "the cell lies in a
  short row" is a formula without quantifiers (`shortF`).
* window `1`: `(0, x, y, 0)` for the cells of the component of the least cell of `D`, computed by
  reachability from the cell that has no cell of `D` before it.

`w0_exact` and `w1_exact` describe the two windows after the fixed points.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Reading sets -/

/-- The word `w` shows the set `D` in its data part of length `L`. -/
def ReadsSet (w : Word) (L : Nat) (D : Cell → Prop) : Prop :=
  ∀ x y : Nat, InSW w L x y ↔ D ((x : Int), (y : Int))

theorem ReadsSet.out {w : Word} {L : Nat} {D : Cell → Prop} (h : ReadsSet w L D) (x y : Nat) :
    OutSW w L x y ↔ ¬ D ((x : Int), (y : Int)) := by
  rw [outSW_iff_not, h]

theorem ReadsSet.bound {w : Word} {L : Nat} {D : Cell → Prop} (h : ReadsSet w L D)
    (hpos : PosCells D) {c : Cell} (hc : D c) :
    ∃ x y : Nat, c = ((x : Int), (y : Int)) ∧ 1 ≤ x ∧ 1 ≤ y ∧ x < L ∧ y < L := by
  have hp := hpos c hc
  obtain ⟨x, y, rfl⟩ : ∃ x y : Nat, c = ((x : Int), (y : Int)) :=
    ⟨c.1.toNat, c.2.toNat, Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩
  have hin := (h x y).mpr hc
  obtain ⟨h1, h2, h3, _⟩ := hin
  have := pair_ge x y
  exact ⟨x, y, rfl, h1, h2, by omega, by omega⟩

theorem ReadsSet.of_agree {v w : Word} {L : Nat} {D : Cell → Prop} {P : Nat → Prop}
    (h : ReadsSet v L D) (hag : Agree P v w) (hP : ∀ j, j < L → ¬ P j) : ReadsSet w L D :=
  fun x y => (hag.inSW hP x y).trans (h x y)

/-- The data part of a word reads its cells. -/
theorem readsSet_data {w : Word} {L : Nat} (h : L ≤ w.length) : ReadsSet w L (dataCells w L) :=
  fun x y => inSW_data h x y

/-! ## Rows and short cells -/

section formulas

variable {p : Nat}

/-- The cells `(x₀ + t, y)` for `t < ℓ` belong to the set, `(x₀ - 1, y)` and `(x₀ + ℓ, y)` do
not. -/
def RowW (w : Word) (L x₀ y ℓ : Nat) : Prop :=
  (∀ t, t < ℓ → InSW w L (x₀ + t) y) ∧ OutSW w L (x₀ - 1) y ∧ OutSW w L (x₀ + ℓ) y

/-- The formula of `RowW`. -/
def rowF (L x₀ y : NumExpr p) (ℓ : Nat) : Fm p :=
  .and (Fm.allOf ((List.range ℓ).map fun t => inSF L (.add x₀ (.const t)) y))
    (.and (outSF L (.sub x₀ (.const 1)) y) (outSF L (.add x₀ (.const ℓ)) y))

theorem eval_rowF (w : Word) (L x₀ y : NumExpr p) (ℓ : Nat) (env : Env p) :
    (rowF L x₀ y ℓ).eval w env ↔ RowW w (L.eval env) (x₀.eval env) (y.eval env) ℓ := by
  simp only [rowF, RowW, Fm.eval_and, eval_allOf_range, eval_inSF, eval_outSF, NumExpr.eval]

/-- The cell `(x, y)` lies in a short row, read on the word. -/
def ShortW (m r : Nat) (w : Word) (L x y : Nat) : Prop :=
  ∃ v, v < r ∧ 1 ≤ v ∧ ∃ k, k < v * m ∧ k < x ∧ RowW w L (x - k) y (v * m)

/-- The formula of `ShortW`. -/
def shortF (m r : Nat) (L x y : NumExpr p) : Fm p :=
  Fm.anyOf ((List.range r).map fun v => .and (Fm.ofBool (decide (1 ≤ v)))
    (Fm.anyOf ((List.range (v * m)).map fun k =>
      .and (Fm.lt (.const k) x) (rowF L (.sub x (.const k)) y (v * m)))))

theorem eval_shortF (m r : Nat) (w : Word) (L x y : NumExpr p) (env : Env p) :
    (shortF m r L x y).eval w env ↔ ShortW m r w (L.eval env) (x.eval env) (y.eval env) := by
  simp only [shortF, ShortW, eval_anyOf_range, Fm.eval_and, Fm.eval_ofBool, decide_eq_true_eq,
    Fm.eval_lt, eval_rowF, NumExpr.eval]

end formulas

theorem rowW_iff {w : Word} {L : Nat} {D : Cell → Prop} (h : ReadsSet w L D)
    {x₀ : Nat} (hx : 1 ≤ x₀) (y ℓ : Nat) :
    RowW w L x₀ y ℓ ↔ IsRow D (x₀ : Int) (y : Int) ℓ := by
  unfold RowW IsRow
  rw [h.out, h.out, show ((x₀ - 1 : Nat) : Int) = (x₀ : Int) - 1 by omega]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun t ht => ?_, h2, by push_cast at h3; exact h3⟩
    have := (h _ _).mp (h1 t ht)
    push_cast at this
    exact this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun t ht => (h _ _).mpr (by push_cast; exact h1 t ht), h2, by push_cast; exact h3⟩

theorem shortW_iff {m r : Nat} {w : Word} {L : Nat} {D : Cell → Prop} (h : ReadsSet w L D)
    (hpos : PosCells D) (x y : Nat) :
    ShortW m r w L x y ↔ ShortCell m r D ((x : Int), (y : Int)) := by
  unfold ShortW ShortCell
  constructor
  · rintro ⟨v, hv, hv1, k, hk, hkx, hrow⟩
    rw [rowW_iff h (by omega)] at hrow
    refine ⟨v, hv1, hv, k, hk, ?_⟩
    rw [show ((x - k : Nat) : Int) = (x : Int) - k by omega] at hrow
    exact hrow
  · rintro ⟨v, hv1, hv, k, hk, hrow⟩
    dsimp only at hrow
    have hpos' : 0 < v * m ∨ v * m = 0 := by omega
    rcases hpos' with hpos' | hpos'
    · have hc := hrow.1 0 hpos'
      have := (hpos _ hc).1
      dsimp only at this
      refine ⟨v, hv, hv1, k, hk, by omega, ?_⟩
      rw [rowW_iff h (by omega), show ((x - k : Nat) : Int) = (x : Int) - k by omega]
      exact hrow
    · omega

/-! ## Window `0` -/

/-- The cell `(x', y')` comes before the cell `(x, y)`. -/
def BeforeN (x' y' x y : Nat) : Prop := y' < y ∨ (y' = y ∧ x' < x)

theorem before_natCast (x' y' x y : Nat) :
    Before ((x' : Int), (y' : Int)) ((x : Int), (y : Int)) ↔ BeforeN x' y' x y := by
  unfold Before BeforeN; dsimp only; omega

/-- The rule of the window `0` at the quadruple `(a, b, c, d)`. -/
def W0RuleW (m r : Nat) (w : Word) (L a b c d : Nat) : Prop :=
  d = 0 ∧ ((a = 0 ∧ ∃ x', x' < L + 1 ∧ ∃ y', y' < L + 1 ∧ InSW w L x' y' ∧ BeforeN x' y' b c) ∨
    (a = 1 ∧ ∃ x', x' < L + 1 ∧ ∃ y', y' < L + 1 ∧ InSW w L x' y' ∧ ShortW m r w L x' y' ∧
      BeforeN x' y' b c) ∨
    (a = 2 ∧ b = 0 ∧ c = 0 ∧ ∃ x', x' < L + 1 ∧ ∃ y', y' < L + 1 ∧ InSW w L x' y' ∧
      ShortW m r w L x' y'))

/-- The formula of `BeforeN`. -/
def beforeF {p : Nat} (x' y' x y : NumExpr p) : Fm p :=
  .or (Fm.lt y' y) (.and (Fm.eq y' y) (Fm.lt x' x))

theorem eval_beforeF {p : Nat} (w : Word) (x' y' x y : NumExpr p) (env : Env p) :
    (beforeF x' y' x y).eval w env ↔
      BeforeN (x'.eval env) (y'.eval env) (x.eval env) (y.eval env) := by
  simp only [beforeF, BeforeN, Fm.eval_or, Fm.eval_and, Fm.eval_lt, Fm.eval_eq]

/-- **The rule of the window `0`.** -/
def w0Body (m r : Nat) : Fm 5 :=
  .and (Fm.eq (.var 0) (.const 0))
    (.or (.and (Fm.eq (.var 3) (.const 0)) (Fm.ex2 (.add (.var 4) (.const 1))
        (.and (inSF (.var 6) (.var 1) (.var 0)) (beforeF (.var 1) (.var 0) (.var 4) (.var 3)))))
      (.or (.and (Fm.eq (.var 3) (.const 1)) (Fm.ex2 (.add (.var 4) (.const 1))
          (.and (inSF (.var 6) (.var 1) (.var 0)) (.and (shortF m r (.var 6) (.var 1) (.var 0))
            (beforeF (.var 1) (.var 0) (.var 4) (.var 3))))))
        (.and (Fm.eq (.var 3) (.const 2)) (.and (Fm.eq (.var 2) (.const 0))
          (.and (Fm.eq (.var 1) (.const 0)) (Fm.ex2 (.add (.var 4) (.const 1))
            (.and (inSF (.var 6) (.var 1) (.var 0)) (shortF m r (.var 6) (.var 1) (.var 0)))))))))

theorem eval_w0Body (m r : Nat) (w : Word) (L a b c d : Nat) :
    (w0Body m r).eval w (env4 a b c d L) ↔ W0RuleW m r w L a b c d := by
  simp only [w0Body, W0RuleW, Fm.eval_and, Fm.eval_or, Fm.eval_eq, Fm.eval_ex2, eval_inSF,
    eval_shortF, eval_beforeF, NumExpr.eval, extend_zero, extend_at_one, extend_at_two,
    extend_at_three, extend_at_four, extend_at_five, extend_at_six]

/-- The meaning of the window `0`. -/
def T0 (m r : Nat) (D : Cell → Prop) (a b c d : Nat) : Prop :=
  d = 0 ∧ ((a = 0 ∧ ∃ e, D e ∧ Before e ((b : Int), (c : Int))) ∨
    (a = 1 ∧ ∃ e, D e ∧ ShortCell m r D e ∧ Before e ((b : Int), (c : Int))) ∨
    (a = 2 ∧ b = 0 ∧ c = 0 ∧ ∃ e, D e ∧ ShortCell m r D e))

theorem w0RuleW_iff {m r : Nat} {w : Word} {L : Nat} {D : Cell → Prop} (h : ReadsSet w L D)
    (hpos : PosCells D) (a b c d : Nat) : W0RuleW m r w L a b c d ↔ T0 m r D a b c d := by
  have ex : ∀ (P : Cell → Prop), (∃ x', x' < L + 1 ∧ ∃ y', y' < L + 1 ∧ InSW w L x' y' ∧
      P ((x' : Int), (y' : Int))) ↔ ∃ e, D e ∧ P e := by
    intro P
    constructor
    · rintro ⟨x', _, y', _, hin, hP⟩
      exact ⟨_, (h x' y').mp hin, hP⟩
    · rintro ⟨e, he, hP⟩
      obtain ⟨x', y', rfl, _, _, hx, hy⟩ := h.bound hpos he
      exact ⟨x', by omega, y', by omega, (h x' y').mpr he, hP⟩
  have e0 := ex (fun e => Before e ((b : Int), (c : Int)))
  have e1 := ex (fun e => ShortCell m r D e ∧ Before e ((b : Int), (c : Int)))
  have e2 := ex (fun e => ShortCell m r D e)
  unfold W0RuleW T0
  simp only [before_natCast] at e0 e1
  rw [← e0, ← e1, ← e2]
  simp only [shortW_iff h hpos]

/-- **The window `0` after its fixed point.** -/
theorem w0_exact {K : Nat} (hK : 0 < K) (m r : Nat) {v : Word} {L : Nat} (hlaid : Laid K L v)
    {D : Cell → Prop} (hR : ReadsSet v L D) (hpos : PosCells D) :
    Agree (InWin L 0) v (winFix K 0 (w0Body m r) v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (winFix K 0 (w0Body m r) v) L 0 a b c d ↔ T0 m r D a b c d) := by
  refine winFix_exact hK (w0Body m r) hlaid.1 (fun _ _ _ _ _ _ _ _ => hlaid.zero) (T0 m r D)
    ?_ ?_
  · intro w hag _ a b c d _ _ _ _ hbody
    rw [eval_w0Body] at hbody
    exact (w0RuleW_iff (hR.of_agree hag (fun j hj => not_inWin_of_lt hj)) hpos a b c d).mp hbody
  · intro w hag hcl a b c d ha hb hc hd hT
    apply hcl a b c d ha hb hc hd
    rw [eval_w0Body]
    exact (w0RuleW_iff (hR.of_agree hag (fun j hj => not_inWin_of_lt hj)) hpos a b c d).mpr hT

/-! ## Window `1` -/

/-- The rule of the window `1` at the quadruple `(a, b, c, d)`: the cell `(b, c)` of the set is
the least cell, or it has a neighbor in the window. -/
def W1RuleW (w : Word) (L a b c d : Nat) : Prop :=
  a = 0 ∧ d = 0 ∧ InSW w L b c ∧ (¬ WBit w L 0 0 b c 0 ∨
    (b + 1 ≤ L ∧ WBit w L 1 0 (b + 1) c 0) ∨ (1 ≤ b ∧ WBit w L 1 0 (b - 1) c 0) ∨
    (c + 1 ≤ L ∧ WBit w L 1 0 b (c + 1) 0) ∨ (1 ≤ c ∧ WBit w L 1 0 b (c - 1) 0))

/-- **The rule of the window `1`.** -/
def w1Body : Fm 5 :=
  .and (Fm.eq (.var 3) (.const 0)) (.and (Fm.eq (.var 0) (.const 0))
    (.and (inSF (.var 4) (.var 2) (.var 1))
      (.or (notWinF 0 (.var 4) (.const 0) (.var 2) (.var 1) (.const 0))
      (.or (.and (.le (.add (.var 2) (.const 1)) (.var 4))
          (winF 1 (.var 4) (.const 0) (.add (.var 2) (.const 1)) (.var 1) (.const 0)))
      (.or (.and (.le (.const 1) (.var 2))
          (winF 1 (.var 4) (.const 0) (.sub (.var 2) (.const 1)) (.var 1) (.const 0)))
      (.or (.and (.le (.add (.var 1) (.const 1)) (.var 4))
          (winF 1 (.var 4) (.const 0) (.var 2) (.add (.var 1) (.const 1)) (.const 0)))
        (.and (.le (.const 1) (.var 1))
          (winF 1 (.var 4) (.const 0) (.var 2) (.sub (.var 1) (.const 1)) (.const 0)))))))))

theorem eval_w1Body (w : Word) (L a b c d : Nat) :
    w1Body.eval w (env4 a b c d L) ↔ W1RuleW w L a b c d := by
  simp only [w1Body, W1RuleW, Fm.eval_and, Fm.eval_or, Fm.eval_eq, Fm.eval_le, eval_inSF,
    eval_winF, eval_notWinF, NumExpr.eval, extend_zero, extend_at_one, extend_at_two,
    extend_at_three, extend_at_four]

/-- The meaning of the window `1`: the component of the least cell. -/
def T1 (D : Cell → Prop) (a b c d : Nat) : Prop :=
  a = 0 ∧ d = 0 ∧ ∃ c₀, IsLeastCell D c₀ ∧ comp D c₀ ((b : Int), (c : Int))

/-- **The window `1` after its fixed point.** -/
theorem w1_exact {K : Nat} (hK : 1 < K) (m r : Nat) {v : Word} {L : Nat}
    (hlen : v.length = L + K * quads L)
    (hz : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit v L 1 a b c d) {D : Cell → Prop}
    (hR : ReadsSet v L D) (hpos : PosCells D)
    (h0 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit v L 0 a b c d ↔ T0 m r D a b c d)) :
    Agree (InWin L 1) v (winFix K 1 w1Body v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (winFix K 1 w1Body v) L 1 a b c d ↔ T1 D a b c d) := by
  have notLeast : ∀ {w : Word}, Agree (InWin L 1) v w → ∀ x y : Nat, x ≤ L → y ≤ L →
      (¬ WBit w L 0 0 x y 0 ↔ ∀ e, D e → ¬ Before e ((x : Int), (y : Int))) := by
    intro w hag x y hx hy
    rw [hag.wbit (inWin_ne (inWin_wpos (by omega) hx hy (Nat.zero_le _)) (by omega)),
      h0 0 x y 0 (by omega) hx hy (by omega)]
    unfold T0
    constructor
    · intro hn e he hb
      exact hn ⟨rfl, Or.inl ⟨rfl, e, he, hb⟩⟩
    · rintro hn ⟨_, (⟨_, e, he, hb⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)⟩
      · exact hn e he hb
      · omega
      · omega
  refine winFix_exact hK w1Body hlen hz (T1 D) ?_ ?_
  · intro w hag hs a b c d ha hb hc hd hbody
    have hRw := hR.of_agree hag (fun j hj => not_inWin_of_lt hj)
    rw [eval_w1Body] at hbody
    obtain ⟨rfl, rfl, hin, hr⟩ := hbody
    have hD := (hRw b c).mp hin
    refine ⟨rfl, rfl, ?_⟩
    have nb : ∀ x y : Nat, x ≤ L → y ≤ L → WBit w L 1 0 x y 0 →
        Adjacent ((x : Int), (y : Int)) ((b : Int), (c : Int)) →
        ∃ c₀, IsLeastCell D c₀ ∧ comp D c₀ ((b : Int), (c : Int)) := by
      intro x y hx hy hbit hadj
      obtain ⟨_, _, c₀, hc₀, hcomp⟩ := hs 0 x y 0 (by omega) hx hy (by omega) hbit
      exact ⟨c₀, hc₀, comp_adj hcomp hadj hD⟩
    rcases hr with h1 | ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact ⟨_, ⟨hD, (notLeast hag b c hb hc).mp h1⟩, comp_self hD⟩
    · exact nb _ _ h2 hc h3 (by unfold Adjacent; dsimp only; omega)
    · exact nb _ _ (by omega) hc h3 (by unfold Adjacent; dsimp only; omega)
    · exact nb _ _ hb h2 h3 (by unfold Adjacent; dsimp only; omega)
    · exact nb _ _ hb (by omega) h3 (by unfold Adjacent; dsimp only; omega)
  · intro w hag hcl a b c d ha hb hc hd hT
    have hRw := hR.of_agree hag (fun j hj => not_inWin_of_lt hj)
    obtain ⟨rfl, rfl, c₀, hc₀, ⟨_, hj⟩⟩ := hT
    -- induction along the path from the least cell
    have key : ∀ e, Joined D c₀ e → ∀ x y : Nat, e = ((x : Int), (y : Int)) →
        WBit w L 1 0 x y 0 := by
      intro e hje
      induction hje with
      | refl =>
        intro x y he
        obtain ⟨x', y', he', _, _, hx', hy'⟩ := hR.bound hpos hc₀.1
        have hxy : x = x' ∧ y = y' := by
          rw [he] at he'
          exact ⟨by have := congrArg Prod.fst he'; dsimp only at this; omega,
            by have := congrArg Prod.snd he'; dsimp only at this; omega⟩
        obtain ⟨rfl, rfl⟩ := hxy
        apply hcl 0 x y 0 (by omega) (by omega) (by omega) (by omega)
        rw [eval_w1Body]
        refine ⟨rfl, rfl, (hRw x y).mpr (he ▸ hc₀.1), Or.inl ?_⟩
        rw [notLeast hag x y (by omega) (by omega), ← he]
        exact hc₀.2
      | @step e₁ e₂ hpath hadj hmem ih =>
        intro x y he
        obtain ⟨x₁, y₁, he₁, _, _, hx₁, hy₁⟩ := hR.bound hpos (hpath.mem hc₀.1)
        have hb₁ := ih x₁ y₁ he₁
        obtain ⟨x₂, y₂, he₂, _, _, hx₂, hy₂⟩ := hR.bound hpos hmem
        have hxy : x = x₂ ∧ y = y₂ := by
          rw [he] at he₂
          exact ⟨by have := congrArg Prod.fst he₂; dsimp only at this; omega,
            by have := congrArg Prod.snd he₂; dsimp only at this; omega⟩
        obtain ⟨rfl, rfl⟩ := hxy
        rw [he₁, he] at hadj
        unfold Adjacent at hadj
        dsimp only at hadj
        apply hcl 0 x y 0 (by omega) (by omega) (by omega) (by omega)
        rw [eval_w1Body]
        refine ⟨rfl, rfl, (hRw x y).mpr (he ▸ hmem), Or.inr ?_⟩
        rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
        · have e1 : x₁ = x := by omega
          have e2 : y₁ = y - 1 := by omega
          subst e1 e2
          exact Or.inr (Or.inr (Or.inr ⟨by omega, hb₁⟩))
        · have e1 : x₁ = x := by omega
          have e2 : y₁ = y + 1 := by omega
          subst e1 e2
          exact Or.inr (Or.inr (Or.inl ⟨by omega, hb₁⟩))
        · have e1 : x₁ = x - 1 := by omega
          have e2 : y₁ = y := by omega
          subst e1 e2
          exact Or.inr (Or.inl ⟨by omega, hb₁⟩)
        · have e1 : x₁ = x + 1 := by omega
          have e2 : y₁ = y := by omega
          subst e1 e2
          exact Or.inl ⟨by omega, hb₁⟩
    exact key _ hj b c rfl

end Tiling.Rect2
