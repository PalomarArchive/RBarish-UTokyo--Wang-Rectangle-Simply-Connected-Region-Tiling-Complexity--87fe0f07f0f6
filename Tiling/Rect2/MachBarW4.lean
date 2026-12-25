module

public import Tiling.Rect2.MachBarW34
import Lean.Elab.Tactic.Omega

/-!
# A bar and a second rectangle: the rules of the windows `3` and `4`

`w3_exact`: the window `3` holds the times that are not the time of the greatest height.
`w4_exact`: the window `4` holds the cells removed by the round and the fact that the selected
tile lies in the component.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Window `3` -/

/-- The rule of the window `3` at the quadruple `(a, b, c, d)`. -/
def W3RuleW (w : Word) (L a b c d : Nat) : Prop :=
  a = 0 ∧ c = 0 ∧ d = 0 ∧ ∃ i', i' < L + 1 ∧ ∃ e, e < L + 1 ∧ ∃ e', e' < L + 1 ∧
    WBit w L 2 1 b e 0 ∧ WBit w L 2 1 i' e' 0 ∧ (e < e' ∨ (e' = e ∧ i' < b))

/-- **The rule of the window `3`.** -/
def w3Body : Fm 5 :=
  .and (Fm.eq (.var 3) (.const 0)) (.and (Fm.eq (.var 1) (.const 0))
    (.and (Fm.eq (.var 0) (.const 0)) (.ex (.add (.var 4) (.const 1))
      (Fm.ex2 (.add (.var 5) (.const 1))
        (.and (winF 2 (.var 7) (.const 1) (.var 5) (.var 1) (.const 0))
          (.and (winF 2 (.var 7) (.const 1) (.var 2) (.var 0) (.const 0))
            (.or (Fm.lt (.var 1) (.var 0)) (.and (Fm.eq (.var 0) (.var 1))
              (Fm.lt (.var 2) (.var 5))))))))))

theorem eval_w3Body (w : Word) (L a b c d : Nat) :
    w3Body.eval w (env4 a b c d L) ↔ W3RuleW w L a b c d := by
  simp only [w3Body, W3RuleW, Fm.eval_and, Fm.eval_or, Fm.eval_eq, Fm.eval_lt, Fm.eval_ex,
    Fm.eval_ex2, eval_winF, NumExpr.eval, extend_zero, extend_at_one, extend_at_two,
    extend_at_three, extend_at_four, extend_at_five, extend_at_six, extend_at_seven]

/-- The meaning of the window `3`. -/
def T3 (m s : Nat) (D : Cell → Prop) (L a b c d : Nat) : Prop :=
  a = 0 ∧ c = 0 ∧ d = 0 ∧ ∃ c₀, IsLeastCell D c₀ ∧ ∃ i', i' ≤ L ∧
    ((blab m s (comp D c₀) c₀ b).len < (blab m s (comp D c₀) c₀ i').len ∨
      ((blab m s (comp D c₀) c₀ i').len = (blab m s (comp D c₀) c₀ b).len ∧ i' < b))

/-- The lengths in the window `2`, on words that agree with the result outside the windows from
`3` on. -/
theorem dep_iff {m s : Nat} {D : Cell → Prop} {L : Nat} {w : Word} (hL1 : 1 ≤ L)
    (h2 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit w L 2 a b c d ↔ T2 m s D a b c d))
    {i e : Nat} (hi : i ≤ L) (he : e ≤ L) :
    WBit w L 2 1 i e 0 ↔ ∃ c₀, IsLeastCell D c₀ ∧ (blab m s (comp D c₀) c₀ i).len = e := by
  rw [h2 1 i e 0 (by omega) hi he (by omega)]
  constructor
  · rintro ⟨c₀, hc₀, h⟩
    rcases h with ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨h, _⟩
    · omega
    · exact ⟨c₀, hc₀, h⟩
    · omega
  · rintro ⟨c₀, hc₀, h⟩
    exact ⟨c₀, hc₀, Or.inr (Or.inl ⟨rfl, rfl, h⟩)⟩

/-- **The window `3` after its fixed point.** -/
theorem w3_exact {K : Nat} (hK : 3 < K) {m s : Nat} {v : Word} {L : Nat} (hL1 : 1 ≤ L)
    (hlen : v.length = L + K * quads L)
    (hz : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit v L 3 a b c d) {D : Cell → Prop}
    (h2 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit v L 2 a b c d ↔ T2 m s D a b c d)) :
    Agree (InWin L 3) v (winFix K 3 w3Body v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (winFix K 3 w3Body v) L 3 a b c d ↔ T3 m s D L a b c d) := by
  have key : ∀ w, Agree (InWin L 3) v w → ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
      (W3RuleW w L a b c d ↔ T3 m s D L a b c d) := by
    intro w hag a b c d ha hb hc hd
    have h2w : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit w L 2 a b c d ↔ T2 m s D a b c d) := fun a b c d ha hb hc hd => by
      rw [hag.wbit (inWin_ne (inWin_wpos ha hb hc hd) (by omega))]
      exact h2 a b c d ha hb hc hd
    have hlenle := fun (c₀ : Cell) (i : Nat) => len_blab_le (m := m) (s := s) (comp D c₀) c₀ i
    constructor
    · rintro ⟨rfl, rfl, rfl, i', hi', e, he, e', he', h1, h2', hcmp⟩
      obtain ⟨c₀, hc₀, e1⟩ := (dep_iff hL1 h2w hb (by omega)).mp h1
      obtain ⟨c₁, hc₁, e2⟩ := (dep_iff hL1 h2w (by omega) (by omega)).mp h2'
      rw [← hc₀.unique hc₁] at e2
      exact ⟨rfl, rfl, rfl, c₀, hc₀, i', by omega, by rw [e1, e2]; exact hcmp⟩
    · rintro ⟨rfl, rfl, rfl, c₀, hc₀, i', hi', hcmp⟩
      have l1 := hlenle c₀ b
      have l2 := hlenle c₀ i'
      exact ⟨rfl, rfl, rfl, i', by omega, _, by omega, _, by omega,
        (dep_iff hL1 h2w hb (by omega)).mpr ⟨c₀, hc₀, rfl⟩,
        (dep_iff hL1 h2w hi' (by omega)).mpr ⟨c₀, hc₀, rfl⟩, hcmp⟩
  refine winFix_exact hK w3Body hlen hz (T3 m s D L) ?_ ?_
  · intro w hag _ a b c d ha hb hc hd hbody
    rw [eval_w3Body] at hbody
    exact (key w hag a b c d ha hb hc hd).mp hbody
  · intro w hag hcl a b c d ha hb hc hd hT
    exact hcl a b c d ha hb hc hd ((eval_w3Body w L a b c d).mpr
      ((key w hag a b c d ha hb hc hd).mpr hT))

/-- The times outside the window `3` are the time of the greatest height. -/
theorem top_iff {m s : Nat} {D : Cell → Prop} {L : Nat} {c₀ : Cell} (hc₀ : IsLeastCell D c₀)
    {i : Nat} (hi : i ≤ L) :
    ¬ T3 m s D L 0 i 0 0 ↔ IsTop (blab m s (comp D c₀) c₀) L i := by
  unfold T3 IsTop
  constructor
  · intro h
    refine ⟨hi, fun j hj => ?_, fun j hj => ?_⟩
    · apply Classical.byContradiction
      intro hlt
      exact h ⟨rfl, rfl, rfl, c₀, hc₀, j, hj, Or.inl (by omega)⟩
    · apply Classical.byContradiction
      intro hlt
      by_cases heq : (blab m s (comp D c₀) c₀ j).len = (blab m s (comp D c₀) c₀ i).len
      · exact h ⟨rfl, rfl, rfl, c₀, hc₀, j, by omega, Or.inr ⟨heq, hj⟩⟩
      · exact h ⟨rfl, rfl, rfl, c₀, hc₀, j, by omega, Or.inl (by omega)⟩
  · rintro ⟨_, h1, h2⟩ ⟨_, _, _, c₁, hc₁, j, hj, hcmp⟩
    rw [← hc₀.unique hc₁] at hcmp
    rcases hcmp with h | ⟨h, h'⟩
    · have := h1 j hj; omega
    · have := h2 j h'; omega

/-! ## Window `4` -/

section formulas

variable {p : Nat}

/-- The formula of `InsideW`. -/
def insideF (L ax ay : NumExpr p) (wd ht : Nat) : Fm p :=
  Fm.allOf ((List.range wd).map fun t => Fm.allOf ((List.range ht).map fun t' =>
    .and (.le (.add ax (.const t)) L) (.and (.le (.add ay (.const t')) L)
      (inCF L (.add ax (.const t)) (.add ay (.const t'))))))

theorem eval_insideF (w : Word) (L ax ay : NumExpr p) (wd ht : Nat) (env : Env p) :
    (insideF L ax ay wd ht).eval w env ↔
      InsideW w (L.eval env) (ax.eval env) (ay.eval env) wd ht := by
  simp only [insideF, InsideW, eval_allOf_range, Fm.eval_and, Fm.eval_le, inCF, eval_winF,
    NumExpr.eval]

/-- The rectangle `wd × ht` at `(ax, ay)` lies in the window `1`, and contains `(x, y)` if `rem`. -/
def rectF (rem : Bool) (L ax ay : NumExpr p) (wd ht : Nat) (x y : NumExpr p) : Fm p :=
  .and (insideF L ax ay wd ht) (if rem then .and (.le ax x) (.and (Fm.lt x (.add ax (.const wd)))
    (.and (.le ay y) (Fm.lt y (.add ay (.const ht))))) else .tt)

/-- The property of the selected rectangle. -/
def RectP (w : Word) (L : Nat) (rem : Bool) (x y ax ay wd ht : Nat) : Prop :=
  InsideW w L ax ay wd ht ∧ (rem = true → ax ≤ x ∧ x < ax + wd ∧ ay ≤ y ∧ y < ay + ht)

theorem eval_rectF (rem : Bool) (w : Word) (L ax ay : NumExpr p) (wd ht : Nat) (x y : NumExpr p)
    (env : Env p) :
    (rectF rem L ax ay wd ht x y).eval w env ↔
      RectP w (L.eval env) rem (x.eval env) (y.eval env) (ax.eval env) (ay.eval env) wd ht := by
  unfold rectF RectP
  cases rem <;> simp [eval_insideF, NumExpr.eval]

/-- The formula of `SelBranchW` with the property `RectP`. -/
def selBranchF (m r s : Nat) (rem : Bool) (L vx vy c x y : NumExpr p) : Fm p :=
  .or (.and (inCF L vx vy) (.and (Fm.lt c (.const m)) (.and (.le c vx)
      (rectF rem L (.sub vx c) vy m 1 x y))))
    (.or (.and (notInCF L vx vy) (.and (Fm.lt c (.const m)) (.and (.le c vx)
        (.and (.le (.const 1) vy) (rectF rem L (.sub vx c) (.sub vy (.const 1)) m 1 x y)))))
      (.or (.and (inCF L vx vy) (.and (Fm.lt (.const m) c) (.and (.le (.sub c (.const m)) vy)
          (rectF rem L vx (.sub vy (.sub c (.const m))) r s x y))))
        (.and (notInCF L vx vy) (.and (Fm.lt (.const m) c) (.and (.le (.const r) vx)
          (.and (.le (.sub c (.const m)) vy)
            (rectF rem L (.sub vx (.const r)) (.sub vy (.sub c (.const m))) r s x y)))))))

theorem eval_selBranchF (m r s : Nat) (rem : Bool) (w : Word) (L vx vy c x y : NumExpr p)
    (env : Env p) :
    (selBranchF m r s rem L vx vy c x y).eval w env ↔
      SelBranchW m r s w (L.eval env) (vx.eval env) (vy.eval env) (c.eval env)
        (RectP w (L.eval env) rem (x.eval env) (y.eval env)) := by
  simp only [selBranchF, SelBranchW, inCF, notInCF, Fm.eval_or, Fm.eval_and, Fm.eval_lt,
    Fm.eval_le, eval_winF, eval_notWinF, eval_rectF, NumExpr.eval]

end formulas

/-- The selection at the time of the greatest height, read on the word. -/
def SelW (m r s : Nat) (w : Word) (L : Nat) (rem : Bool) (x y : Nat) : Prop :=
  ∃ i, i < L + 1 ∧ ¬ WBit w L 3 0 i 0 0 ∧ ∃ e, e < L ∧ WBit w L 2 1 i (e + 1) 0 ∧
    ∃ c, c < L + 1 ∧ WBit w L 2 2 i e c ∧ ∃ vx, vx < L + 1 ∧ ∃ vy, vy < L + 1 ∧
      WBit w L 2 0 i vx vy ∧ SelBranchW m r s w L vx vy c (RectP w L rem x y)

/-- The formula of `SelW`. -/
def selF {p : Nat} (m r s : Nat) (rem : Bool) (L x y : NumExpr p) : Fm p :=
  .ex (.add L (.const 1)) (.and (notWinF 3 L.lift (.const 0) (.var 0) (.const 0) (.const 0))
    (.ex L.lift (.and (winF 2 L.lift.lift (.const 1) (.var 1) (.add (.var 0) (.const 1)) (.const 0))
      (.ex (.add L.lift.lift (.const 1)) (.and (winF 2 L.lift.lift.lift (.const 2) (.var 2) (.var 1)
          (.var 0))
        (Fm.ex2 (.add L.lift.lift.lift (.const 1))
          (.and (winF 2 L.lift.lift.lift.lift.lift (.const 0) (.var 4) (.var 1) (.var 0))
            (selBranchF m r s rem L.lift.lift.lift.lift.lift (.var 1) (.var 0) (.var 2)
              x.lift.lift.lift.lift.lift y.lift.lift.lift.lift.lift))))))))

theorem eval_selF {p : Nat} (m r s : Nat) (rem : Bool) (w : Word) (L x y : NumExpr p)
    (env : Env p) :
    (selF m r s rem L x y).eval w env ↔
      SelW m r s w (L.eval env) rem (x.eval env) (y.eval env) := by
  simp only [selF, SelW, Fm.eval_ex, Fm.eval_ex2, Fm.eval_and, eval_winF, eval_notWinF,
    eval_selBranchF, NumExpr.eval, NumExpr.eval_lift, extend_zero, extend_at_one, extend_at_two,
    extend_at_three, extend_at_four]

/-- The cell `(x, y)` lies in the row of the least short cell. -/
def RemShortW (m r : Nat) (w : Word) (L x y : Nat) : Prop :=
  WBit w L 0 2 0 0 0 ∧ ∃ x', x' < L + 1 ∧ ∃ y', y' < L + 1 ∧ InSW w L x' y' ∧ ShortW m r w L x' y' ∧
    ¬ WBit w L 0 1 x' y' 0 ∧ ∃ v, v < r ∧ 1 ≤ v ∧ RowW w L x' y' (v * m) ∧ y = y' ∧ x' ≤ x ∧
      x < x' + v * m

/-- The formula of `RemShortW`. -/
def remShortF {p : Nat} (m r : Nat) (L x y : NumExpr p) : Fm p :=
  .and (winF 0 L (.const 2) (.const 0) (.const 0) (.const 0)) (Fm.ex2 (.add L (.const 1))
    (.and (inSF L.lift.lift (.var 1) (.var 0)) (.and (shortF m r L.lift.lift (.var 1) (.var 0))
      (.and (notWinF 0 L.lift.lift (.const 1) (.var 1) (.var 0) (.const 0))
        (Fm.anyOf ((List.range r).map fun v => .and (Fm.ofBool (decide (1 ≤ v)))
          (.and (rowF L.lift.lift (.var 1) (.var 0) (v * m)) (.and (Fm.eq y.lift.lift (.var 0))
            (.and (.le (.var 1) x.lift.lift)
              (Fm.lt x.lift.lift (.add (.var 1) (.const (v * m)))))))))))))

theorem eval_remShortF {p : Nat} (m r : Nat) (w : Word) (L x y : NumExpr p) (env : Env p) :
    (remShortF m r L x y).eval w env ↔ RemShortW m r w (L.eval env) (x.eval env) (y.eval env) := by
  simp only [remShortF, RemShortW, Fm.eval_and, Fm.eval_ex2, eval_winF, eval_notWinF, eval_inSF,
    eval_shortF, eval_anyOf_range, Fm.eval_ofBool, decide_eq_true_eq, eval_rowF, Fm.eval_eq,
    Fm.eval_le, Fm.eval_lt, NumExpr.eval, NumExpr.eval_lift, extend_zero, extend_at_one]

/-- The rule of the window `4` at the quadruple `(a, b, c, d)`. -/
def W4RuleW (m r s : Nat) (w : Word) (L a b c d : Nat) : Prop :=
  (a = 0 ∧ d = 0 ∧ (RemShortW m r w L b c ∨ (¬ WBit w L 0 2 0 0 0 ∧ SelW m r s w L true b c))) ∨
  (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ SelW m r s w L false 0 0)

/-- **The rule of the window `4`.** -/
def w4Body (m r s : Nat) : Fm 5 :=
  .or (.and (Fm.eq (.var 3) (.const 0)) (.and (Fm.eq (.var 0) (.const 0))
      (.or (remShortF m r (.var 4) (.var 2) (.var 1))
        (.and (notWinF 0 (.var 4) (.const 2) (.const 0) (.const 0) (.const 0))
          (selF m r s true (.var 4) (.var 2) (.var 1))))))
    (.and (Fm.eq (.var 3) (.const 1)) (.and (Fm.eq (.var 2) (.const 0))
      (.and (Fm.eq (.var 1) (.const 0)) (.and (Fm.eq (.var 0) (.const 0))
        (selF m r s false (.var 4) (.const 0) (.const 0))))))

theorem eval_w4Body (m r s : Nat) (w : Word) (L a b c d : Nat) :
    (w4Body m r s).eval w (env4 a b c d L) ↔ W4RuleW m r s w L a b c d := by
  simp only [w4Body, W4RuleW, Fm.eval_or, Fm.eval_and, Fm.eval_eq, eval_remShortF, eval_notWinF,
    eval_selF, NumExpr.eval, extend_zero, extend_at_one, extend_at_two, extend_at_three,
    extend_at_four]

end Tiling.Rect2
