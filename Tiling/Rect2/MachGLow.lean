module

public import Tiling.Rect2.MachGFrontC
import Lean.Elab.Tactic.Omega

/-!
# The low element and the test of the first labels

The search of a round runs in the frame of the round, once for each pair of virtual tiles
(`mm × nn` and `rr × ss`). Its first two windows:

* the window of the low element (`lowBody`): `(0, e, ℓ, 0)` if `e` is the exponent of the last
  syllable `H^e` of the first label `g` at the left end of the chosen edge (`e = 0` if the last
  syllable is not a power of `H`) and `ℓ` is the number of the other syllables, so that the
  first `ℓ` codes of `g` are the codes of the low element; `(1, 0, 0, 0)` if the copy of the
  virtual `R` whose top contains the chosen edge with low vertical sides is not inside the
  virtual cells;
* the window of the failed tests of the first labels (`g1Body`): `(0, x, y, 0)` if some visit of
  the first walk at the virtual point `(x, y)` carries a label that is not the low element
  followed by the power `H^(x + e - xt)`.

Every rule reads earlier windows through guarded reads, and every window is exactly its rule
applied to the relations of the windows it reads (`wLo_exact`, `wG1_exact`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Rules -/

/-- The length of the label at the time `t` (window read by `rl`, tag `1`) is not `v`. -/
def LenNe (rl : Rel4) (L t v : Nat) : Prop := ∃ e', e' < L + 1 ∧ rl 1 t e' 0 ∧ e' ≠ v

/-- The exponent `e` and the length `ℓ` of the low element. -/
def LowER (r2 r6 r9 : Rel4) (mm L e ℓ : Nat) : Prop :=
  ∃ tE, tE < L + 1 ∧ r9 0 tE 0 0 ∧ ∃ gl, gl < L + 1 ∧ r2 1 tE gl 0 ∧
    ((1 ≤ gl ∧ r6 3 tE (gl - 1) e ∧ e < mm ∧ ℓ + 1 = gl) ∨
     (e = 0 ∧ ℓ = gl ∧ (gl = 0 ∨ ∃ c, c < L + 1 ∧ r6 3 tE (gl - 1) c ∧ mm < c)))

/-- The virtual `R` at the chosen edge is not inside the virtual cells. -/
def RFailR (r2 r6 r9 : Rel4) (mm nn L : Nat) : Prop :=
  ∃ e, e < L + 1 ∧ ∃ ℓ, ℓ < L + 1 ∧ LowER r2 r6 r9 mm L e ℓ ∧
    ∃ xt, xt < L + 1 ∧ ∃ yt, yt < L + 1 ∧ r9 1 xt yt 0 ∧
      (xt < e ∨ yt < nn ∨ L + e < xt + mm ∨
        ∃ x, x < L + 1 ∧ ∃ y, y < L + 1 ∧ xt ≤ x + e ∧ x + e < xt + mm ∧ yt ≤ y + nn ∧
          y < yt ∧ ¬ r6 0 x y 0)

/-- **The rule of the window of the low element.** -/
def LowR (mm nn : Nat) (r2 r6 r9 : Rel4) (L a b c d : Nat) : Prop :=
  (a = 0 ∧ d = 0 ∧ LowER r2 r6 r9 mm L b c) ∨
  (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ RFailR r2 r6 r9 mm nn L)

/-- The test of the first label at the time `t₁` of the first walk, at the virtual abscissa `x`,
fails (with the constants `tE`, `xt`, `e`, `ℓ`). -/
def G1TestFail (mm : Nat) (r2 r6 r8 : Rel4) (L t₁ x tE xt e ℓ : Nat) : Prop :=
  (1 ≤ ℓ ∧ r8 0 t₁ tE (ℓ - 1)) ∨
  ((LenNe r2 L t₁ ℓ ∨ ¬ DvdN mm (x + e) xt) ∧
   (LenNe r2 L t₁ (ℓ + 1) ∨
     ∃ c, c < L + 1 ∧ r6 3 t₁ ℓ c ∧ (mm ≤ c ∨ ¬ DvdN mm (x + e) (xt + c))))

/-- **The rule of the window of the failed tests of the first labels.** -/
def G1R (mm : Nat) (r2 r6 r8 r9 rLo : Rel4) (L a b c d : Nat) : Prop :=
  a = 0 ∧ d = 0 ∧ ∃ t₁, t₁ < L + 1 ∧ r6 1 t₁ b c ∧
    ∃ tE, tE < L + 1 ∧ r9 0 tE 0 0 ∧ ∃ xt, xt < L + 1 ∧ ∃ yt, yt < L + 1 ∧ r9 1 xt yt 0 ∧
      ∃ e, e < L + 1 ∧ ∃ ℓ, ℓ < L + 1 ∧ rLo 0 e ℓ 0 ∧ G1TestFail mm r2 r6 r8 L t₁ b tE xt e ℓ

/-! ## Formulas -/

section formulas

variable {k : Nat}

/-- The formula of `LenNe` for the window `kW`. -/
def lenNeF (kW : Nat) (L t v : NumExpr k) : Fm k :=
  .ex (.add L (.const 1)) (.and (rdF kW L.lift (.const 1) t.lift (.var 0) (.const 0))
    (Fm.ne (.var 0) v.lift))

theorem eval_lenNeF (kW : Nat) (w : Word) (L t v : NumExpr k) (env : Env k) :
    (lenNeF kW L t v).eval w env ↔ LenNe (WR w (L.eval env) kW) (L.eval env) (t.eval env)
      (v.eval env) := by
  simp only [lenNeF, LenNe, Fm.eval_ex, Fm.eval_and, eval_rdF, Fm.eval_ne, NumExpr.eval,
    NumExpr.eval_lift, extend_zero]

/-- The formula of `LowER`. -/
def lowEF (mm : Nat) (L e ℓ : NumExpr k) : Fm k :=
  .ex (.add L (.const 1))
    (.and (rdF 9 L.lift (.const 0) (.var 0) (.const 0) (.const 0))
      (.ex (.add L.lift (.const 1))
        (.and (rdF 2 L.lift.lift (.const 1) (.var 1) (.var 0) (.const 0))
          (.or (.and (.le (.const 1) (.var 0))
              (.and (rdF 6 L.lift.lift (.const 3) (.var 1) (.sub (.var 0) (.const 1)) e.lift.lift)
                (.and (Fm.lt e.lift.lift (.const mm))
                  (Fm.eq (.add ℓ.lift.lift (.const 1)) (.var 0)))))
            (.and (Fm.eq e.lift.lift (.const 0)) (.and (Fm.eq ℓ.lift.lift (.var 0))
              (.or (Fm.eq (.var 0) (.const 0))
                (.ex (.add L.lift.lift (.const 1))
                  (.and (rdF 6 L.lift.lift.lift (.const 3) (.var 2) (.sub (.var 1) (.const 1))
                    (.var 0)) (Fm.lt (.const mm) (.var 0)))))))))))

theorem eval_lowEF (mm : Nat) (w : Word) (L e ℓ : NumExpr k) (env : Env k) :
    (lowEF mm L e ℓ).eval w env ↔ LowER (WR w (L.eval env) 2) (WR w (L.eval env) 6)
      (WR w (L.eval env) 9) mm (L.eval env) (e.eval env) (ℓ.eval env) := by
  simp only [lowEF, LowER, Fm.eval_ex, Fm.eval_and, Fm.eval_or, Fm.eval_eq, Fm.eval_lt,
    Fm.eval_le, eval_rdF, NumExpr.eval, NumExpr.eval_lift, extend_zero, extend_at_one,
    extend_at_two]

/-- The formula of `RFailR`. -/
def rfailF (mm nn : Nat) (L : NumExpr k) : Fm k :=
  .ex (.add L (.const 1)) (.ex (.add L.lift (.const 1))
    (.and (lowEF mm L.lift.lift (.var 1) (.var 0))
      (.ex (.add L.lift.lift (.const 1)) (.ex (.add L.lift.lift.lift (.const 1))
        (.and (rdF 9 L.lift.lift.lift.lift (.const 1) (.var 1) (.var 0) (.const 0))
          (.or (Fm.lt (.var 1) (.var 3))
            (.or (Fm.lt (.var 0) (.const nn))
              (.or (Fm.lt (.add L.lift.lift.lift.lift (.var 3)) (.add (.var 1) (.const mm)))
                (.ex (.add L.lift.lift.lift.lift (.const 1))
                  (.ex (.add L.lift.lift.lift.lift.lift (.const 1))
                    (.and (.le (.var 3) (.add (.var 1) (.var 5)))
                      (.and (Fm.lt (.add (.var 1) (.var 5)) (.add (.var 3) (.const mm)))
                        (.and (.le (.var 2) (.add (.var 0) (.const nn)))
                          (.and (Fm.lt (.var 0) (.var 2))
                            (nrdF 6 L.lift.lift.lift.lift.lift.lift (.const 0) (.var 1) (.var 0)
                              (.const 0))))))))))))))))

theorem eval_rfailF (mm nn : Nat) (w : Word) (L : NumExpr k) (env : Env k) :
    (rfailF mm nn L).eval w env ↔ RFailR (WR w (L.eval env) 2) (WR w (L.eval env) 6)
      (WR w (L.eval env) 9) mm nn (L.eval env) := by
  simp only [rfailF, RFailR, eval_lowEF, Fm.eval_ex, Fm.eval_and, Fm.eval_or, Fm.eval_lt,
    Fm.eval_le, eval_rdF, eval_nrdF, NumExpr.eval, NumExpr.eval_lift, extend_zero,
    extend_at_one, extend_at_two, extend_at_three, extend_at_four, extend_at_five]

/-- The formula of `G1TestFail`. -/
def g1TestFailF (mm : Nat) (L t₁ x tE xt e ℓ : NumExpr k) : Fm k :=
  .or (.and (.le (.const 1) ℓ) (rdF 8 L (.const 0) t₁ tE (.sub ℓ (.const 1))))
    (.and (.or (lenNeF 2 L t₁ ℓ) (ndvdF mm (.add x e) xt))
      (.or (lenNeF 2 L t₁ (.add ℓ (.const 1)))
        (.ex (.add L (.const 1)) (.and (rdF 6 L.lift (.const 3) t₁.lift ℓ.lift (.var 0))
          (.or (.le (.const mm) (.var 0))
            (ndvdF mm (.add x.lift e.lift) (.add xt.lift (.var 0))))))))

theorem eval_g1TestFailF {mm : Nat} (hmm : 0 < mm) (w : Word) (L t₁ x tE xt e ℓ : NumExpr k)
    (env : Env k) :
    (g1TestFailF mm L t₁ x tE xt e ℓ).eval w env ↔
      G1TestFail mm (WR w (L.eval env) 2) (WR w (L.eval env) 6) (WR w (L.eval env) 8)
        (L.eval env) (t₁.eval env) (x.eval env) (tE.eval env) (xt.eval env) (e.eval env)
        (ℓ.eval env) := by
  simp only [g1TestFailF, G1TestFail, eval_lenNeF, eval_ndvdF hmm, Fm.eval_ex, Fm.eval_and,
    Fm.eval_or, Fm.eval_le, eval_rdF, NumExpr.eval, NumExpr.eval_lift, extend_zero]

end formulas

/-- **The rule of the window of the low element.** -/
def lowBody (mm nn : Nat) : Fm 5 :=
  .or (.and (Fm.eq (.var 3) (.const 0)) (.and (Fm.eq (.var 0) (.const 0))
      (lowEF mm (.var 4) (.var 2) (.var 1))))
    (.and (Fm.eq (.var 3) (.const 1)) (.and (Fm.eq (.var 2) (.const 0))
      (.and (Fm.eq (.var 1) (.const 0)) (.and (Fm.eq (.var 0) (.const 0))
        (rfailF mm nn (.var 4))))))

theorem eval_lowBody (mm nn : Nat) (w : Word) (L a b c d : Nat) :
    (lowBody mm nn).eval w (env4 a b c d L) ↔
      LowR mm nn (WR w L 2) (WR w L 6) (WR w L 9) L a b c d := by
  simp only [lowBody, LowR, eval_lowEF, eval_rfailF, Fm.eval_or, Fm.eval_and, Fm.eval_eq,
    NumExpr.eval, extend_zero, extend_at_one, extend_at_two, extend_at_three, extend_at_four]

/-- **The rule of the window of the failed tests of the first labels**, reading the window of
the low element `kLo`. -/
def g1Body (mm kLo : Nat) : Fm 5 :=
  .and (Fm.eq (.var 3) (.const 0)) (.and (Fm.eq (.var 0) (.const 0))
    (.ex (.add (.var 4) (.const 1))
      (.and (rdF 6 (.var 5) (.const 1) (.var 0) (.var 3) (.var 2))
        (.ex (.add (.var 5) (.const 1))
          (.and (rdF 9 (.var 6) (.const 0) (.var 0) (.const 0) (.const 0))
            (.ex (.add (.var 6) (.const 1)) (.ex (.add (.var 7) (.const 1))
              (.and (rdF 9 (.var 8) (.const 1) (.var 1) (.var 0) (.const 0))
                (.ex (.add (.var 8) (.const 1)) (.ex (.add (.var 9) (.const 1))
                  (.and (rdF kLo (.var 10) (.const 0) (.var 1) (.var 0) (.const 0))
                    (g1TestFailF mm (.var 10) (.var 5) (.var 8) (.var 4) (.var 3) (.var 1)
                      (.var 0)))))))))))))

theorem eval_g1Body {mm : Nat} (hmm : 0 < mm) (kLo : Nat) (w : Word) (L a b c d : Nat) :
    (g1Body mm kLo).eval w (env4 a b c d L) ↔
      G1R mm (WR w L 2) (WR w L 6) (WR w L 8) (WR w L 9) (WR w L kLo) L a b c d := by
  simp only [g1Body, G1R, eval_g1TestFailF hmm, Fm.eval_ex, Fm.eval_and, Fm.eval_eq,
    eval_rdF, NumExpr.eval, extend_zero, extend_at_one, extend_at_two, extend_at_three,
    extend_at_four, extend_at_five, extend_at_six, extend_at_seven, extend_at_eight,
    extend_at_nine, extend_at_ten]

/-! ## Exactness -/

/-- **The window of the low element after its fixed point.** -/
theorem wLo_exact {K kLo : Nat} (hK : kLo < K) (hk : 10 ≤ kLo) (mm nn : Nat) {v : Word}
    {L : Nat} (hlen : v.length = L + K * quads L)
    (hz : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit v L kLo a b c d)
    {r2 r6 r9 : Rel4} (e2 : WR v L 2 = r2) (e6 : WR v L 6 = r6) (e9 : WR v L 9 = r9) :
    Agree (InWin L kLo) v (winFix K kLo (lowBody mm nn) v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (winFix K kLo (lowBody mm nn) v) L kLo a b c d ↔
          LowR mm nn r2 r6 r9 L a b c d) := by
  refine winFix_exact_nr hK (lowBody mm nn) hlen hz _ ?_
  intro w hag a b c d _ _ _ _
  rw [eval_lowBody, wr_keep (by omega) hag, wr_keep (by omega) hag, wr_keep (by omega) hag,
    e2, e6, e9]

/-- **The window of the failed tests of the first labels after its fixed point.** -/
theorem wG1_exact {K kLo kG : Nat} (hK : kG < K) (hk : 10 ≤ kG) (hkLo : kLo ≠ kG) {mm : Nat}
    (hmm : 0 < mm) {v : Word} {L : Nat} (hlen : v.length = L + K * quads L)
    (hz : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit v L kG a b c d)
    {r2 r6 r8 r9 rLo : Rel4} (e2 : WR v L 2 = r2) (e6 : WR v L 6 = r6) (e8 : WR v L 8 = r8)
    (e9 : WR v L 9 = r9) (eLo : WR v L kLo = rLo) :
    Agree (InWin L kG) v (winFix K kG (g1Body mm kLo) v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (winFix K kG (g1Body mm kLo) v) L kG a b c d ↔
          G1R mm r2 r6 r8 r9 rLo L a b c d) := by
  refine winFix_exact_nr hK (g1Body mm kLo) hlen hz _ ?_
  intro w hag a b c d _ _ _ _
  rw [eval_g1Body hmm, wr_keep (by omega) hag, wr_keep (by omega) hag, wr_keep (by omega) hag,
    wr_keep (by omega) hag, wr_keep hkLo hag, e2, e6, e8, e9, eLo]

end Tiling.Rect2
