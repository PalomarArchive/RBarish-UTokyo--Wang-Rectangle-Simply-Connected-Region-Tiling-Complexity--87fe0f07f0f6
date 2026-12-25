module

public import Tiling.Rect2.MachGLow
import Lean.Elab.Tactic.Omega

/-!
# The local tests of a run

In the frame of a round, with the second labels normalized at the point of the chosen edge, a
lower edge is a visit `t₀` of the second walk. The codes of its label give the runs of a proposed
stair from the top down (the window of the runs): the run at the position `j` of the code list
has the bottom `yB` and the top `yT` (the chosen edge for the first run, the bottom of the run at
`j - 2` otherwise). The window of the *bad* left ends (`badBody`) holds `(0, t₀, j, A)` if the
left end `A` fails one of the local tests of this run:

* `A` is not low (`mm ∤ A + e - xt`), or the run does not fit below `L`;
* some cell of the run is not a virtual cell;
* at a virtual point `(x, yB)` of the bottom with no virtual cell below, or `(x, yT)` of the top
  with no virtual cell above, the first label fails its test (window of the failed tests of the
  first labels), or some visit of the second walk carries a label that is not the prescribed one:
  at the bottom the codes up to the position `j` of the label at `t₀` followed by
  `h^(x - A)`; at the top of the first run `h^(x - X)`; at the top of a later run the codes up to
  the position `j - 2` followed by `h^(x + e₁ - A)`, where `e₁` is the code at the position
  `j - 1`.

`wBad_exact` describes the window.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Rules -/

/-- The top of the run at the position `j` of the code list of the label at `t₀`. -/
def TopOfR (r9 rRu : Rel4) (L t₀ j yT : Nat) : Prop :=
  (j ≤ 1 ∧ ∃ xt, xt < L + 1 ∧ r9 1 xt yT 0) ∨ (2 ≤ j ∧ rRu 0 t₀ (j - 2) yT)

/-- The test of the second label at the time `t₂` at a bottom point `(x, _)` of the run fails. -/
def G2BotFail (rr : Nat) (r5 r6 r7 : Rel4) (L t₂ t₀ j A x : Nat) : Prop :=
  r7 0 t₂ t₀ j ∨
  ((LenNe r5 L t₂ (j + 1) ∨ ¬ DvdN rr x A) ∧
   (LenNe r5 L t₂ (j + 2) ∨
     ∃ c, c < L + 1 ∧ r6 4 t₂ (j + 1) c ∧ (rr ≤ c ∨ ¬ DvdN rr x (A + c))))

/-- The test of the second label at the time `t₂` at a top point `(x, _)` of the run fails. -/
def G2TopFail (rr : Nat) (r5 r6 r7 : Rel4) (L t₂ t₀ j A x X : Nat) : Prop :=
  (j ≤ 1 ∧ (LenNe r5 L t₂ 0 ∨ ¬ DvdN rr x X) ∧
    (LenNe r5 L t₂ 1 ∨ ∃ c, c < L + 1 ∧ r6 4 t₂ 0 c ∧ (rr ≤ c ∨ ¬ DvdN rr x (X + c)))) ∨
  (2 ≤ j ∧ ∃ e₁, e₁ < L + 1 ∧ r6 4 t₀ (j - 1) e₁ ∧
    (r7 0 t₂ t₀ (j - 2) ∨
      ((LenNe r5 L t₂ (j - 1) ∨ ¬ DvdN rr (x + e₁) A) ∧
       (LenNe r5 L t₂ j ∨
         ∃ c, c < L + 1 ∧ r6 4 t₂ (j - 1) c ∧ (rr ≤ c ∨ ¬ DvdN rr (x + e₁) (A + c))))))

/-- The left end `A` of the run with the bottom `yB` and the top `yT` fails a local test. -/
def BadCore (mm rr : Nat) (r5 r6 r7 rG1 : Rel4) (L t₀ j A yB yT xt X e : Nat) : Prop :=
  ¬ DvdN mm (A + e) xt ∨ L < A + mm * rr ∨
  ∃ x, x < L + 1 ∧ A ≤ x ∧ x < A + mm * rr ∧
    ((∃ y, y < L + 1 ∧ yB ≤ y ∧ y < yT ∧ ¬ r6 0 x y 0) ∨
     (1 ≤ yB ∧ ¬ r6 0 x (yB - 1) 0 ∧
       (rG1 0 x yB 0 ∨ ∃ t₂, t₂ < L + 1 ∧ r6 2 t₂ x yB ∧ G2BotFail rr r5 r6 r7 L t₂ t₀ j A x)) ∨
     (¬ r6 0 x yT 0 ∧
       (rG1 0 x yT 0 ∨ ∃ t₂, t₂ < L + 1 ∧ r6 2 t₂ x yT ∧
         G2TopFail rr r5 r6 r7 L t₂ t₀ j A x X)))

/-- **The rule of the window of the bad left ends.** -/
def BadR (mm rr : Nat) (r5 r6 r7 r9 rRu rLo rG1 : Rel4) (L a b c d : Nat) : Prop :=
  a = 0 ∧ ∃ yB, yB < L + 1 ∧ rRu 0 b c yB ∧ ∃ yT, yT < L + 1 ∧ TopOfR r9 rRu L b c yT ∧
    ∃ xt, xt < L + 1 ∧ ∃ yt, yt < L + 1 ∧ r9 1 xt yt 0 ∧ ∃ X, X < L + 1 ∧ r9 2 X 0 0 ∧
      ∃ e, e < L + 1 ∧ ∃ ℓ, ℓ < L + 1 ∧ rLo 0 e ℓ 0 ∧
        BadCore mm rr r5 r6 r7 rG1 L b c d yB yT xt X e

/-! ## Formulas -/

section formulas

variable {k : Nat}

/-- The formula of `TopOfR`. -/
def topOfF (kRu : Nat) (L t₀ j yT : NumExpr k) : Fm k :=
  .or (.and (.le j (.const 1)) (.ex (.add L (.const 1))
      (rdF 9 L.lift (.const 1) (.var 0) yT.lift (.const 0))))
    (.and (.le (.const 2) j) (rdF kRu L (.const 0) t₀ (.sub j (.const 2)) yT))

theorem eval_topOfF (kRu : Nat) (w : Word) (L t₀ j yT : NumExpr k) (env : Env k) :
    (topOfF kRu L t₀ j yT).eval w env ↔ TopOfR (WR w (L.eval env) 9) (WR w (L.eval env) kRu)
      (L.eval env) (t₀.eval env) (j.eval env) (yT.eval env) := by
  simp only [topOfF, TopOfR, Fm.eval_or, Fm.eval_and, Fm.eval_le, Fm.eval_ex, eval_rdF,
    NumExpr.eval, NumExpr.eval_lift, extend_zero]

/-- The formula of `G2BotFail`. -/
def g2BotFailF (rr : Nat) (L t₂ t₀ j A x : NumExpr k) : Fm k :=
  .or (rdF 7 L (.const 0) t₂ t₀ j)
    (.and (.or (lenNeF 5 L t₂ (.add j (.const 1))) (ndvdF rr x A))
      (.or (lenNeF 5 L t₂ (.add j (.const 2)))
        (.ex (.add L (.const 1))
          (.and (rdF 6 L.lift (.const 4) t₂.lift (.add j.lift (.const 1)) (.var 0))
            (.or (.le (.const rr) (.var 0)) (ndvdF rr x.lift (.add A.lift (.var 0))))))))

theorem eval_g2BotFailF {rr : Nat} (hrr : 0 < rr) (w : Word) (L t₂ t₀ j A x : NumExpr k)
    (env : Env k) :
    (g2BotFailF rr L t₂ t₀ j A x).eval w env ↔
      G2BotFail rr (WR w (L.eval env) 5) (WR w (L.eval env) 6) (WR w (L.eval env) 7)
        (L.eval env) (t₂.eval env) (t₀.eval env) (j.eval env) (A.eval env) (x.eval env) := by
  simp only [g2BotFailF, G2BotFail, eval_lenNeF, eval_ndvdF hrr, Fm.eval_or, Fm.eval_and,
    Fm.eval_le, Fm.eval_ex, eval_rdF, NumExpr.eval, NumExpr.eval_lift, extend_zero]

/-- The formula of `G2TopFail`. -/
def g2TopFailF (rr : Nat) (L t₂ t₀ j A x X : NumExpr k) : Fm k :=
  .or (.and (.le j (.const 1)) (.and (.or (lenNeF 5 L t₂ (.const 0)) (ndvdF rr x X))
      (.or (lenNeF 5 L t₂ (.const 1))
        (.ex (.add L (.const 1)) (.and (rdF 6 L.lift (.const 4) t₂.lift (.const 0) (.var 0))
          (.or (.le (.const rr) (.var 0)) (ndvdF rr x.lift (.add X.lift (.var 0)))))))))
    (.and (.le (.const 2) j) (.ex (.add L (.const 1))
      (.and (rdF 6 L.lift (.const 4) t₀.lift (.sub j.lift (.const 1)) (.var 0))
        (.or (rdF 7 L.lift (.const 0) t₂.lift t₀.lift (.sub j.lift (.const 2)))
          (.and (.or (lenNeF 5 L.lift t₂.lift (.sub j.lift (.const 1)))
              (ndvdF rr (.add x.lift (.var 0)) A.lift))
            (.or (lenNeF 5 L.lift t₂.lift j.lift)
              (.ex (.add L.lift (.const 1))
                (.and (rdF 6 L.lift.lift (.const 4) t₂.lift.lift (.sub j.lift.lift (.const 1))
                    (.var 0))
                  (.or (.le (.const rr) (.var 0))
                    (ndvdF rr (.add x.lift.lift (.var 1)) (.add A.lift.lift (.var 0))))))))))))

theorem eval_g2TopFailF {rr : Nat} (hrr : 0 < rr) (w : Word) (L t₂ t₀ j A x X : NumExpr k)
    (env : Env k) :
    (g2TopFailF rr L t₂ t₀ j A x X).eval w env ↔
      G2TopFail rr (WR w (L.eval env) 5) (WR w (L.eval env) 6) (WR w (L.eval env) 7)
        (L.eval env) (t₂.eval env) (t₀.eval env) (j.eval env) (A.eval env) (x.eval env)
        (X.eval env) := by
  simp only [g2TopFailF, G2TopFail, eval_lenNeF, eval_ndvdF hrr, Fm.eval_or, Fm.eval_and,
    Fm.eval_le, Fm.eval_ex, eval_rdF, NumExpr.eval, NumExpr.eval_lift, extend_zero,
    extend_at_one]

/-- The formula of `BadCore`. -/
def badCoreF (mm rr kG : Nat) (L t₀ j A yB yT xt X e : NumExpr k) : Fm k :=
  .or (ndvdF mm (.add A e) xt)
    (.or (Fm.lt L (.add A (.const (mm * rr))))
      (.ex (.add L (.const 1))
        (.and (.le A.lift (.var 0)) (.and (Fm.lt (.var 0) (.add A.lift (.const (mm * rr))))
          (.or (.ex (.add L.lift (.const 1))
              (.and (.le yB.lift.lift (.var 0)) (.and (Fm.lt (.var 0) yT.lift.lift)
                (nrdF 6 L.lift.lift (.const 0) (.var 1) (.var 0) (.const 0)))))
            (.or (.and (.le (.const 1) yB.lift)
                (.and (nrdF 6 L.lift (.const 0) (.var 0) (.sub yB.lift (.const 1)) (.const 0))
                  (.or (rdF kG L.lift (.const 0) (.var 0) yB.lift (.const 0))
                    (.ex (.add L.lift (.const 1))
                      (.and (rdF 6 L.lift.lift (.const 2) (.var 0) (.var 1) yB.lift.lift)
                        (g2BotFailF rr L.lift.lift (.var 0) t₀.lift.lift j.lift.lift
                          A.lift.lift (.var 1)))))))
              (.and (nrdF 6 L.lift (.const 0) (.var 0) yT.lift (.const 0))
                (.or (rdF kG L.lift (.const 0) (.var 0) yT.lift (.const 0))
                  (.ex (.add L.lift (.const 1))
                    (.and (rdF 6 L.lift.lift (.const 2) (.var 0) (.var 1) yT.lift.lift)
                      (g2TopFailF rr L.lift.lift (.var 0) t₀.lift.lift j.lift.lift A.lift.lift
                        (.var 1) X.lift.lift)))))))))))

theorem eval_badCoreF {mm rr : Nat} (hmm : 0 < mm) (hrr : 0 < rr) (kG : Nat) (w : Word)
    (L t₀ j A yB yT xt X e : NumExpr k) (env : Env k) :
    (badCoreF mm rr kG L t₀ j A yB yT xt X e).eval w env ↔
      BadCore mm rr (WR w (L.eval env) 5) (WR w (L.eval env) 6) (WR w (L.eval env) 7)
        (WR w (L.eval env) kG) (L.eval env) (t₀.eval env) (j.eval env) (A.eval env)
        (yB.eval env) (yT.eval env) (xt.eval env) (X.eval env) (e.eval env) := by
  simp only [badCoreF, BadCore, eval_g2BotFailF hrr, eval_g2TopFailF hrr, eval_ndvdF hmm,
    Fm.eval_or, Fm.eval_and, Fm.eval_le, Fm.eval_lt, Fm.eval_ex, eval_rdF, eval_nrdF,
    NumExpr.eval, NumExpr.eval_lift, extend_zero, extend_at_one]

end formulas

/-- **The rule of the window of the bad left ends**, reading the windows of the runs `kRu`, of
the low element `kLo` and of the failed first tests `kG`. -/
def badBody (mm rr kRu kLo kG : Nat) : Fm 5 :=
  .and (Fm.eq (.var 3) (.const 0))
    (.ex (.add (.var 4) (.const 1))
      (.and (rdF kRu (.var 5) (.const 0) (.var 3) (.var 2) (.var 0))
        (.ex (.add (.var 5) (.const 1))
          (.and (topOfF kRu (.var 6) (.var 4) (.var 3) (.var 0))
            (.ex (.add (.var 6) (.const 1)) (.ex (.add (.var 7) (.const 1))
              (.and (rdF 9 (.var 8) (.const 1) (.var 1) (.var 0) (.const 0))
                (.ex (.add (.var 8) (.const 1))
                  (.and (rdF 9 (.var 9) (.const 2) (.var 0) (.const 0) (.const 0))
                    (.ex (.add (.var 9) (.const 1)) (.ex (.add (.var 10) (.const 1))
                      (.and (rdF kLo (.var 11) (.const 0) (.var 1) (.var 0) (.const 0))
                        (badCoreF mm rr kG (.var 11) (.var 9) (.var 8) (.var 7) (.var 6)
                          (.var 5) (.var 4) (.var 2) (.var 1))))))))))))))

theorem eval_badBody {mm rr : Nat} (hmm : 0 < mm) (hrr : 0 < rr) (kRu kLo kG : Nat) (w : Word)
    (L a b c d : Nat) :
    (badBody mm rr kRu kLo kG).eval w (env4 a b c d L) ↔
      BadR mm rr (WR w L 5) (WR w L 6) (WR w L 7) (WR w L 9) (WR w L kRu) (WR w L kLo)
        (WR w L kG) L a b c d := by
  simp only [badBody, BadR, eval_topOfF, eval_badCoreF hmm hrr, Fm.eval_ex, Fm.eval_and,
    Fm.eval_eq, eval_rdF, NumExpr.eval, extend_zero, extend_at_one, extend_at_two,
    extend_at_three, extend_at_four, extend_at_five, extend_at_six, extend_at_seven,
    extend_at_eight, extend_at_nine, extend_at_ten, extend_at_eleven]

/-- **The window of the bad left ends after its fixed point.** -/
theorem wBad_exact {K kRu kLo kG kB : Nat} (hK : kB < K) (hk : 10 ≤ kB) (hRu : kRu ≠ kB)
    (hLo : kLo ≠ kB) (hG : kG ≠ kB) {mm rr : Nat} (hmm : 0 < mm) (hrr : 0 < rr) {v : Word}
    {L : Nat} (hlen : v.length = L + K * quads L)
    (hz : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit v L kB a b c d)
    {r5 r6 r7 r9 rRu rLo rG1 : Rel4} (e5 : WR v L 5 = r5) (e6 : WR v L 6 = r6)
    (e7 : WR v L 7 = r7) (e9 : WR v L 9 = r9) (eRu : WR v L kRu = rRu) (eLo : WR v L kLo = rLo)
    (eG : WR v L kG = rG1) :
    Agree (InWin L kB) v (winFix K kB (badBody mm rr kRu kLo kG) v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (winFix K kB (badBody mm rr kRu kLo kG) v) L kB a b c d ↔
          BadR mm rr r5 r6 r7 r9 rRu rLo rG1 L a b c d) := by
  refine winFix_exact_nr hK _ hlen hz _ ?_
  intro w hag a b c d _ _ _ _
  rw [eval_badBody hmm hrr, wr_keep (by omega) hag, wr_keep (by omega) hag,
    wr_keep (by omega) hag, wr_keep (by omega) hag, wr_keep hRu hag, wr_keep hLo hag,
    wr_keep hG hag, e5, e6, e7, e9, eRu, eLo, eG]

end Tiling.Rect2
