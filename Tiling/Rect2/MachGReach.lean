module

public import Tiling.Rect2.MachGBad
import Lean.Elab.Tactic.Omega

/-!
# The reachable left ends and the found lower edges

For a lower edge given by the visit `t₀` of the second walk, the left ends of the runs are
searched from the top down. The window of the *reachable* left ends (`reachBody`) holds
`(0, t₀, j, A)`:

* for the first run (`j ≤ 1`) if the chosen edge lies on the top of the run with the left end
  `A`, the color of `A` fits (`rr ∣ A - X`, or `rr ∣ A - X - c₀` with the first code `c₀` a power
  of `h`), and `A` is not bad;
* for a later run at `j ≥ 2` if some reachable left end `A₀` of the run at `j - 2` differs from
  `A`, by less than `W = mm rr`, the colors fit (`rr ∣ A - A₀ - c₁` with the code `c₁` at
  `j - 1`), and `A` is not bad.

The rule reads the window itself positively; the window is the least closed relation
(`wRe_exact`). The window of the *found* lower edges (`doneBody`) holds `(0, t₀, 0, 0)` if the
second walk at the time `t₀` is at a virtual point `(xl, yl)` with a virtual cell above it and
none below it, and some reachable left end `A` of the run whose bottom is `yl` satisfies
`A ≤ xl < A + W`; and `(1, t, 0, 0)` if some time `t₀ ≤ t` is found (`wDo_exact`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Rules -/

/-- A reachable left end of the first run. -/
def ReachStart (mm rr : Nat) (r6 r9 rRu rBad : Rel4) (L t₀ j A : Nat) : Prop :=
  j ≤ 1 ∧ (∃ yB, yB < L + 1 ∧ rRu 0 t₀ j yB) ∧
    ∃ xt, xt < L + 1 ∧ ∃ yt, yt < L + 1 ∧ r9 1 xt yt 0 ∧ A ≤ xt ∧ xt < A + mm * rr ∧
      ∃ X, X < L + 1 ∧ r9 2 X 0 0 ∧
        ((j = 0 ∧ DvdN rr A X) ∨
          (j = 1 ∧ ∃ c0, c0 < L + 1 ∧ r6 4 t₀ 0 c0 ∧ c0 < rr ∧ DvdN rr A (X + c0))) ∧
        ¬ rBad 0 t₀ j A

/-- A reachable left end of a later run, from a reachable left end (relation `S`) of the run
above. -/
def ReachStep (mm rr : Nat) (r6 rRu rBad : Rel4) (L : Nat) (S : Rel4) (t₀ j A : Nat) : Prop :=
  2 ≤ j ∧ ∃ A₀, A₀ < L + 1 ∧ S 0 t₀ (j - 2) A₀ ∧
    ∃ c1, c1 < L + 1 ∧ r6 4 t₀ (j - 1) c1 ∧ c1 < rr ∧ (∃ yB, yB < L + 1 ∧ rRu 0 t₀ j yB) ∧
      DvdN rr A (A₀ + c1) ∧ A ≠ A₀ ∧ A < A₀ + mm * rr ∧ A₀ < A + mm * rr ∧ ¬ rBad 0 t₀ j A

/-- **The rule of the window of the reachable left ends.** -/
def ReachR (mm rr : Nat) (r6 r9 rRu rBad : Rel4) (L : Nat) (S : Rel4) : Rel4 :=
  fun a b c d => a = 0 ∧
    (ReachStart mm rr r6 r9 rRu rBad L b c d ∨ ReachStep mm rr r6 rRu rBad L S b c d)

theorem monoR_reach (mm rr : Nat) (r6 r9 rRu rBad : Rel4) (L : Nat) :
    MonoR (ReachR mm rr r6 r9 rRu rBad L) := by
  intro S S' h a b c d ⟨ha, hc⟩
  refine ⟨ha, ?_⟩
  rcases hc with hs | ⟨h2, A₀, hA, hS, rest⟩
  · exact Or.inl hs
  · exact Or.inr ⟨h2, A₀, hA, h _ _ _ _ hS, rest⟩

/-- The time `t₀` of the second walk is a found lower edge. -/
def DoneAt (mm rr : Nat) (r6 rRu rRe : Rel4) (L t₀ : Nat) : Prop :=
  ∃ xl, xl < L + 1 ∧ ∃ yl, yl < L + 1 ∧ r6 2 t₀ xl yl ∧ r6 0 xl yl 0 ∧ 1 ≤ yl ∧
    ¬ r6 0 xl (yl - 1) 0 ∧ ∃ j, j < L + 1 ∧ rRu 0 t₀ j yl ∧
      ∃ A, A < L + 1 ∧ rRe 0 t₀ j A ∧ A ≤ xl ∧ xl < A + mm * rr

/-- **The rule of the window of the found lower edges.** -/
def DoneR (mm rr : Nat) (r6 rRu rRe : Rel4) (L a b c d : Nat) : Prop :=
  (a = 0 ∧ c = 0 ∧ d = 0 ∧ DoneAt mm rr r6 rRu rRe L b) ∨
  (a = 1 ∧ c = 0 ∧ d = 0 ∧ ∃ t, t < b + 1 ∧ DoneAt mm rr r6 rRu rRe L t)

/-! ## Formulas -/

section formulas

variable {k : Nat}

/-- The formula of `ReachStart`. -/
def reachStartF (mm rr kRu kB : Nat) (L t₀ j A : NumExpr k) : Fm k :=
  .and (.le j (.const 1))
    (.and (.ex (.add L (.const 1)) (rdF kRu L.lift (.const 0) t₀.lift j.lift (.var 0)))
      (.ex (.add L (.const 1)) (.ex (.add L.lift (.const 1))
        (.and (rdF 9 L.lift.lift (.const 1) (.var 1) (.var 0) (.const 0))
          (.and (.le A.lift.lift (.var 1))
            (.and (Fm.lt (.var 1) (.add A.lift.lift (.const (mm * rr))))
              (.ex (.add L.lift.lift (.const 1))
                (.and (rdF 9 L.lift.lift.lift (.const 2) (.var 0) (.const 0) (.const 0))
                  (.and (.or (.and (Fm.eq j.lift.lift.lift (.const 0))
                        (dvdF rr A.lift.lift.lift (.var 0)))
                      (.and (Fm.eq j.lift.lift.lift (.const 1))
                        (.ex (.add L.lift.lift.lift (.const 1))
                          (.and (rdF 6 L.lift.lift.lift.lift (.const 4) t₀.lift.lift.lift.lift
                              (.const 0) (.var 0))
                            (.and (Fm.lt (.var 0) (.const rr))
                              (dvdF rr A.lift.lift.lift.lift (.add (.var 1) (.var 0))))))))
                    (nrdF kB L.lift.lift.lift (.const 0) t₀.lift.lift.lift j.lift.lift.lift
                      A.lift.lift.lift))))))))))

theorem eval_reachStartF {mm rr : Nat} (hrr : 0 < rr) (kRu kB : Nat) (w : Word)
    (L t₀ j A : NumExpr k) (env : Env k) :
    (reachStartF mm rr kRu kB L t₀ j A).eval w env ↔
      ReachStart mm rr (WR w (L.eval env) 6) (WR w (L.eval env) 9) (WR w (L.eval env) kRu)
        (WR w (L.eval env) kB) (L.eval env) (t₀.eval env) (j.eval env) (A.eval env) := by
  simp only [reachStartF, ReachStart, eval_dvdF hrr, Fm.eval_ex, Fm.eval_and, Fm.eval_or,
    Fm.eval_eq, Fm.eval_le, Fm.eval_lt, eval_rdF, eval_nrdF, NumExpr.eval, NumExpr.eval_lift,
    extend_zero, extend_at_one]

/-- The formula of `ReachStep`, reading the window itself (`kRe`). -/
def reachStepF (mm rr kRu kB kRe : Nat) (L t₀ j A : NumExpr k) : Fm k :=
  .and (.le (.const 2) j)
    (.ex (.add L (.const 1))
      (.and (rdF kRe L.lift (.const 0) t₀.lift (.sub j.lift (.const 2)) (.var 0))
        (.ex (.add L.lift (.const 1))
          (.and (rdF 6 L.lift.lift (.const 4) t₀.lift.lift (.sub j.lift.lift (.const 1)) (.var 0))
            (.and (Fm.lt (.var 0) (.const rr))
              (.and (.ex (.add L.lift.lift (.const 1))
                  (rdF kRu L.lift.lift.lift (.const 0) t₀.lift.lift.lift j.lift.lift.lift
                    (.var 0)))
                (.and (dvdF rr A.lift.lift (.add (.var 1) (.var 0)))
                  (.and (Fm.ne A.lift.lift (.var 1))
                    (.and (Fm.lt A.lift.lift (.add (.var 1) (.const (mm * rr))))
                      (.and (Fm.lt (.var 1) (.add A.lift.lift (.const (mm * rr))))
                        (nrdF kB L.lift.lift (.const 0) t₀.lift.lift j.lift.lift
                          A.lift.lift)))))))))))

theorem eval_reachStepF {mm rr : Nat} (hrr : 0 < rr) (kRu kB kRe : Nat) (w : Word)
    (L t₀ j A : NumExpr k) (env : Env k) :
    (reachStepF mm rr kRu kB kRe L t₀ j A).eval w env ↔
      ReachStep mm rr (WR w (L.eval env) 6) (WR w (L.eval env) kRu) (WR w (L.eval env) kB)
        (L.eval env) (WR w (L.eval env) kRe) (t₀.eval env) (j.eval env) (A.eval env) := by
  simp only [reachStepF, ReachStep, eval_dvdF hrr, Fm.eval_ex, Fm.eval_and, Fm.eval_ne,
    Fm.eval_le, Fm.eval_lt, eval_rdF, eval_nrdF, NumExpr.eval, NumExpr.eval_lift,
    extend_zero, extend_at_one]

/-- The formula of `DoneAt`. -/
def doneAtF (mm rr kRu kRe : Nat) (L t₀ : NumExpr k) : Fm k :=
  .ex (.add L (.const 1)) (.ex (.add L.lift (.const 1))
    (.and (rdF 6 L.lift.lift (.const 2) t₀.lift.lift (.var 1) (.var 0))
      (.and (rdF 6 L.lift.lift (.const 0) (.var 1) (.var 0) (.const 0))
        (.and (.le (.const 1) (.var 0))
          (.and (nrdF 6 L.lift.lift (.const 0) (.var 1) (.sub (.var 0) (.const 1)) (.const 0))
            (.ex (.add L.lift.lift (.const 1))
              (.and (rdF kRu L.lift.lift.lift (.const 0) t₀.lift.lift.lift (.var 0) (.var 1))
                (.ex (.add L.lift.lift.lift (.const 1))
                  (.and (rdF kRe L.lift.lift.lift.lift (.const 0) t₀.lift.lift.lift.lift (.var 1)
                      (.var 0))
                    (.and (.le (.var 0) (.var 3))
                      (Fm.lt (.var 3) (.add (.var 0) (.const (mm * rr))))))))))))))

theorem eval_doneAtF (mm rr kRu kRe : Nat) (w : Word) (L t₀ : NumExpr k) (env : Env k) :
    (doneAtF mm rr kRu kRe L t₀).eval w env ↔
      DoneAt mm rr (WR w (L.eval env) 6) (WR w (L.eval env) kRu) (WR w (L.eval env) kRe)
        (L.eval env) (t₀.eval env) := by
  simp only [doneAtF, DoneAt, Fm.eval_ex, Fm.eval_and, Fm.eval_le, Fm.eval_lt, eval_rdF,
    eval_nrdF, NumExpr.eval, NumExpr.eval_lift, extend_zero, extend_at_one, extend_at_two,
    extend_at_three]

end formulas

/-- **The rule of the window of the reachable left ends**, reading the windows of the runs
`kRu`, of the bad left ends `kB` and the window itself `kRe`. -/
def reachBody (mm rr kRu kB kRe : Nat) : Fm 5 :=
  .and (Fm.eq (.var 3) (.const 0))
    (.or (reachStartF mm rr kRu kB (.var 4) (.var 2) (.var 1) (.var 0))
      (reachStepF mm rr kRu kB kRe (.var 4) (.var 2) (.var 1) (.var 0)))

theorem eval_reachBody {mm rr : Nat} (hrr : 0 < rr) (kRu kB kRe : Nat) (w : Word)
    (L a b c d : Nat) :
    (reachBody mm rr kRu kB kRe).eval w (env4 a b c d L) ↔
      ReachR mm rr (WR w L 6) (WR w L 9) (WR w L kRu) (WR w L kB) L (WR w L kRe) a b c d := by
  simp only [reachBody, ReachR, eval_reachStartF hrr, eval_reachStepF hrr, Fm.eval_and,
    Fm.eval_or, Fm.eval_eq, NumExpr.eval, extend_zero, extend_at_one, extend_at_two,
    extend_at_three, extend_at_four]

/-- **The rule of the window of the found lower edges.** -/
def doneBody (mm rr kRu kRe : Nat) : Fm 5 :=
  .or (.and (Fm.eq (.var 3) (.const 0)) (.and (Fm.eq (.var 1) (.const 0))
      (.and (Fm.eq (.var 0) (.const 0)) (doneAtF mm rr kRu kRe (.var 4) (.var 2)))))
    (.and (Fm.eq (.var 3) (.const 1)) (.and (Fm.eq (.var 1) (.const 0))
      (.and (Fm.eq (.var 0) (.const 0)) (.ex (.add (.var 2) (.const 1))
        (doneAtF mm rr kRu kRe (.var 5) (.var 0))))))

theorem eval_doneBody (mm rr kRu kRe : Nat) (w : Word) (L a b c d : Nat) :
    (doneBody mm rr kRu kRe).eval w (env4 a b c d L) ↔
      DoneR mm rr (WR w L 6) (WR w L kRu) (WR w L kRe) L a b c d := by
  simp only [doneBody, DoneR, eval_doneAtF, Fm.eval_or, Fm.eval_and, Fm.eval_eq, Fm.eval_ex,
    NumExpr.eval, extend_zero, extend_at_one, extend_at_two, extend_at_three, extend_at_four,
    extend_at_five]

/-! ## Exactness -/

/-- **The window of the reachable left ends after its fixed point.** -/
theorem wRe_exact {K kRu kB kRe : Nat} (hK : kRe < K) (hk : 10 ≤ kRe) (hRu : kRu ≠ kRe)
    (hB : kB ≠ kRe) {mm rr : Nat} (hrr : 0 < rr) {v : Word} {L : Nat}
    (hlen : v.length = L + K * quads L)
    (hz : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit v L kRe a b c d)
    {r6 r9 rRu rBad : Rel4} (e6 : WR v L 6 = r6) (e9 : WR v L 9 = r9) (eRu : WR v L kRu = rRu)
    (eB : WR v L kB = rBad) :
    Agree (InWin L kRe) v (winFix K kRe (reachBody mm rr kRu kB kRe) v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (winFix K kRe (reachBody mm rr kRu kB kRe) v) L kRe a b c d ↔
          LFP L (ReachR mm rr r6 r9 rRu rBad L) a b c d) := by
  refine winFix_exact_lfp hK _ hlen hz _ (monoR_reach mm rr r6 r9 rRu rBad L) ?_
  intro w hag a b c d _ _ _ _
  rw [eval_reachBody hrr, wr_keep (by omega) hag, wr_keep (by omega) hag, wr_keep hRu hag,
    wr_keep hB hag, e6, e9, eRu, eB]

/-- **The window of the found lower edges after its fixed point.** -/
theorem wDo_exact {K kRu kRe kDo : Nat} (hK : kDo < K) (hk : 10 ≤ kDo) (hRu : kRu ≠ kDo)
    (hRe : kRe ≠ kDo) (mm rr : Nat) {v : Word} {L : Nat} (hlen : v.length = L + K * quads L)
    (hz : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit v L kDo a b c d)
    {r6 rRu rRe : Rel4} (e6 : WR v L 6 = r6) (eRu : WR v L kRu = rRu) (eRe : WR v L kRe = rRe) :
    Agree (InWin L kDo) v (winFix K kDo (doneBody mm rr kRu kRe) v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (winFix K kDo (doneBody mm rr kRu kRe) v) L kDo a b c d ↔
          DoneR mm rr r6 rRu rRe L a b c d) := by
  refine winFix_exact_nr hK _ hlen hz _ ?_
  intro w hag a b c d _ _ _ _
  rw [eval_doneBody, wr_keep (by omega) hag, wr_keep hRu hag, wr_keep hRe hag, e6, eRu, eRe]

end Tiling.Rect2
