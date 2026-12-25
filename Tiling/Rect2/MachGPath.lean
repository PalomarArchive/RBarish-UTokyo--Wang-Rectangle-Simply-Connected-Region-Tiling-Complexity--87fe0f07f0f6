module

public import Tiling.Rect2.MachGReach
import Lean.Elab.Tactic.Omega

/-!
# The chosen stair and the removed virtual cells

The *chosen* lower edge is the least found time `t₀` (`Chosen`). The window of the chosen path
(`pathBody`) holds `(0, j, A, 0)` for one left end `A` of every run of the stair from the chosen
lower edge, from the bottom up:

* the run at the position `j` whose bottom is the ordinate of the lower edge: the reachable
  left end `A` with `A ≤ xl < A + W`;
* the run at the position `j` above a run at `j + 2` with the chosen left end `Ab`: of the
  reachable left ends `A` compatible with `Ab` (different, closer than `W`, colors fitting with
  the code at `j + 1`) the smaller one, that is `A < Ab` or `A - W` is not reachable.

The window of the removed virtual cells (`remBody`) holds `(0, x, y, 0)` for the cells of the
runs of the chosen path, or, if no lower edge is found, for the cells of the virtual `R` at the
chosen edge if it lies inside the virtual cells; and `(1, 0, 0, 0)` if no lower edge is found
and this `R` does not lie inside the virtual cells (the round rejects). `wPa_exact` and
`wRem_exact` describe the windows.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Rules -/

/-- The time `t₀` is the least found lower edge. -/
def Chosen (rDo : Rel4) (t₀ : Nat) : Prop := rDo 0 t₀ 0 0 ∧ (t₀ = 0 ∨ ¬ rDo 1 (t₀ - 1) 0 0)

/-- The left end of the lowest run of the chosen path. -/
def PathBase (mm rr : Nat) (r6 rRu rRe : Rel4) (L t₀ j A : Nat) : Prop :=
  ∃ xl, xl < L + 1 ∧ ∃ yl, yl < L + 1 ∧ r6 2 t₀ xl yl ∧ rRu 0 t₀ j yl ∧ rRe 0 t₀ j A ∧
    A ≤ xl ∧ xl < A + mm * rr

/-- The left end of a run of the chosen path above the run at `j + 2` (relation `S`). -/
def PathStep (mm rr : Nat) (r6 rRe : Rel4) (L : Nat) (S : Rel4) (t₀ j A : Nat) : Prop :=
  ∃ Ab, Ab < L + 1 ∧ S 0 (j + 2) Ab 0 ∧ rRe 0 t₀ j A ∧
    ∃ c1, c1 < L + 1 ∧ r6 4 t₀ (j + 1) c1 ∧ c1 < rr ∧ DvdN rr Ab (A + c1) ∧ A ≠ Ab ∧
      A < Ab + mm * rr ∧ Ab < A + mm * rr ∧ (A < Ab ∨ ¬ rRe 0 t₀ j (A - mm * rr))

/-- **The rule of the window of the chosen path.** -/
def PathR (mm rr : Nat) (r6 rRu rRe rDo : Rel4) (L : Nat) (S : Rel4) : Rel4 :=
  fun a b c d => a = 0 ∧ d = 0 ∧ ∃ t₀, t₀ < L + 1 ∧ Chosen rDo t₀ ∧
    (PathBase mm rr r6 rRu rRe L t₀ b c ∨ PathStep mm rr r6 rRe L S t₀ b c)

theorem monoR_path (mm rr : Nat) (r6 rRu rRe rDo : Rel4) (L : Nat) :
    MonoR (PathR mm rr r6 rRu rRe rDo L) := by
  intro S S' h a b c d ⟨ha, hd, t₀, ht, hch, hc⟩
  refine ⟨ha, hd, t₀, ht, hch, ?_⟩
  rcases hc with hb | ⟨Ab, hAb, hS, rest⟩
  · exact Or.inl hb
  · exact Or.inr ⟨Ab, hAb, h _ _ _ _ hS, rest⟩

/-- The cell `(x, y)` lies in a run of the chosen path. -/
def RemStair (mm rr : Nat) (r9 rRu rDo rPa : Rel4) (L x y : Nat) : Prop :=
  ∃ t₀, t₀ < L + 1 ∧ Chosen rDo t₀ ∧ ∃ j, j < L + 1 ∧ ∃ A, A < L + 1 ∧ rPa 0 j A 0 ∧
    ∃ yB, yB < L + 1 ∧ rRu 0 t₀ j yB ∧ ∃ yT, yT < L + 1 ∧ TopOfR r9 rRu L t₀ j yT ∧
      A ≤ x ∧ x < A + mm * rr ∧ yB ≤ y ∧ y < yT

/-- No lower edge is found, the virtual `R` at the chosen edge lies inside the virtual cells,
and the cell `(x, y)` lies in it. -/
def RemRect (mm nn : Nat) (r9 rLo rDo : Rel4) (L x y : Nat) : Prop :=
  ¬ rDo 1 L 0 0 ∧ ¬ rLo 1 0 0 0 ∧ ∃ xt, xt < L + 1 ∧ ∃ yt, yt < L + 1 ∧ r9 1 xt yt 0 ∧
    ∃ e, e < L + 1 ∧ ∃ ℓ, ℓ < L + 1 ∧ rLo 0 e ℓ 0 ∧
      xt ≤ x + e ∧ x + e < xt + mm ∧ yt ≤ y + nn ∧ y < yt

/-- **The rule of the window of the removed virtual cells.** -/
def RemR (mm nn rr : Nat) (r9 rRu rLo rDo rPa : Rel4) (L a b c d : Nat) : Prop :=
  (a = 0 ∧ d = 0 ∧ (RemStair mm rr r9 rRu rDo rPa L b c ∨ RemRect mm nn r9 rLo rDo L b c)) ∨
  (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ ¬ rDo 1 L 0 0 ∧ rLo 1 0 0 0)

/-! ## Formulas -/

section formulas

variable {k : Nat}

/-- The formula of `Chosen`. -/
def chosenF (kDo : Nat) (L t₀ : NumExpr k) : Fm k :=
  .and (rdF kDo L (.const 0) t₀ (.const 0) (.const 0))
    (.or (Fm.eq t₀ (.const 0)) (nrdF kDo L (.const 1) (.sub t₀ (.const 1)) (.const 0) (.const 0)))

theorem eval_chosenF (kDo : Nat) (w : Word) (L t₀ : NumExpr k) (env : Env k) :
    (chosenF kDo L t₀).eval w env ↔ Chosen (WR w (L.eval env) kDo) (t₀.eval env) := by
  simp only [chosenF, Chosen, Fm.eval_and, Fm.eval_or, Fm.eval_eq, eval_rdF, eval_nrdF,
    NumExpr.eval]

/-- The formula of `PathBase`. -/
def pathBaseF (mm rr kRu kRe : Nat) (L t₀ j A : NumExpr k) : Fm k :=
  .ex (.add L (.const 1)) (.ex (.add L.lift (.const 1))
    (.and (rdF 6 L.lift.lift (.const 2) t₀.lift.lift (.var 1) (.var 0))
      (.and (rdF kRu L.lift.lift (.const 0) t₀.lift.lift j.lift.lift (.var 0))
        (.and (rdF kRe L.lift.lift (.const 0) t₀.lift.lift j.lift.lift A.lift.lift)
          (.and (.le A.lift.lift (.var 1))
            (Fm.lt (.var 1) (.add A.lift.lift (.const (mm * rr)))))))))

theorem eval_pathBaseF (mm rr kRu kRe : Nat) (w : Word) (L t₀ j A : NumExpr k) (env : Env k) :
    (pathBaseF mm rr kRu kRe L t₀ j A).eval w env ↔
      PathBase mm rr (WR w (L.eval env) 6) (WR w (L.eval env) kRu) (WR w (L.eval env) kRe)
        (L.eval env) (t₀.eval env) (j.eval env) (A.eval env) := by
  simp only [pathBaseF, PathBase, Fm.eval_ex, Fm.eval_and, Fm.eval_le, Fm.eval_lt, eval_rdF,
    NumExpr.eval, NumExpr.eval_lift, extend_zero, extend_at_one]

/-- The formula of `PathStep`, reading the window itself (`kPa`). -/
def pathStepF (mm rr kRe kPa : Nat) (L t₀ j A : NumExpr k) : Fm k :=
  .ex (.add L (.const 1))
    (.and (rdF kPa L.lift (.const 0) (.add j.lift (.const 2)) (.var 0) (.const 0))
      (.and (rdF kRe L.lift (.const 0) t₀.lift j.lift A.lift)
        (.ex (.add L.lift (.const 1))
          (.and (rdF 6 L.lift.lift (.const 4) t₀.lift.lift (.add j.lift.lift (.const 1)) (.var 0))
            (.and (Fm.lt (.var 0) (.const rr))
              (.and (dvdF rr (.var 1) (.add A.lift.lift (.var 0)))
                (.and (Fm.ne A.lift.lift (.var 1))
                  (.and (Fm.lt A.lift.lift (.add (.var 1) (.const (mm * rr))))
                    (.and (Fm.lt (.var 1) (.add A.lift.lift (.const (mm * rr))))
                      (.or (Fm.lt A.lift.lift (.var 1))
                        (nrdF kRe L.lift.lift (.const 0) t₀.lift.lift j.lift.lift
                          (.sub A.lift.lift (.const (mm * rr))))))))))))))

theorem eval_pathStepF {mm rr : Nat} (hrr : 0 < rr) (kRe kPa : Nat) (w : Word)
    (L t₀ j A : NumExpr k) (env : Env k) :
    (pathStepF mm rr kRe kPa L t₀ j A).eval w env ↔
      PathStep mm rr (WR w (L.eval env) 6) (WR w (L.eval env) kRe) (L.eval env)
        (WR w (L.eval env) kPa) (t₀.eval env) (j.eval env) (A.eval env) := by
  simp only [pathStepF, PathStep, eval_dvdF hrr, Fm.eval_ex, Fm.eval_and, Fm.eval_or,
    Fm.eval_ne, Fm.eval_lt, eval_rdF, eval_nrdF, NumExpr.eval, NumExpr.eval_lift, extend_zero,
    extend_at_one]

/-- The formula of `RemStair`. -/
def remStairF (mm rr kRu kDo kPa : Nat) (L x y : NumExpr k) : Fm k :=
  .ex (.add L (.const 1))
    (.and (chosenF kDo L.lift (.var 0))
      (.ex (.add L.lift (.const 1)) (.ex (.add L.lift.lift (.const 1))
        (.and (rdF kPa L.lift.lift.lift (.const 0) (.var 1) (.var 0) (.const 0))
          (.ex (.add L.lift.lift.lift (.const 1))
            (.and (rdF kRu L.lift.lift.lift.lift (.const 0) (.var 3) (.var 2) (.var 0))
              (.ex (.add L.lift.lift.lift.lift (.const 1))
                (.and (topOfF kRu L.lift.lift.lift.lift.lift (.var 4) (.var 3) (.var 0))
                  (.and (.le (.var 2) x.lift.lift.lift.lift.lift)
                    (.and (Fm.lt x.lift.lift.lift.lift.lift (.add (.var 2) (.const (mm * rr))))
                      (.and (.le (.var 1) y.lift.lift.lift.lift.lift)
                        (Fm.lt y.lift.lift.lift.lift.lift (.var 0)))))))))))))

theorem eval_remStairF (mm rr kRu kDo kPa : Nat) (w : Word) (L x y : NumExpr k) (env : Env k) :
    (remStairF mm rr kRu kDo kPa L x y).eval w env ↔
      RemStair mm rr (WR w (L.eval env) 9) (WR w (L.eval env) kRu) (WR w (L.eval env) kDo)
        (WR w (L.eval env) kPa) (L.eval env) (x.eval env) (y.eval env) := by
  simp only [remStairF, RemStair, eval_chosenF, eval_topOfF, Fm.eval_ex, Fm.eval_and,
    Fm.eval_le, Fm.eval_lt, eval_rdF, NumExpr.eval, NumExpr.eval_lift, extend_zero,
    extend_at_one, extend_at_two, extend_at_three, extend_at_four]

/-- The formula of `RemRect`. -/
def remRectF (mm nn kLo kDo : Nat) (L x y : NumExpr k) : Fm k :=
  .and (nrdF kDo L (.const 1) L (.const 0) (.const 0))
    (.and (nrdF kLo L (.const 1) (.const 0) (.const 0) (.const 0))
      (.ex (.add L (.const 1)) (.ex (.add L.lift (.const 1))
        (.and (rdF 9 L.lift.lift (.const 1) (.var 1) (.var 0) (.const 0))
          (.ex (.add L.lift.lift (.const 1)) (.ex (.add L.lift.lift.lift (.const 1))
            (.and (rdF kLo L.lift.lift.lift.lift (.const 0) (.var 1) (.var 0) (.const 0))
              (.and (.le (.var 3) (.add x.lift.lift.lift.lift (.var 1)))
                (.and (Fm.lt (.add x.lift.lift.lift.lift (.var 1)) (.add (.var 3) (.const mm)))
                  (.and (.le (.var 2) (.add y.lift.lift.lift.lift (.const nn)))
                    (Fm.lt y.lift.lift.lift.lift (.var 2))))))))))))

theorem eval_remRectF (mm nn kLo kDo : Nat) (w : Word) (L x y : NumExpr k) (env : Env k) :
    (remRectF mm nn kLo kDo L x y).eval w env ↔
      RemRect mm nn (WR w (L.eval env) 9) (WR w (L.eval env) kLo) (WR w (L.eval env) kDo)
        (L.eval env) (x.eval env) (y.eval env) := by
  simp only [remRectF, RemRect, Fm.eval_ex, Fm.eval_and, Fm.eval_le, Fm.eval_lt, eval_rdF,
    eval_nrdF, NumExpr.eval, NumExpr.eval_lift, extend_zero, extend_at_one, extend_at_two,
    extend_at_three]

end formulas

/-- **The rule of the window of the chosen path.** -/
def pathBody (mm rr kRu kRe kDo kPa : Nat) : Fm 5 :=
  .and (Fm.eq (.var 3) (.const 0)) (.and (Fm.eq (.var 0) (.const 0))
    (.ex (.add (.var 4) (.const 1))
      (.and (chosenF kDo (.var 5) (.var 0))
        (.or (pathBaseF mm rr kRu kRe (.var 5) (.var 0) (.var 3) (.var 2))
          (pathStepF mm rr kRe kPa (.var 5) (.var 0) (.var 3) (.var 2))))))

theorem eval_pathBody {mm rr : Nat} (hrr : 0 < rr) (kRu kRe kDo kPa : Nat) (w : Word)
    (L a b c d : Nat) :
    (pathBody mm rr kRu kRe kDo kPa).eval w (env4 a b c d L) ↔
      PathR mm rr (WR w L 6) (WR w L kRu) (WR w L kRe) (WR w L kDo) L (WR w L kPa) a b c d := by
  simp only [pathBody, PathR, eval_chosenF, eval_pathBaseF, eval_pathStepF hrr, Fm.eval_and,
    Fm.eval_or, Fm.eval_eq, Fm.eval_ex, NumExpr.eval, extend_zero, extend_at_one, extend_at_two,
    extend_at_three, extend_at_four, extend_at_five]

/-- **The rule of the window of the removed virtual cells.** -/
def remBody (mm nn rr kRu kLo kDo kPa : Nat) : Fm 5 :=
  .or (.and (Fm.eq (.var 3) (.const 0)) (.and (Fm.eq (.var 0) (.const 0))
      (.or (remStairF mm rr kRu kDo kPa (.var 4) (.var 2) (.var 1))
        (remRectF mm nn kLo kDo (.var 4) (.var 2) (.var 1)))))
    (.and (Fm.eq (.var 3) (.const 1)) (.and (Fm.eq (.var 2) (.const 0))
      (.and (Fm.eq (.var 1) (.const 0)) (.and (Fm.eq (.var 0) (.const 0))
        (.and (nrdF kDo (.var 4) (.const 1) (.var 4) (.const 0) (.const 0))
          (rdF kLo (.var 4) (.const 1) (.const 0) (.const 0) (.const 0)))))))

theorem eval_remBody (mm nn rr kRu kLo kDo kPa : Nat) (w : Word) (L a b c d : Nat) :
    (remBody mm nn rr kRu kLo kDo kPa).eval w (env4 a b c d L) ↔
      RemR mm nn rr (WR w L 9) (WR w L kRu) (WR w L kLo) (WR w L kDo) (WR w L kPa) L
        a b c d := by
  simp only [remBody, RemR, eval_remStairF, eval_remRectF, Fm.eval_or, Fm.eval_and, Fm.eval_eq,
    eval_rdF, eval_nrdF, NumExpr.eval, extend_zero, extend_at_one, extend_at_two,
    extend_at_three, extend_at_four]

/-! ## Exactness -/

/-- **The window of the chosen path after its fixed point.** -/
theorem wPa_exact {K kRu kRe kDo kPa : Nat} (hK : kPa < K) (hk : 10 ≤ kPa) (hRu : kRu ≠ kPa)
    (hRe : kRe ≠ kPa) (hDo : kDo ≠ kPa) {mm rr : Nat} (hrr : 0 < rr) {v : Word} {L : Nat}
    (hlen : v.length = L + K * quads L)
    (hz : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit v L kPa a b c d)
    {r6 rRu rRe rDo : Rel4} (e6 : WR v L 6 = r6) (eRu : WR v L kRu = rRu)
    (eRe : WR v L kRe = rRe) (eDo : WR v L kDo = rDo) :
    Agree (InWin L kPa) v (winFix K kPa (pathBody mm rr kRu kRe kDo kPa) v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (winFix K kPa (pathBody mm rr kRu kRe kDo kPa) v) L kPa a b c d ↔
          LFP L (PathR mm rr r6 rRu rRe rDo L) a b c d) := by
  refine winFix_exact_lfp hK _ hlen hz _ (monoR_path mm rr r6 rRu rRe rDo L) ?_
  intro w hag a b c d _ _ _ _
  rw [eval_pathBody hrr, wr_keep (by omega) hag, wr_keep hRu hag, wr_keep hRe hag,
    wr_keep hDo hag, e6, eRu, eRe, eDo]

/-- **The window of the removed virtual cells after its fixed point.** -/
theorem wRem_exact {K kRu kLo kDo kPa kX : Nat} (hK : kX < K) (hk : 10 ≤ kX) (hRu : kRu ≠ kX)
    (hLo : kLo ≠ kX) (hDo : kDo ≠ kX) (hPa : kPa ≠ kX) (mm nn rr : Nat) {v : Word} {L : Nat}
    (hlen : v.length = L + K * quads L)
    (hz : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit v L kX a b c d)
    {r9 rRu rLo rDo rPa : Rel4} (e9 : WR v L 9 = r9) (eRu : WR v L kRu = rRu)
    (eLo : WR v L kLo = rLo) (eDo : WR v L kDo = rDo) (ePa : WR v L kPa = rPa) :
    Agree (InWin L kX) v (winFix K kX (remBody mm nn rr kRu kLo kDo kPa) v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (winFix K kX (remBody mm nn rr kRu kLo kDo kPa) v) L kX a b c d ↔
          RemR mm nn rr r9 rRu rLo rDo rPa L a b c d) := by
  refine winFix_exact_nr hK _ hlen hz _ ?_
  intro w hag a b c d _ _ _ _
  rw [eval_remBody, wr_keep (by omega) hag, wr_keep hRu hag, wr_keep hLo hag, wr_keep hDo hag,
    wr_keep hPa hag, e9, eRu, eLo, eDo, ePa]

end Tiling.Rect2
