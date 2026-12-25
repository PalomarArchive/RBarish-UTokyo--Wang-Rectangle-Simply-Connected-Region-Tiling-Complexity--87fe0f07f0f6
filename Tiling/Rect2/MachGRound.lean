module

public import Tiling.Rect2.MachGCopy
import Lean.Elab.Tactic.Omega

/-!
# One round of the machine of the general case

A round (`genStepW m n r s`, `27` windows) computes the first ten windows (`frontCW`), the copy of
the search for the virtual tiles `m × n`, `r × s` (frames `0` and `2`, windows `10` to `17`), the
copy for `s × r`, `n × m` (frames `1` and `3`, windows `18` to `25`), and the window `26` of the
removed cells (`origBody`): `(0, x, y, 0)` if the virtual cell of the cell `(x, y)` in the frame
of the round is removed by the copy of the frame, `(1, 0, 0, 0)` if this copy rejects. The reset
(`resetGF`) writes the new data part: the cells that are not removed, and the flag at the
position `1`, set if it was set or the copy rejects while there is a cell.

Every window fixed point keeps the data part (`agreeD_winFix`), so the round reads the cells of
its input throughout.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## The data part is kept -/

/-- A window fixed point keeps the data part. -/
theorem agreeD_winFix {K k L : Nat} (body : Fm 5) {v w : Word} (h : Agree (fun j => L ≤ j) v w)
    (hlen : v.length = L + K * quads L) : Agree (fun j => L ≤ j) v (winFix K k body w) :=
  (h.trans (winFix_agree body (h.1.trans hlen))).mono (fun j hj => by
    rcases hj with hj | hj
    · exact hj
    · exact Nat.le_trans (Nat.le_add_right L _) hj.1)

theorem agreeD_frontCW (K m n r s : Nat) {v : Word} {L : Nat}
    (hlen : v.length = L + K * quads L) :
    Agree (fun j => L ≤ j) v (frontCW K m n r s v) := by
  unfold frontCW frontFW frontW
  exact agreeD_winFix _ (agreeD_winFix _ (agreeD_winFix _ (agreeD_winFix _ (agreeD_winFix _
    (agreeD_winFix _ (agreeD_winFix _ (agreeD_winFix _ (agreeD_winFix _ (agreeD_winFix _
      (Agree.refl _ v) hlen) hlen) hlen) hlen) hlen) hlen) hlen) hlen) hlen) hlen

theorem agreeD_copyW (K kb mm nn rr ss : Nat) {v w : Word} {L : Nat}
    (h : Agree (fun j => L ≤ j) v w) (hlen : v.length = L + K * quads L) :
    Agree (fun j => L ≤ j) v (copyW K kb mm nn rr ss w) := by
  unfold copyW
  exact agreeD_winFix _ (agreeD_winFix _ (agreeD_winFix _ (agreeD_winFix _ (agreeD_winFix _
    (agreeD_winFix _ (agreeD_winFix _ (agreeD_winFix _ h hlen) hlen) hlen) hlen) hlen) hlen)
    hlen) hlen

/-! ## The window of the removed cells -/

/-- **The rule of the window of the removed cells**, reading the window of the constants and the
last windows of the two copies. -/
def OrigR (r9 rA rB : Rel4) (L a b c d : Nat) : Prop :=
  (a = 0 ∧ d = 0 ∧ ∃ fd, fd < 4 ∧ r9 3 fd 0 0 ∧ ∃ x', x' < L + 1 ∧ ∃ y', y' < L + 1 ∧
    CellMap fd L b c x' y' ∧
      ((fd = 0 ∨ fd = 2) ∧ rA 0 x' y' 0 ∨ (fd = 1 ∨ fd = 3) ∧ rB 0 x' y' 0)) ∨
  (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ ∃ fd, fd < 4 ∧ r9 3 fd 0 0 ∧
    ((fd = 0 ∨ fd = 2) ∧ rA 1 0 0 0 ∨ (fd = 1 ∨ fd = 3) ∧ rB 1 0 0 0))

/-- The formula of the window of the removed cells. -/
def origBody (kA kB : Nat) : Fm 5 :=
  .or (.and (Fm.eq (.var 3) (.const 0)) (.and (Fm.eq (.var 0) (.const 0))
      (Fm.anyOf ((List.range 4).map fun fd =>
        .and (rdF 9 (.var 4) (.const 3) (.const fd) (.const 0) (.const 0))
          (.ex (.add (.var 4) (.const 1)) (.ex (.add (.var 5) (.const 1))
            (.and (cellMapF fd (.var 6) (.var 4) (.var 3) (.var 1) (.var 0))
              (.or (.and (Fm.ofBool (decide (fd = 0 ∨ fd = 2)))
                  (rdF kA (.var 6) (.const 0) (.var 1) (.var 0) (.const 0)))
                (.and (Fm.ofBool (decide (fd = 1 ∨ fd = 3)))
                  (rdF kB (.var 6) (.const 0) (.var 1) (.var 0) (.const 0)))))))))))
    (.and (Fm.eq (.var 3) (.const 1)) (.and (Fm.eq (.var 2) (.const 0))
      (.and (Fm.eq (.var 1) (.const 0)) (.and (Fm.eq (.var 0) (.const 0))
        (Fm.anyOf ((List.range 4).map fun fd =>
          .and (rdF 9 (.var 4) (.const 3) (.const fd) (.const 0) (.const 0))
            (.or (.and (Fm.ofBool (decide (fd = 0 ∨ fd = 2)))
                (rdF kA (.var 4) (.const 1) (.const 0) (.const 0) (.const 0)))
              (.and (Fm.ofBool (decide (fd = 1 ∨ fd = 3)))
                (rdF kB (.var 4) (.const 1) (.const 0) (.const 0) (.const 0))))))))))

theorem eval_origBody (kA kB : Nat) (w : Word) (L a b c d : Nat) :
    (origBody kA kB).eval w (env4 a b c d L) ↔
      OrigR (WR w L 9) (WR w L kA) (WR w L kB) L a b c d := by
  simp only [origBody, OrigR, eval_anyOf_range, Fm.eval_or, Fm.eval_and, Fm.eval_eq, Fm.eval_ex,
    eval_rdF, eval_cellMapF, Fm.eval_ofBool, decide_eq_true_eq, NumExpr.eval, extend_zero,
    extend_at_one, extend_at_two, extend_at_three, extend_at_four, extend_at_five, extend_at_six]

/-- **The window of the removed cells after its fixed point.** -/
theorem wO_exact {K kA kB kO : Nat} (hK : kO < K) (hk : 10 ≤ kO) (hA : kA ≠ kO) (hB : kB ≠ kO)
    {v : Word} {L : Nat} (hlen : v.length = L + K * quads L)
    (hz : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit v L kO a b c d)
    {r9 rA rB : Rel4} (e9 : WR v L 9 = r9) (eA : WR v L kA = rA) (eB : WR v L kB = rB) :
    Agree (InWin L kO) v (winFix K kO (origBody kA kB) v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (winFix K kO (origBody kA kB) v) L kO a b c d ↔ OrigR r9 rA rB L a b c d) := by
  refine winFix_exact_nr hK _ hlen hz _ ?_
  intro w hag a b c d _ _ _ _
  rw [eval_origBody, wr_keep (by omega) hag, wr_keep hA hag, wr_keep hB hag, e9, eA, eB]

/-! ## The new data part -/

/-- The new data part at the position `j`, read on the word after the windows (window `kO` of
the removed cells). -/
def ResetG (kO : Nat) (w : Word) (L j : Nat) : Prop :=
  (j = 1 ∧ (w[1]? = some true ∨
    (WR w L kO 1 0 0 0 ∧ ∃ x, x < L + 1 ∧ ∃ y, y < L + 1 ∧ InSW w L x y))) ∨
  (∃ x, x < L + 1 ∧ ∃ y, y < L + 1 ∧ j = 2 * pair x y ∧ InSW w L x y ∧ ¬ WR w L kO 0 x y 0)

/-- **The formula of the new data part**, in the variables `j` and `L`. -/
def resetGF (kO : Nat) : Fm 2 :=
  .or (.and (Fm.eq (.var 0) (.const 1))
      (.or (Fm.one (.const 1))
        (.and (rdF kO (.var 1) (.const 1) (.const 0) (.const 0) (.const 0))
          (Fm.ex2 (.add (.var 1) (.const 1)) (inSF (.var 3) (.var 1) (.var 0))))))
    (Fm.ex2 (.add (.var 1) (.const 1))
      (.and (Fm.eq (.var 2) (.mul (.const 2) (pairE (.var 1) (.var 0))))
        (.and (inSF (.var 3) (.var 1) (.var 0))
          (nrdF kO (.var 3) (.const 0) (.var 1) (.var 0) (.const 0)))))

theorem eval_resetGF (kO : Nat) (w : Word) (L j : Nat) :
    (resetGF kO).eval w (extend j (fun _ => L)) ↔ ResetG kO w L j := by
  simp only [resetGF, ResetG, Fm.eval_or, Fm.eval_and, Fm.eval_eq, Fm.eval_one, Fm.eval_ex2,
    eval_inSF, eval_rdF, eval_nrdF, eval_pairE, NumExpr.eval, extend_zero, extend_at_one,
    extend_at_two, extend_at_three]

/-! ## The round -/

/-- The word before the reset: all windows of a round. -/
noncomputable def genWinW (m n r s : Nat) (v : Word) : Word :=
  winFix 27 26 (origBody 17 25) (copyW 27 18 s r n m (copyW 27 10 m n r s (frontCW 27 m n r s v)))

/-- **One round of the machine of the general case.** -/
noncomputable def genStepW (m n r s : Nat) (v : Word) : Word :=
  resetW 27 (resetGF 26) (genWinW m n r s v)

theorem polyTime_genStepW (m n r s : Nat) : PolyTime (genStepW m n r s) := by
  have h : PolyTime (fun v => resetW 27 (resetGF 26) (winFix 27 26 (origBody 17 25)
      (copyW 27 18 s r n m (copyW 27 10 m n r s (frontCW 27 m n r s v))))) :=
    polyTime_comp (polyTime_resetW _ _) (polyTime_comp (polyTime_winFix _ _ _)
      (polyTime_comp (polyTime_copyW _ _ _ _ _ _) (polyTime_comp (polyTime_copyW _ _ _ _ _ _)
        (polyTime_frontCW _ _ _ _ _))))
  exact h

theorem agreeD_genWinW (m n r s : Nat) {v : Word} {L : Nat}
    (hlen : v.length = L + 27 * quads L) : Agree (fun j => L ≤ j) v (genWinW m n r s v) :=
  agreeD_winFix _ (agreeD_copyW _ _ _ _ _ _ (agreeD_copyW _ _ _ _ _ _ (agreeD_frontCW _ _ _ _ _
    hlen) hlen) hlen) hlen

theorem length_genStepW (m n r s : Nat) (v : Word) (L : Nat)
    (hlen : v.length = L + 27 * quads L) : (genStepW m n r s v).length = v.length := by
  unfold genStepW
  rw [length_resetW]
  exact (agreeD_genWinW m n r s hlen).1

/-- **The reset of a round**: the cells of the result are the cells of the input outside the
window `26`, and the flag is set if it was set or the window `26` rejects while there is a
cell. -/
theorem genStepW_reset {m n r s : Nat} {v : Word} {L : Nat} (hL : 2 ≤ L)
    (hlen : v.length = L + 27 * quads L) :
    Laid 27 L (genStepW m n r s v) ∧
    (∀ x y : Nat, InSW (genStepW m n r s v) L x y ↔
      InSW v L x y ∧ ¬ WR (genWinW m n r s v) L 26 0 x y 0) ∧
    ((genStepW m n r s v)[1]? = some true ↔ v[1]? = some true ∨
      (WR (genWinW m n r s v) L 26 1 0 0 0 ∧ ∃ x, x < L + 1 ∧ ∃ y, y < L + 1 ∧ InSW v L x y)) := by
  have ag := agreeD_genWinW m n r s hlen
  have hl : (genWinW m n r s v).length = L + 27 * quads L := ag.1.trans hlen
  have hin : ∀ x y : Nat, InSW (genWinW m n r s v) L x y ↔ InSW v L x y :=
    fun x y => ag.inSW (fun j hj h => by omega) x y
  have bit1 : (genWinW m n r s v)[1]? = v[1]? := ag.getElem (by omega)
  refine ⟨laid_resetW 27 (resetGF 26) hl, fun x y => ?_, ?_⟩
  · unfold genStepW InSW
    rw [resetW_bit 27 (resetGF 26) hl, eval_resetGF]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      rcases h5 with ⟨he, _⟩ | ⟨x', hx', y', hy', he, hin', hn⟩
      · omega
      · obtain ⟨rfl, rfl⟩ := pair_inj (Nat.eq_of_mul_eq_mul_left (by omega) he)
        exact ⟨(hin x y).mp hin', hn⟩
    · rintro ⟨⟨h1, h2, h3, h4⟩, hn⟩
      refine ⟨h1, h2, h3, h3, Or.inr ⟨x, by have := pair_ge x y; omega, y,
        by have := pair_ge x y; omega, rfl, (hin x y).mpr ⟨h1, h2, h3, h4⟩, hn⟩⟩
  · unfold genStepW
    rw [resetW_bit 27 (resetGF 26) hl, eval_resetGF]
    unfold ResetG
    rw [bit1]
    simp only [hin]
    constructor
    · rintro ⟨_, ⟨_, h⟩ | ⟨x, _, y, _, he, _⟩⟩
      · exact h
      · omega
    · intro h; exact ⟨by omega, Or.inl ⟨trivial, h⟩⟩

end Tiling.Rect2
