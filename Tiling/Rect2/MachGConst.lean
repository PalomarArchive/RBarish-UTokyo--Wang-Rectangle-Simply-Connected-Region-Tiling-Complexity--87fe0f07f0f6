module

public import Tiling.Rect2.MachGFrontF
public import Tiling.Rect2.MachGRd
import Lean.Elab.Tactic.Omega

/-!
# The constants of a round and the first ten windows

After the window of the frame, two windows compare prefixes of codes of labels of the same walk
(`wM_exact`): window `7` for the second walk, window `8` for the first walk. Window `9` holds the
constants of the round:

* `(0, tE, 0, 0)`: the time `tE` of the first walk at the left end of the chosen edge in the
  frame (the chosen time `t`, or `t + 1` if the step at the time `t` goes to the west or to the
  south);
* `(1, xt, yt, 0)`: the virtual point `(xt, yt)` of the first walk at the time `tE`;
* `(2, X, 0, 0)`: the virtual abscissa `X` of the start point of the second walk;
* `(3, fd, 0, 0)`: the frame `fd`, the direction of the step at the chosen time.

`wC_exact` describes the window; `frontC_exact` describes all ten windows (`FrontOK`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-- The frame of a round: the direction of the step of the first walk at the time `t`. -/
noncomputable def frameD (C : Cell → Prop) (c₀ : Cell) (t : Nat) : Nat :=
  stepDir (bwalk C c₀ t) (bwalk C c₀ (t + 1))

/-- The time of the first walk at the left end of the chosen edge in the frame. -/
noncomputable def timeE (C : Cell → Prop) (c₀ : Cell) (t : Nat) : Nat :=
  if frameD C c₀ t = 2 ∨ frameD C c₀ t = 3 then t + 1 else t

theorem timeE_le (C : Cell → Prop) (c₀ : Cell) (t : Nat) : timeE C c₀ t ≤ t + 1 := by
  unfold timeE; split <;> omega

/-- The time `b` is the time of the left end of the chosen edge, read on a word. -/
def TimeER (w : Word) (L b : Nat) : Prop :=
  ∃ t, t < L ∧ ¬ WR w L 3 0 t 0 0 ∧ ¬ WR w L 4 0 t 0 0 ∧
    (((MoveG 2 w L 2 t ∨ MoveG 2 w L 3 t) ∧ b = t + 1) ∨
      ((MoveG 2 w L 0 t ∨ MoveG 2 w L 1 t) ∧ b = t))

section formulas

variable {k : Nat}

/-- The formula of `TimeER`. -/
def timeEF (L b : NumExpr k) : Fm k :=
  .ex L (.and (nrdF 3 L.lift (.const 0) (.var 0) (.const 0) (.const 0))
    (.and (nrdF 4 L.lift (.const 0) (.var 0) (.const 0) (.const 0))
      (.or (.and (.or (moveGF 2 2 L.lift (.var 0)) (moveGF 2 3 L.lift (.var 0)))
          (Fm.eq b.lift (.add (.var 0) (.const 1))))
        (.and (.or (moveGF 2 0 L.lift (.var 0)) (moveGF 2 1 L.lift (.var 0)))
          (Fm.eq b.lift (.var 0))))))

theorem eval_timeEF (w : Word) (L b : NumExpr k) (env : Env k) :
    (timeEF L b).eval w env ↔ TimeER w (L.eval env) (b.eval env) := by
  simp only [timeEF, TimeER, Fm.eval_ex, Fm.eval_and, Fm.eval_or, Fm.eval_eq, eval_nrdF,
    eval_moveGF, NumExpr.eval, NumExpr.eval_lift, extend_zero]

end formulas

/-- The rule of the window of the constants at the quadruple `(a, b, c, d)`. -/
def ConstR (w : Word) (L a b c d : Nat) : Prop :=
  (a = 0 ∧ c = 0 ∧ d = 0 ∧ TimeER w L b) ∨
  (a = 1 ∧ d = 0 ∧ ∃ tE, tE < L + 1 ∧ TimeER w L tE ∧ WR w L 6 1 tE b c) ∨
  (a = 2 ∧ c = 0 ∧ d = 0 ∧ ∃ y, y < L + 1 ∧ WR w L 6 2 0 b y) ∨
  (a = 3 ∧ c = 0 ∧ d = 0 ∧ ∃ fd, fd < 4 ∧ b = fd ∧ ∃ t, t < L ∧ ¬ WBit w L 3 0 t 0 0 ∧
    ¬ WBit w L 4 0 t 0 0 ∧ MoveG 2 w L fd t)

/-- **The rule of the window of the constants.** -/
def constBody : Fm 5 :=
  .or (.and (Fm.eq (.var 3) (.const 0)) (.and (Fm.eq (.var 1) (.const 0))
      (.and (Fm.eq (.var 0) (.const 0)) (timeEF (.var 4) (.var 2)))))
    (.or (.and (Fm.eq (.var 3) (.const 1)) (.and (Fm.eq (.var 0) (.const 0))
        (.ex (.add (.var 4) (.const 1)) (.and (timeEF (.var 5) (.var 0))
          (rdF 6 (.var 5) (.const 1) (.var 0) (.var 3) (.var 2))))))
      (.or (.and (Fm.eq (.var 3) (.const 2)) (.and (Fm.eq (.var 1) (.const 0))
          (.and (Fm.eq (.var 0) (.const 0)) (.ex (.add (.var 4) (.const 1))
            (rdF 6 (.var 5) (.const 2) (.const 0) (.var 3) (.var 0))))))
        (.and (Fm.eq (.var 3) (.const 3)) (.and (Fm.eq (.var 1) (.const 0))
          (.and (Fm.eq (.var 0) (.const 0))
            (Fm.anyOf ((List.range 4).map fun fd =>
              .and (Fm.eq (.var 2) (.const fd)) (frameF fd (.var 4)))))))))

theorem eval_constBody (w : Word) (L a b c d : Nat) :
    constBody.eval w (env4 a b c d L) ↔ ConstR w L a b c d := by
  simp only [constBody, ConstR, Fm.eval_or, Fm.eval_and, Fm.eval_eq, Fm.eval_ex, eval_timeEF,
    eval_rdF, eval_anyOf_range, eval_frameF, NumExpr.eval, extend_zero, extend_at_one,
    extend_at_two, extend_at_three, extend_at_four, extend_at_five]

/-- The meaning of the window of the constants, for the relation `T6` of the window of the
frame. -/
def ConstT (C : Cell → Prop) (c₀ : Cell) (t : Nat) (T6 : Rel4) (L : Nat) : Rel4 :=
  fun a b c d =>
    (a = 0 ∧ c = 0 ∧ d = 0 ∧ b = timeE C c₀ t) ∨
    (a = 1 ∧ d = 0 ∧ Bnd L T6 1 (timeE C c₀ t) b c) ∨
    (a = 2 ∧ c = 0 ∧ d = 0 ∧ ∃ y, y < L + 1 ∧ Bnd L T6 2 0 b y) ∨
    (a = 3 ∧ c = 0 ∧ d = 0 ∧ b = frameD C c₀ t)

/-- The time of the left end of the chosen edge, on words. -/
theorem timeER_iff {m s : Nat} {w : Word} {L : Nat} (hL : 2 ≤ L) {C : Cell → Prop}
    {c₀ : Cell} (hbd : ∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L)
    (ho : Topo.BoundaryPoint C c₀)
    (h2 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit w L 2 a b c d ↔ TWk m s C c₀ a b c d))
    (h3 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
      (WBit w L 3 a b c d ↔ TN m s true C c₀ L a b c d))
    (h4 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
      (WBit w L 4 a b c d ↔ TE m s true C c₀ L a b c d))
    {t : Nat} (ht : IsChosenT m s true C c₀ L t) (b : Nat) :
    TimeER w L b ↔ b = timeE C c₀ t := by
  have hfr := fun fd (hfd : fd < 4) => frame_iff hL hbd ho h2 h3 h4 ht hfd
  have hwr : ∀ k t', t' < L → (WR w L k 0 t' 0 0 ↔ WBit w L k 0 t' 0 0) := fun k t' ht' =>
    ⟨fun h => h.2.2.2.2, fun h => ⟨by omega, by omega, by omega, by omega, h⟩⟩
  have htL := ht.1.1
  have hmove : ∀ fd, fd < 4 → (MoveG 2 w L fd t ↔ fd = frameD C c₀ t) := by
    intro fd hfd
    constructor
    · intro hm
      obtain ⟨hn, he⟩ := (chosen_iff htL).mp ht
      exact (hfr fd hfd).mp ⟨t, htL,
        fun h => hn ((h3 0 t 0 0 (by omega) (by omega) (by omega) (by omega)).mp h),
        fun h => he ((h4 0 t 0 0 (by omega) (by omega) (by omega) (by omega)).mp h), hm⟩
    · intro e
      obtain ⟨t', ht', hn, he, hm⟩ := (hfr fd hfd).mpr e
      have hc := (chosen_iff ht').mpr
        ⟨fun h => hn ((h3 0 t' 0 0 (by omega) (by omega) (by omega) (by omega)).mpr h),
          fun h => he ((h4 0 t' 0 0 (by omega) (by omega) (by omega) (by omega)).mpr h)⟩
      rw [← ht.unique hc] at hm
      exact hm
  have hd := stepDir_lt (bwalk C c₀ t) (bwalk C c₀ (t + 1))
  have hchosen : ∀ t', t' < L → ¬ WR w L 3 0 t' 0 0 → ¬ WR w L 4 0 t' 0 0 → t' = t := by
    intro t' ht' hn he
    rw [hwr 3 t' ht'] at hn
    rw [hwr 4 t' ht'] at he
    have hc := (chosen_iff ht').mpr
      ⟨fun h => hn ((h3 0 t' 0 0 (by omega) (by omega) (by omega) (by omega)).mpr h),
        fun h => he ((h4 0 t' 0 0 (by omega) (by omega) (by omega) (by omega)).mpr h)⟩
    exact (ht.unique hc).symm
  unfold TimeER timeE
  constructor
  · rintro ⟨t', ht', hn, he, hcase⟩
    obtain rfl := hchosen t' ht' hn he
    rcases hcase with ⟨hm | hm, rfl⟩ | ⟨hm | hm, rfl⟩
    · rw [← (hmove 2 (by omega)).mp hm]; simp
    · rw [← (hmove 3 (by omega)).mp hm]; simp
    · rw [← (hmove 0 (by omega)).mp hm]; simp
    · rw [← (hmove 1 (by omega)).mp hm]; simp
  · intro hb
    obtain ⟨hn, he⟩ := (chosen_iff htL).mp ht
    refine ⟨t, htL, fun h => hn ((h3 0 t 0 0 (by omega) (by omega) (by omega) (by omega)).mp
      ((hwr 3 t htL).mp h)), fun h => he ((h4 0 t 0 0 (by omega) (by omega) (by omega)
      (by omega)).mp ((hwr 4 t htL).mp h)), ?_⟩
    have hm := (hmove _ hd).mpr rfl
    unfold frameD at hb
    have : stepDir (bwalk C c₀ t) (bwalk C c₀ (t + 1)) = 0 ∨
        stepDir (bwalk C c₀ t) (bwalk C c₀ (t + 1)) = 1 ∨
        stepDir (bwalk C c₀ t) (bwalk C c₀ (t + 1)) = 2 ∨
        stepDir (bwalk C c₀ t) (bwalk C c₀ (t + 1)) = 3 := by omega
    unfold frameD at hm
    rcases this with e | e | e | e <;> rw [e] at hm hb <;> simp at hb
    · exact Or.inr ⟨Or.inl hm, hb⟩
    · exact Or.inr ⟨Or.inr hm, hb⟩
    · exact Or.inl ⟨Or.inl hm, hb⟩
    · exact Or.inl ⟨Or.inr hm, hb⟩

/-- **The window of the constants after its fixed point.** -/
theorem wC_exact {K kC : Nat} (hK : kC < K) (hkC : 7 ≤ kC) {m s : Nat} {v : Word} {L : Nat}
    (hL : 2 ≤ L) (hlen : v.length = L + K * quads L)
    (hz : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit v L kC a b c d)
    {C : Cell → Prop} (hbd : ∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) {c₀ : Cell}
    (ho : Topo.BoundaryPoint C c₀)
    (h2 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit v L 2 a b c d ↔ TWk m s C c₀ a b c d))
    (h3 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
      (WBit v L 3 a b c d ↔ TN m s true C c₀ L a b c d))
    (h4 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
      (WBit v L 4 a b c d ↔ TE m s true C c₀ L a b c d))
    {T6 : Rel4} (h6 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit v L 6 a b c d ↔ T6 a b c d))
    {t : Nat} (ht : IsChosenT m s true C c₀ L t) :
    Agree (InWin L kC) v (winFix K kC constBody v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (winFix K kC constBody v) L kC a b c d ↔ ConstT C c₀ t T6 L a b c d) := by
  refine winFix_exact_nr hK constBody hlen hz _ ?_
  intro w hag a b c d ha hb hc hd
  have h2w := win_of_agree (by omega) hag h2
  have h3w := win_of_agree (by omega) hag h3
  have h4w := win_of_agree (by omega) hag h4
  have h6w : WR w L 6 = Bnd L T6 := by rw [wr_keep (by omega) hag]; exact wr_eq h6
  have hti := timeER_iff hL hbd ho h2w h3w h4w ht
  have hfr := fun fd (hfd : fd < 4) => frame_iff hL hbd ho h2w h3w h4w ht hfd
  have htE : timeE C c₀ t ≤ L := by have := timeE_le C c₀ t; have := ht.1.1; omega
  rw [eval_constBody]
  unfold ConstR ConstT
  rw [h6w, hti]
  constructor
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, tE, _, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, fd, hfd, rfl, h4⟩)
    · exact Or.inl ⟨h1, h2, h3, h4⟩
    · rw [hti] at h3; subst h3; exact Or.inr (Or.inl ⟨h1, h2, h4⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, (hfr b hfd).mp h4⟩))
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact Or.inl ⟨h1, h2, h3, h4⟩
    · exact Or.inr (Or.inl ⟨h1, h2, timeE C c₀ t, by omega, (hti _).mpr rfl, h4⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩))
    · subst h4
      exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, _, stepDir_lt _ _, rfl, (hfr _
        (stepDir_lt _ _)).mpr rfl⟩))

end Tiling.Rect2
