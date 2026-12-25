module

public import Tiling.Rect2.MachGFrameE
import Lean.Elab.Tactic.Omega

/-!
# The runs of a proposed stair, read from the codes of a second label

In normal position, with second labels normalized at the point of the chosen edge, the label at
a lower edge of a stair is `h^(A(k-1) - X) v^(-s L(k-1)) h^(A(k-2) - A(k-1)) ⋯ v^(-s L 0)`
followed by a power of `h`. Reading its codes from the first syllable, every code of a power of
`v` (a code above `rr`) is the syllable of one run, from the top down; the run has `L` layers
with `nn ∣ ss L + b`, `0 < L < nn`, where `v^b` is the syllable, and its bottom lies `ss L`
below its top. The top of the first run is the ordinate `yt` of the chosen edge.

The window `kR` holds `(0, t, j, y)` if the code at the position `j` of the label at the time
`t` of the second walk is the syllable of a run whose bottom has the ordinate `y` (`RunsC`), for
the codes `vk t` read from the window of the frame (tag `4`). The positions of the runs are
`j₀, j₀ + 2, …` with `j₀ = 0` if the first code is a power of `v` and `j₀ = 1` otherwise, and the
codes between them are powers of `h`. `wR_exact` describes the window.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-- The syllable with the code `cd` (a power of `v`) gives a run of `L` layers from the ordinate
`y'` down to `y`. -/
def RunLy (rr nn ss cd y y' : Nat) : Prop :=
  ∃ L, 0 < L ∧ L < nn ∧ (∃ q, q < ss + 2 ∧ ss * L + (cd - rr) = q * nn) ∧ y + ss * L = y'

/-- **The runs read from codes**, from the top down: `RunsC vk rr nn ss yt j y` if the code at
the position `j` is the syllable of a run with the bottom at `y`. -/
inductive RunsC (vk : Nat → Option Nat) (rr nn ss yt : Nat) : Nat → Nat → Prop
  | base0 (cd y : Nat) : vk 0 = some cd → rr < cd → RunLy rr nn ss cd y yt →
      RunsC vk rr nn ss yt 0 y
  | base1 (c0 cd y : Nat) : vk 0 = some c0 → c0 < rr → vk 1 = some cd → rr < cd →
      RunLy rr nn ss cd y yt → RunsC vk rr nn ss yt 1 y
  | step (j y' c1 cd y : Nat) : RunsC vk rr nn ss yt j y' → vk (j + 1) = some c1 → c1 < rr →
      vk (j + 2) = some cd → rr < cd → RunLy rr nn ss cd y y' → RunsC vk rr nn ss yt (j + 2) y

theorem RunsC.le_yt {vk : Nat → Option Nat} {rr nn ss yt j y : Nat}
    (h : RunsC vk rr nn ss yt j y) : y ≤ yt := by
  induction h with
  | base0 _ _ _ _ hL => obtain ⟨L, _, _, _, e⟩ := hL; omega
  | base1 _ _ _ _ _ _ _ hL => obtain ⟨L, _, _, _, e⟩ := hL; omega
  | step _ _ _ _ _ _ _ _ _ _ hL ih => obtain ⟨L, _, _, _, e⟩ := hL; omega

section formulas

variable {k : Nat}

/-- The formula of `RunLy`. -/
def runLyF (rr nn ss : Nat) (cd y y' : NumExpr k) : Fm k :=
  Fm.anyOf ((List.range nn).map fun L => .and (Fm.ofBool (decide (0 < L)))
    (.and (Fm.anyOf ((List.range (ss + 2)).map fun q =>
        Fm.eq (.add (.const (ss * L)) (.sub cd (.const rr))) (.const (q * nn))))
      (Fm.eq (.add y (.const (ss * L))) y')))

theorem eval_runLyF (rr nn ss : Nat) (w : Word) (cd y y' : NumExpr k) (env : Env k) :
    (runLyF rr nn ss cd y y').eval w env ↔
      RunLy rr nn ss (cd.eval env) (y.eval env) (y'.eval env) := by
  simp only [runLyF, RunLy, eval_anyOf_range, Fm.eval_and, Fm.eval_ofBool, decide_eq_true_eq,
    Fm.eval_eq, NumExpr.eval]
  constructor
  · rintro ⟨L, hL, h0, ⟨q, hq, e⟩, e'⟩; exact ⟨L, h0, hL, ⟨q, hq, e⟩, e'⟩
  · rintro ⟨L, h0, hL, ⟨q, hq, e⟩, e'⟩; exact ⟨L, hL, h0, ⟨q, hq, e⟩, e'⟩

end formulas

/-- The rule of the window `kR` at the quadruple `(a, b, c, d)`. -/
def RRuleW (kF kR rr nn ss : Nat) (w : Word) (L a b c d : Nat) : Prop :=
  a = 0 ∧
  ((c = 0 ∧ ∃ cd, cd < L + 1 ∧ WBit w L kF 4 b 0 cd ∧ rr < cd ∧
      ∃ X, X < L + 1 ∧ ∃ yt, yt < L + 1 ∧ WBit w L kF 2 0 X yt ∧ RunLy rr nn ss cd d yt) ∨
   (c = 1 ∧ ∃ c0, c0 < L + 1 ∧ WBit w L kF 4 b 0 c0 ∧ c0 < rr ∧
      ∃ cd, cd < L + 1 ∧ WBit w L kF 4 b 1 cd ∧ rr < cd ∧
      ∃ X, X < L + 1 ∧ ∃ yt, yt < L + 1 ∧ WBit w L kF 2 0 X yt ∧ RunLy rr nn ss cd d yt) ∨
   (2 ≤ c ∧ ∃ y', y' < L + 1 ∧ WBit w L kR 0 b (c - 2) y' ∧
      ∃ c1, c1 < L + 1 ∧ WBit w L kF 4 b (c - 1) c1 ∧ c1 < rr ∧
      ∃ cd, cd < L + 1 ∧ WBit w L kF 4 b c cd ∧ rr < cd ∧ RunLy rr nn ss cd d y'))

/-- **The rule of the window of the runs.** -/
def rBody (kF kR rr nn ss : Nat) : Fm 5 :=
  let c0 : Fm 5 := .and (Fm.eq (.var 1) (.const 0)) (.ex (.add (.var 4) (.const 1))
    (.and (winF kF (.var 5) (.const 4) (.var 3) (.const 0) (.var 0))
      (.and (Fm.lt (.const rr) (.var 0)) (Fm.ex2 (.add (.var 5) (.const 1))
        (.and (winF kF (.var 7) (.const 2) (.const 0) (.var 1) (.var 0))
          (runLyF rr nn ss (.var 2) (.var 3) (.var 0)))))))
  let c1 : Fm 5 := .and (Fm.eq (.var 1) (.const 1)) (.ex (.add (.var 4) (.const 1))
    (.and (winF kF (.var 5) (.const 4) (.var 3) (.const 0) (.var 0))
      (.and (Fm.lt (.var 0) (.const rr)) (.ex (.add (.var 5) (.const 1))
        (.and (winF kF (.var 6) (.const 4) (.var 4) (.const 1) (.var 0))
          (.and (Fm.lt (.const rr) (.var 0)) (Fm.ex2 (.add (.var 6) (.const 1))
            (.and (winF kF (.var 8) (.const 2) (.const 0) (.var 1) (.var 0))
              (runLyF rr nn ss (.var 2) (.var 4) (.var 0))))))))))
  let c2 : Fm 5 := .and (.le (.const 2) (.var 1)) (.ex (.add (.var 4) (.const 1))
    (.and (winF kR (.var 5) (.const 0) (.var 3) (.sub (.var 2) (.const 2)) (.var 0))
      (.ex (.add (.var 5) (.const 1))
        (.and (winF kF (.var 6) (.const 4) (.var 4) (.sub (.var 3) (.const 1)) (.var 0))
          (.and (Fm.lt (.var 0) (.const rr)) (.ex (.add (.var 6) (.const 1))
            (.and (winF kF (.var 7) (.const 4) (.var 5) (.var 4) (.var 0))
              (.and (Fm.lt (.const rr) (.var 0))
                (runLyF rr nn ss (.var 0) (.var 3) (.var 2))))))))))
  .and (Fm.eq (.var 3) (.const 0)) (.or c0 (.or c1 c2))

theorem eval_rBody (kF kR rr nn ss : Nat) (w : Word) (L a b c d : Nat) :
    (rBody kF kR rr nn ss).eval w (env4 a b c d L) ↔ RRuleW kF kR rr nn ss w L a b c d := by
  simp only [rBody, RRuleW, Fm.eval_and, Fm.eval_or, Fm.eval_eq, Fm.eval_le, Fm.eval_lt,
    Fm.eval_ex, Fm.eval_ex2, eval_winF, eval_runLyF, NumExpr.eval, extend_zero, extend_at_one,
    extend_at_two, extend_at_three, extend_at_four, extend_at_five, extend_at_six,
    extend_at_seven, extend_at_eight]

/-- **The window of the runs after its fixed point.** The window of the frame shows the
virtual codes `vk` of the second labels (tag `4`) and the virtual point `(X, yt)` of the second
walk at the time `0` (tag `2`). -/
theorem wR_exact {K kF kR : Nat} (hK : kR < K) (hkF : kF ≠ kR) (rr nn ss : Nat) {v : Word}
    {L : Nat} (hL : 4 ≤ L) (hlen : v.length = L + K * quads L)
    (hz : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit v L kR a b c d)
    {vk : Nat → Nat → Option Nat}
    (hvk : ∀ t j c, t ≤ L → j ≤ L → c ≤ L → (WBit v L kF 4 t j c ↔ vk t j = some c))
    (hvkb : ∀ t j c, vk t j = some c → c ≤ L) {X yt : Nat} (hX : X ≤ L) (hyt : yt ≤ L)
    (h2 : ∀ x y, x ≤ L → y ≤ L → (WBit v L kF 2 0 x y ↔ x = X ∧ y = yt)) :
    Agree (InWin L kR) v (winFix K kR (rBody kF kR rr nn ss) v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (winFix K kR (rBody kF kR rr nn ss) v) L kR a b c d ↔
          (a = 0 ∧ RunsC (vk b) rr nn ss yt c d)) := by
  have rdF : ∀ w, Agree (InWin L kR) v w →
      (∀ t j c, t ≤ L → j ≤ L → c ≤ L → (WBit w L kF 4 t j c ↔ vk t j = some c)) ∧
      (∀ x y, x ≤ L → y ≤ L → (WBit w L kF 2 0 x y ↔ x = X ∧ y = yt)) := by
    intro w hag
    refine ⟨fun t j c ht hj hc => ?_, fun x y hx hy => ?_⟩
    · rw [hag.wbit (not_inWin_lt (by omega) ht hj hc hkF.symm)]; exact hvk t j c ht hj hc
    · rw [hag.wbit (not_inWin_lt (by omega) (Nat.zero_le _) hx hy hkF.symm)]; exact h2 x y hx hy
  refine winFix_exact hK (rBody kF kR rr nn ss) hlen hz (fun a b c d => a = 0 ∧
    RunsC (vk b) rr nn ss yt c d) ?_ ?_
  · intro w hag hsd a b c d ha hb hc hd hbody
    obtain ⟨r4, r2⟩ := rdF w hag
    rw [eval_rBody] at hbody
    obtain ⟨rfl, hcase⟩ := hbody
    refine ⟨rfl, ?_⟩
    rcases hcase with ⟨rfl, cd, hcd, b1, hlt, X', hX', y', hy', b2, hR⟩ |
      ⟨rfl, c0, hc0, b0, hlt0, cd, hcd, b1, hlt, X', hX', y', hy', b2, hR⟩ |
      ⟨hc2, y', hy', bR, c1, hc1, b1, hlt1, cd, hcd, b2, hlt, hR⟩
    · obtain ⟨_, rfl⟩ := (r2 _ _ (by omega) (by omega)).mp b2
      exact RunsC.base0 cd d ((r4 _ _ _ hb (by omega) (by omega)).mp b1) hlt hR
    · obtain ⟨_, rfl⟩ := (r2 _ _ (by omega) (by omega)).mp b2
      exact RunsC.base1 c0 cd d ((r4 _ _ _ hb (by omega) (by omega)).mp b0) hlt0
        ((r4 _ _ _ hb (by omega) (by omega)).mp b1) hlt hR
    · obtain ⟨_, hprev⟩ := hsd 0 b (c - 2) y' (by omega) hb (by omega) (by omega) bR
      have e := RunsC.step (c - 2) y' c1 cd d hprev
        (by rw [show c - 2 + 1 = c - 1 by omega]; exact (r4 _ _ _ hb (by omega) (by omega)).mp b1)
        hlt1 (by rw [show c - 2 + 2 = c by omega]; exact (r4 _ _ _ hb (by omega) (by omega)).mp b2)
        hlt hR
      rwa [show c - 2 + 2 = c by omega] at e
  · intro w hag hcl a b c d ha hb hc hd hT
    obtain ⟨r4, r2⟩ := rdF w hag
    obtain ⟨rfl, hT⟩ := hT
    have key : ∀ j y, RunsC (vk b) rr nn ss yt j y → j ≤ L → WBit w L kR 0 b j y := by
      intro j y hR
      induction hR with
      | base0 cd y h1 h2' h3 =>
        intro _
        have hyle : y ≤ yt := RunsC.le_yt (RunsC.base0 (vk := vk b) cd y h1 h2' h3)
        apply hcl 0 b 0 y (by omega) hb (by omega) (by omega)
        rw [eval_rBody]
        exact ⟨rfl, Or.inl ⟨rfl, cd, by have := hvkb _ _ _ h1; omega,
          (r4 _ _ _ hb (by omega) (hvkb _ _ _ h1)).mpr h1, h2', X, by omega, yt, by omega,
          (r2 _ _ hX hyt).mpr ⟨rfl, rfl⟩, h3⟩⟩
      | base1 c0 cd y h0 h0' h1 h2' h3 =>
        intro _
        have hyle : y ≤ yt := RunsC.le_yt (RunsC.base1 (vk := vk b) c0 cd y h0 h0' h1 h2' h3)
        apply hcl 0 b 1 y (by omega) hb (by omega) (by omega)
        rw [eval_rBody]
        exact ⟨rfl, Or.inr (Or.inl ⟨rfl, c0, by have := hvkb _ _ _ h0; omega,
          (r4 _ _ _ hb (by omega) (hvkb _ _ _ h0)).mpr h0, h0', cd,
          by have := hvkb _ _ _ h1; omega, (r4 _ _ _ hb (by omega) (hvkb _ _ _ h1)).mpr h1, h2',
          X, by omega, yt, by omega, (r2 _ _ hX hyt).mpr ⟨rfl, rfl⟩, h3⟩)⟩
      | step j y' c1 cd y hprev h1 h1' h2' h2'' h3 ih =>
        intro hj
        have hy' := RunsC.le_yt hprev
        have hy : y ≤ y' := by obtain ⟨L', _, _, _, e⟩ := h3; omega
        apply hcl 0 b (j + 2) y (by omega) hb hj (by omega)
        rw [eval_rBody]
        refine ⟨rfl, Or.inr (Or.inr ⟨by omega, y', by omega, ?_, c1,
          by have := hvkb _ _ _ h1; omega, ?_, h1', cd, by have := hvkb _ _ _ h2'; omega, ?_,
          h2'', h3⟩)⟩
        · rw [show j + 2 - 2 = j by omega]; exact ih (by omega)
        · rw [show j + 2 - 1 = j + 1 by omega]
          exact (r4 _ _ _ hb (by omega) (hvkb _ _ _ h1)).mpr h1
        · exact (r4 _ _ _ hb hj (hvkb _ _ _ h2')).mpr h2'
    exact key c d hT hc

end Tiling.Rect2
