module

public import Tiling.Rect2.MachGHeight
import Lean.Elab.Tactic.Omega

/-!
# The highest edges of a boundary walk and the chosen time

Two windows find the times `t < L` at which the walk from `o` in the window `kW` runs along an
edge of the greatest height (`IsMaxT`), and the least such time (`IsChosenT`):

* window `kN`: `(0, t, 0, 0)` if `t < L` and some edge at a time below `L` is higher;
* window `kE`: `(0, t, 0, 0)` if some time `t' < t` (with `t' < L`) is not in the window `kN`.

The chosen time is the time `t < L` that is in neither window (`chosen_iff`). The general
facts on windows without recursion (`winFix_exact_nr`) and on reading earlier windows on words
that agree outside a window (`win_of_agree`) are stated first.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Windows without recursion -/

/-- **A window whose rule does not read the window itself is exact** if the rule holds exactly
for the quadruples of `T`, on every word that agrees with `v` outside the window. -/
theorem winFix_exact_nr {K k L : Nat} (hk : k < K) (body : Fm 5) {v : Word}
    (hlen : v.length = L + K * quads L)
    (hzero : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit v L k a b c d)
    (T : Nat → Nat → Nat → Nat → Prop)
    (hiff : ∀ w, Agree (InWin L k) v w → ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
      (body.eval w (env4 a b c d L) ↔ T a b c d)) :
    Agree (InWin L k) v (winFix K k body v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (winFix K k body v) L k a b c d ↔ T a b c d) :=
  winFix_exact hk body hlen hzero T
    (fun w hag _ a b c d ha hb hc hd hbody => (hiff w hag a b c d ha hb hc hd).mp hbody)
    (fun w hag hcl a b c d ha hb hc hd hT =>
      hcl a b c d ha hb hc hd ((hiff w hag a b c d ha hb hc hd).mpr hT))

/-- An exact window other than `k` stays exact on words that agree outside the window `k`. -/
theorem win_of_agree {L k k' : Nat} (hk : k' ≠ k) {v w : Word} (hag : Agree (InWin L k) v w)
    {T : Nat → Nat → Nat → Nat → Prop}
    (h : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit v L k' a b c d ↔ T a b c d)) :
    ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit w L k' a b c d ↔ T a b c d) := by
  intro a b c d ha hb hc hd
  rw [hag.wbit (inWin_ne (inWin_wpos ha hb hc hd) hk.symm)]
  exact h a b c d ha hb hc hd

/-- An exact window stays exact after a window fixed point of another window. -/
theorem win_of_agree' {L k k' : Nat} (hk : k' ≠ k) {v w : Word} (hag : Agree (InWin L k) v w)
    {T : Nat → Nat → Nat → Nat → Prop}
    (h : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit v L k' a b c d ↔ T a b c d)) :
    ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit w L k' a b c d ↔ T a b c d) :=
  win_of_agree hk hag h

/-! ## Highest edges -/

/-- The time `t < L` is a time of an edge of the greatest height among the times below `L`. -/
def IsMaxT (m s : Nat) (ρ : Bool) (C : Cell → Prop) (o : Cell) (L t : Nat) : Prop :=
  t < L ∧ ∀ t', t' < L → walkEdgeHt m s ρ C o t' ≤ walkEdgeHt m s ρ C o t

/-- The chosen time: the least time of an edge of the greatest height. -/
def IsChosenT (m s : Nat) (ρ : Bool) (C : Cell → Prop) (o : Cell) (L t : Nat) : Prop :=
  IsMaxT m s ρ C o L t ∧ ∀ t', t' < t → ¬ IsMaxT m s ρ C o L t'

theorem exists_isMaxT (m s : Nat) (ρ : Bool) (C : Cell → Prop) (o : Cell) {L : Nat}
    (hL : 0 < L) : ∃ t, IsMaxT m s ρ C o L t := by
  have : ∀ N, 0 < N → ∃ t, t < N ∧
      ∀ t', t' < N → walkEdgeHt m s ρ C o t' ≤ walkEdgeHt m s ρ C o t := by
    intro N
    induction N with
    | zero => intro h; omega
    | succ N ih =>
      intro _
      by_cases hN : N = 0
      · subst hN
        exact ⟨0, by omega, fun t' ht' => by rw [show t' = 0 by omega]; exact Nat.le_refl _⟩
      obtain ⟨t, ht, hmx⟩ := ih (by omega)
      by_cases hlt : walkEdgeHt m s ρ C o t < walkEdgeHt m s ρ C o N
      · refine ⟨N, by omega, fun t' ht' => ?_⟩
        by_cases h' : t' < N
        · have := hmx t' h'; omega
        · rw [show t' = N by omega]; exact Nat.le_refl _
      · refine ⟨t, by omega, fun t' ht' => ?_⟩
        by_cases h' : t' < N
        · exact hmx t' h'
        · rw [show t' = N by omega]; omega
  obtain ⟨t, ht, h⟩ := this L hL
  exact ⟨t, ht, h⟩

theorem exists_isChosenT (m s : Nat) (ρ : Bool) (C : Cell → Prop) (o : Cell) {L : Nat}
    (hL : 0 < L) : ∃ t, IsChosenT m s ρ C o L t := by
  obtain ⟨t, ht⟩ := exists_isMaxT m s ρ C o hL
  obtain ⟨k, hk, hfirst⟩ := exists_first (fun k => ¬ IsMaxT m s ρ C o L k) ⟨t, fun h => h ht⟩
  exact ⟨k, Classical.not_not.mp hk, hfirst⟩

theorem IsChosenT.unique {m s : Nat} {ρ : Bool} {C : Cell → Prop} {o : Cell} {L t t' : Nat}
    (h : IsChosenT m s ρ C o L t) (h' : IsChosenT m s ρ C o L t') : t = t' := by
  rcases Nat.lt_trichotomy t t' with hlt | heq | hgt
  · exact absurd h.1 (h'.2 t hlt)
  · exact heq
  · exact absurd h'.1 (h.2 t' hgt)

/-! ## The two windows -/

/-- The rule of the window `kN`. -/
def NRuleW (kW m : Nat) (ρ : Bool) (w : Word) (L a b c d : Nat) : Prop :=
  a = 0 ∧ c = 0 ∧ d = 0 ∧ b + 1 ≤ L ∧ ∃ t', t' < L ∧ ∃ h, h < L + 1 ∧ ∃ h', h' < L + 1 ∧
    EdgeHtW kW m ρ w L b h ∧ EdgeHtW kW m ρ w L t' h' ∧ h < h'

/-- **The rule of the window `kN`.** -/
def nBody (kW m : Nat) (ρ : Bool) : Fm 5 :=
  .and (Fm.eq (.var 3) (.const 0)) (.and (Fm.eq (.var 1) (.const 0))
    (.and (Fm.eq (.var 0) (.const 0)) (.and (.le (.add (.var 2) (.const 1)) (.var 4))
      (.ex (.var 4) (Fm.ex2 (.add (.var 5) (.const 1))
        (.and (edgeHtF kW m ρ (.var 7) (.var 5) (.var 1))
          (.and (edgeHtF kW m ρ (.var 7) (.var 2) (.var 0)) (Fm.lt (.var 1) (.var 0)))))))))

theorem eval_nBody (kW m : Nat) (ρ : Bool) (w : Word) (L a b c d : Nat) :
    (nBody kW m ρ).eval w (env4 a b c d L) ↔ NRuleW kW m ρ w L a b c d := by
  simp only [nBody, NRuleW, Fm.eval_and, Fm.eval_eq, Fm.eval_le, Fm.eval_lt, Fm.eval_ex,
    Fm.eval_ex2, eval_edgeHtF, NumExpr.eval, extend_zero, extend_at_one, extend_at_two,
    extend_at_three, extend_at_four, extend_at_five, extend_at_six, extend_at_seven]

/-- The meaning of the window `kN`. -/
def TN (m s : Nat) (ρ : Bool) (C : Cell → Prop) (o : Cell) (L a b c d : Nat) : Prop :=
  a = 0 ∧ c = 0 ∧ d = 0 ∧ b < L ∧ ∃ t', t' < L ∧ walkEdgeHt m s ρ C o b < walkEdgeHt m s ρ C o t'

theorem len_strip_le {m s : Nat} (k : Bool) (g : FP m s) : (FP.strip k g).len ≤ g.len := by
  obtain ⟨w, hw⟩ := g
  cases w with
  | nil => exact Nat.le_refl _
  | cons x w =>
    unfold FP.strip FP.len
    dsimp only
    rw [FP.stripW_cons]
    split <;> simp

/-- Edge heights below `L` are at most `L`. -/
theorem walkEdgeHt_le (m s : Nat) (ρ : Bool) (C : Cell → Prop) (o : Cell) {L t : Nat} (ht : t < L) :
    walkEdgeHt m s ρ C o t ≤ L := by
  unfold walkEdgeHt
  have h1 := len_le_height (m := m) (s := s) ρ
    (nodeOf (stepKind (bwalk C o t) (bwalk C o (t + 1))) (blab m s C o t))
  have h2 := len_blab_le (m := m) (s := s) C o t
  have h3 : height ρ (nodeOf (stepKind (bwalk C o t) (bwalk C o (t + 1))) (blab m s C o t)) ≤
      (blab m s C o t).len + 1 := by
    rw [height_nodeOf]
    unfold htf
    have := len_strip_le (stepKind (bwalk C o t) (bwalk C o (t + 1))) (blab m s C o t)
    split <;> omega
  omega

/-- **The window `kN` after its fixed point.** -/
theorem wN_exact {K kN kW : Nat} (hK : kN < K) (hkW : kW ≠ kN) {m s : Nat} (ρ : Bool) {v : Word}
    {L : Nat} (hL : 2 ≤ L) (hmsL : m + s ≤ L) (hlen : v.length = L + K * quads L)
    (hz : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit v L kN a b c d)
    {C : Cell → Prop} (hbd : ∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) {o : Cell}
    (ho : Topo.BoundaryPoint C o)
    (hW : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit v L kW a b c d ↔ TWk m s C o a b c d)) :
    Agree (InWin L kN) v (winFix K kN (nBody kW m ρ) v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (winFix K kN (nBody kW m ρ) v) L kN a b c d ↔ TN m s ρ C o L a b c d) := by
  refine winFix_exact_nr hK (nBody kW m ρ) hlen hz (TN m s ρ C o L) ?_
  intro w hag a b c d ha hb hc hd
  have hWw := win_of_agree hkW hag hW
  have eh : ∀ t h, t < L → (EdgeHtW kW m ρ w L t h ↔ walkEdgeHt m s ρ C o t = h) :=
    fun t h ht => edgeHtW_iff hL hmsL hWw hbd ho ρ ht
  rw [eval_nBody]
  unfold NRuleW TN
  constructor
  · rintro ⟨rfl, rfl, rfl, hb', t', ht', h, _, h', _, e1, e2, hlt⟩
    refine ⟨rfl, rfl, rfl, by omega, t', ht', ?_⟩
    rw [(eh _ _ (by omega)).mp e1, (eh _ _ ht').mp e2]
    exact hlt
  · rintro ⟨rfl, rfl, rfl, hb', t', ht', hlt⟩
    exact ⟨rfl, rfl, rfl, by omega, t', ht', _, Nat.lt_succ_of_le (walkEdgeHt_le m s ρ C o hb'), _,
      Nat.lt_succ_of_le (walkEdgeHt_le m s ρ C o ht'), (eh _ _ hb').mpr rfl, (eh _ _ ht').mpr rfl,
      hlt⟩

/-- The rule of the window `kE`. -/
def ERuleW (kN : Nat) (w : Word) (L a b c d : Nat) : Prop :=
  a = 0 ∧ c = 0 ∧ d = 0 ∧ ∃ t', t' < b ∧ t' + 1 ≤ L ∧ ¬ WBit w L kN 0 t' 0 0

/-- **The rule of the window `kE`.** -/
def eBody (kN : Nat) : Fm 5 :=
  .and (Fm.eq (.var 3) (.const 0)) (.and (Fm.eq (.var 1) (.const 0))
    (.and (Fm.eq (.var 0) (.const 0)) (.ex (.var 2)
      (.and (.le (.add (.var 0) (.const 1)) (.var 5))
        (notWinF kN (.var 5) (.const 0) (.var 0) (.const 0) (.const 0))))))

theorem eval_eBody (kN : Nat) (w : Word) (L a b c d : Nat) :
    (eBody kN).eval w (env4 a b c d L) ↔ ERuleW kN w L a b c d := by
  simp only [eBody, ERuleW, Fm.eval_and, Fm.eval_eq, Fm.eval_le, Fm.eval_ex, eval_notWinF,
    NumExpr.eval, extend_zero, extend_at_one, extend_at_two, extend_at_three, extend_at_four,
    extend_at_five]

/-- The meaning of the window `kE`. -/
def TE (m s : Nat) (ρ : Bool) (C : Cell → Prop) (o : Cell) (L a b c d : Nat) : Prop :=
  a = 0 ∧ c = 0 ∧ d = 0 ∧ ∃ t', t' < b ∧ IsMaxT m s ρ C o L t'

theorem not_tN_iff {m s : Nat} {ρ : Bool} {C : Cell → Prop} {o : Cell} {L t : Nat} (ht : t < L) :
    ¬ TN m s ρ C o L 0 t 0 0 ↔ IsMaxT m s ρ C o L t := by
  unfold TN IsMaxT
  constructor
  · intro h
    refine ⟨ht, fun t' ht' => ?_⟩
    apply Classical.byContradiction
    intro hlt
    exact h ⟨rfl, rfl, rfl, ht, t', ht', by omega⟩
  · rintro ⟨_, hmx⟩ ⟨_, _, _, _, t', ht', hlt⟩
    have := hmx t' ht'
    omega

/-- **The window `kE` after its fixed point.** -/
theorem wE_exact {K kE kN : Nat} (hK : kE < K) (hkN : kN ≠ kE) {m s : Nat} (ρ : Bool) {v : Word}
    {L : Nat} (hlen : v.length = L + K * quads L)
    (hz : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit v L kE a b c d)
    {C : Cell → Prop} {o : Cell}
    (hN : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
      (WBit v L kN a b c d ↔ TN m s ρ C o L a b c d)) :
    Agree (InWin L kE) v (winFix K kE (eBody kN) v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (winFix K kE (eBody kN) v) L kE a b c d ↔ TE m s ρ C o L a b c d) := by
  refine winFix_exact_nr hK (eBody kN) hlen hz (TE m s ρ C o L) ?_
  intro w hag a b c d ha hb hc hd
  have hNw := win_of_agree hkN hag hN
  rw [eval_eBody]
  unfold ERuleW TE
  constructor
  · rintro ⟨rfl, rfl, rfl, t', ht', htL, hn⟩
    refine ⟨rfl, rfl, rfl, t', ht', ?_⟩
    rw [hNw 0 t' 0 0 (by omega) (by omega) (by omega) (by omega)] at hn
    exact (not_tN_iff (by omega)).mp hn
  · rintro ⟨rfl, rfl, rfl, t', ht', hmx⟩
    refine ⟨rfl, rfl, rfl, t', ht', hmx.1, ?_⟩
    rw [hNw 0 t' 0 0 (by omega) (by omega) (by omega) (by omega)]
    exact (not_tN_iff hmx.1).mpr hmx

/-- **The chosen time is the time below `L` in neither window.** -/
theorem chosen_iff {m s : Nat} {ρ : Bool} {C : Cell → Prop} {o : Cell} {L t : Nat} (ht : t < L) :
    IsChosenT m s ρ C o L t ↔ ¬ TN m s ρ C o L 0 t 0 0 ∧ ¬ TE m s ρ C o L 0 t 0 0 := by
  rw [not_tN_iff ht]
  unfold IsChosenT TE
  constructor
  · rintro ⟨hmx, hfirst⟩
    exact ⟨hmx, fun ⟨_, _, _, t', ht', h'⟩ => hfirst t' ht' h'⟩
  · rintro ⟨hmx, hn⟩
    exact ⟨hmx, fun t' ht' h' => hn ⟨rfl, rfl, rfl, t', ht', h'⟩⟩

end Tiling.Rect2
