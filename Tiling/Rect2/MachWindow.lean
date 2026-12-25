module

public import Tiling.Rect2.MachStage
import Lean.Elab.Tactic.Omega

/-!
# Words with a fixed layout: a data part and windows for relations

Machines that remove cells round after round keep their state in a word of a fixed length: a
*data part* of length `L` (the cells at the positions `2 pair x y`, flags at odd positions),
followed by `K` *windows*, each a bitmap of the quadruples of numbers at most `L`
(`wpos L k a b c d`). A round computes the windows one after the other and then writes the new
data part, with empty windows; every step keeps the length of the word, so that rounds can be
iterated a polynomial number of times (`polyTime_iter`).

* `winFix K k body`: the inflationary fixed point of a rule that only sets bits of the window
  `k` (`winRule`). The word outside the window does not change, so the rule may test the data
  part and earlier windows for `0`: stratified negation. The window is exactly a given set of
  quadruples if the rule is sound and complete for it (`winFix_exact`).
* `resetW K ψ`: one round that writes the data part by the formula `ψ` and clears the windows
  (`resetW_bit`).
* `initW K M u`: the input, its cells copied to a data part of length `M |u|` (`cleanW`),
  followed by empty windows.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## The layout -/

/-- The numeric expression of the size `K quads L` of `K` windows behind a data part of
length `L`. -/
def winM (K : Nat) : NumExpr 1 := .mul (.const K) (quadsE (.var 0))

theorem monoSize_winM (K : Nat) : MonoSize (winM K) :=
  fun a b h => Nat.mul_le_mul_left K (quads_mono a b h)

theorem eval_winM (K L : Nat) : (winM K).eval (fun _ => L) = K * quads L := rfl

/-- The position of the quadruple `(a, b, c, d)` in the window `k`. -/
def wpos (L k a b c d : Nat) : Nat := L + k * quads L + idx4 (L + 1) a b c d

/-- The numeric expression of `wpos`. -/
def wposE {p : Nat} (k : Nat) (L a b c d : NumExpr p) : NumExpr p :=
  .add (.add L (.mul (.const k) (quadsE L))) (idx4E (.add L (.const 1)) a b c d)

@[simp] theorem eval_wposE {p : Nat} (k : Nat) (L a b c d : NumExpr p) (env : Env p) :
    (wposE k L a b c d).eval env =
      wpos (L.eval env) k (a.eval env) (b.eval env) (c.eval env) (d.eval env) := rfl

/-- The positions of the window `k`. -/
def InWin (L k j : Nat) : Prop := L + k * quads L ≤ j ∧ j < L + (k + 1) * quads L

theorem inWin_wpos {L k a b c d : Nat} (ha : a ≤ L) (hb : b ≤ L) (hc : c ≤ L) (hd : d ≤ L) :
    InWin L k (wpos L k a b c d) := by
  have := idx4_lt (W := L + 1) (a := a) (b := b) (c := c) (d := d) (by omega) (by omega)
    (by omega) (by omega)
  unfold InWin wpos
  rw [Nat.add_mul, Nat.one_mul]
  unfold quads
  omega

theorem wpos_inj {L k a b c d a' b' c' d' : Nat} (hb : b ≤ L) (hc : c ≤ L) (hd : d ≤ L)
    (hb' : b' ≤ L) (hc' : c' ≤ L) (hd' : d' ≤ L) (h : wpos L k a b c d = wpos L k a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  unfold wpos at h
  exact idx4_inj (W := L + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)

theorem inWin_ne {L k k' j : Nat} (h : InWin L k j) (hk : k' ≠ k) : ¬ InWin L k' j := by
  intro h'
  unfold InWin at h h'
  rcases Nat.lt_or_gt_of_ne hk with hlt | hlt
  · have : (k' + 1) * quads L ≤ k * quads L := Nat.mul_le_mul_right _ hlt
    omega
  · have : (k + 1) * quads L ≤ k' * quads L := Nat.mul_le_mul_right _ hlt
    omega

theorem not_inWin_of_lt {L k j : Nat} (h : j < L) : ¬ InWin L k j := by
  unfold InWin; omega

/-- The bit of the quadruple `(a, b, c, d)` in the window `k` is a one. -/
def WBit (w : Word) (L k a b c d : Nat) : Prop := w[wpos L k a b c d]? = some true

section formulas

variable {p : Nat}

/-- The formula of `WBit`. -/
def winF (k : Nat) (L a b c d : NumExpr p) : Fm p := Fm.one (wposE k L a b c d)

/-- The formula of `¬ WBit`. -/
def notWinF (k : Nat) (L a b c d : NumExpr p) : Fm p := Fm.notOne (wposE k L a b c d)

@[simp] theorem eval_winF (w : Word) (k : Nat) (L a b c d : NumExpr p) (env : Env p) :
    (winF k L a b c d).eval w env ↔
      WBit w (L.eval env) k (a.eval env) (b.eval env) (c.eval env) (d.eval env) := by
  simp only [winF, Fm.eval_one, eval_wposE]; rfl

@[simp] theorem eval_notWinF (w : Word) (k : Nat) (L a b c d : NumExpr p) (env : Env p) :
    (notWinF k L a b c d).eval w env ↔
      ¬ WBit w (L.eval env) k (a.eval env) (b.eval env) (c.eval env) (d.eval env) := by
  simp only [notWinF, Fm.eval_notOne, eval_wposE]; rfl

end formulas

/-! ## Words that agree outside a set of positions -/

/-- The word `w` has the length of `v` and agrees with it outside the positions `P`. -/
def Agree (P : Nat → Prop) (v w : Word) : Prop := w.length = v.length ∧ ∀ j, ¬ P j → w[j]? = v[j]?

theorem Agree.refl (P : Nat → Prop) (v : Word) : Agree P v v := ⟨rfl, fun _ _ => rfl⟩

theorem Agree.trans {P P' : Nat → Prop} {u v w : Word} (h : Agree P u v) (h' : Agree P' v w) :
    Agree (fun j => P j ∨ P' j) u w :=
  ⟨h'.1.trans h.1, fun j hj => (h'.2 j (fun h1 => hj (Or.inr h1))).trans
    (h.2 j (fun h1 => hj (Or.inl h1)))⟩

theorem Agree.mono {P P' : Nat → Prop} {v w : Word} (h : Agree P v w) (hP : ∀ j, P j → P' j) :
    Agree P' v w := ⟨h.1, fun j hj => h.2 j (fun h1 => hj (hP j h1))⟩

theorem Agree.wbit {L k : Nat} {P : Nat → Prop} {v w : Word} (h : Agree P v w) {a b c d : Nat}
    (hP : ¬ P (wpos L k a b c d)) : WBit w L k a b c d ↔ WBit v L k a b c d := by
  unfold WBit
  rw [h.2 _ hP]

theorem Agree.inSW {L : Nat} {P : Nat → Prop} {v w : Word} (h : Agree P v w)
    (hP : ∀ j, j < L → ¬ P j) (x y : Nat) : InSW w L x y ↔ InSW v L x y := by
  unfold InSW
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by rw [← h.2 _ (hP _ h3)]; exact h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by rw [h.2 _ (hP _ h3)]; exact h4⟩

theorem Agree.getElem {P : Nat → Prop} {v w : Word} (h : Agree P v w) {j : Nat} (hj : ¬ P j) :
    w[j]? = v[j]? := h.2 j hj

/-! ## The rule of a window -/

/-- The environment of a rule for quadruples. -/
abbrev env4 (a b c d L : Nat) : Env 5 := extend d (extend c (extend b (extend a (fun _ => L))))

/-- The variables of the rule of a window inside the rule of the word. -/
def winRen : Fin 5 → Fin 7 := fun i => ⟨i.val, by omega⟩

theorem extend_winRen (a b c d L j len : Nat) :
    (fun i => extend d (extend c (extend b (extend a (extend L (extend j (fun _ => len))))))
      (winRen i)) = env4 a b c d L := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl

/-- **The rule of the window `k`**: the position is the position in the window `k` of a
quadruple of numbers at most `L` that satisfies `body`, a formula in the variables `d`, `c`,
`b`, `a` and `L`. -/
def winRule (K k : Nat) (body : Fm 5) : Fm 2 :=
  Fm.exLen (winM K) (.var 1)
    (Fm.ex4 (.add (.var 0) (.const 1))
      (.and (Fm.eq (.var 5) (wposE k (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))
        (body.rename winRen)))

theorem eval_winRule (K k : Nat) (body : Fm 5) (w : Word) (L j : Nat)
    (hlen : w.length = L + K * quads L) :
    (winRule K k body).eval w (extend j (fun _ => w.length)) ↔
      ∃ a b c d, a ≤ L ∧ b ≤ L ∧ c ≤ L ∧ d ≤ L ∧ j = wpos L k a b c d ∧
        body.eval w (env4 a b c d L) := by
  unfold winRule
  rw [Fm.eval_exLen (monoSize_winM K) _ _ _ _ (by simp only [NumExpr.eval, extend_at_one]; exact hlen)]
  simp only [Fm.eval_ex4, Fm.eval_and, Fm.eval_eq, eval_wposE, Fm.eval_rename, extend_winRen,
    NumExpr.eval, extend_zero, extend_at_one, extend_at_two, extend_at_three, extend_at_four,
    extend_at_five]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, hj, hbody⟩
    exact ⟨a, b, c, d, by omega, by omega, by omega, by omega, hj, hbody⟩
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, hj, hbody⟩
    exact ⟨a, by omega, b, by omega, c, by omega, d, by omega, hj, hbody⟩

/-- **The fixed point of the rule of the window `k`.** -/
def winFix (K k : Nat) (body : Fm 5) (w : Word) : Word := growFix (winRule K k body) w

theorem polyTime_winFix (K k : Nat) (body : Fm 5) : PolyTime (winFix K k body) :=
  polyTime_growFix _

/-- **The window of a fixed point is exact.** Let the window `k` of `v` be empty. If the rule
is sound for the set `T` of quadruples (on every word that agrees with `v` outside the window
and whose window lies in `T`, the rule holds only for quadruples of `T`) and complete for `T`
(every such word that is closed under the rule contains `T`), then the fixed point agrees with
`v` outside the window and its window is exactly `T`. -/
theorem winFix_exact {K k L : Nat} (hk : k < K) (body : Fm 5) {v : Word}
    (hlen : v.length = L + K * quads L)
    (hzero : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit v L k a b c d)
    (T : Nat → Nat → Nat → Nat → Prop)
    (hsound : ∀ w, Agree (InWin L k) v w →
      (∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → WBit w L k a b c d → T a b c d) →
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → body.eval w (env4 a b c d L) → T a b c d)
    (hcomplete : ∀ w, Agree (InWin L k) v w →
      (∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → body.eval w (env4 a b c d L) →
        WBit w L k a b c d) →
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → T a b c d → WBit w L k a b c d) :
    Agree (InWin L k) v (winFix K k body v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (winFix K k body v) L k a b c d ↔ T a b c d) := by
  have hwin : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → wpos L k a b c d < v.length := by
    intro a b c d ha hb hc hd
    have h1 := (inWin_wpos (k := k) ha hb hc hd).2
    have h2 : (k + 1) * quads L ≤ K * quads L := Nat.mul_le_mul_right _ hk
    omega
  have inv : Agree (InWin L k) v (winFix K k body v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → WBit (winFix K k body v) L k a b c d →
        T a b c d := by
    apply growFix_induction (φ := winRule K k body) (fun w => Agree (InWin L k) v w ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → WBit w L k a b c d → T a b c d)
    · exact ⟨Agree.refl _ v, fun a b c d ha hb hc hd h => absurd h (hzero a b c d ha hb hc hd)⟩
    · rintro w ⟨hag, hT⟩
      have hwl : w.length = L + K * quads L := hag.1.trans hlen
      refine ⟨⟨(length_grow _ w).trans hag.1, fun j hj => ?_⟩, fun a b c d ha hb hc hd h => ?_⟩
      · rw [← hag.2 j hj]
        apply getElem?_eq_of_true_iff (length_grow _ w)
        rw [grow_eq_true]
        constructor
        · rintro (h | ⟨_, h⟩)
          · exact h
          · rw [eval_winRule K k body w L j hwl] at h
            obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl, _⟩ := h
            exact absurd (inWin_wpos ha hb hc hd) hj
        · exact Or.inl
      · unfold WBit at h
        rcases (grow_eq_true _ w _).mp h with h | ⟨_, h⟩
        · exact hT a b c d ha hb hc hd h
        · rw [eval_winRule K k body w L _ hwl] at h
          obtain ⟨a', b', c', d', ha', hb', hc', hd', he, hbody⟩ := h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := wpos_inj hb hc hd hb' hc' hd' he
          exact hsound w hag hT a b c d ha hb hc hd hbody
  refine ⟨inv.1, fun a b c d ha hb hc hd => ⟨inv.2 a b c d ha hb hc hd, ?_⟩⟩
  apply hcomplete _ inv.1 _ a b c d ha hb hc hd
  intro a b c d ha hb hc hd hbody
  apply growFix_closed _ v (hwin a b c d ha hb hc hd)
  have e : v.length = (growFix (winRule K k body) v).length := (length_growFix _ v).symm
  rw [e, eval_winRule K k body _ L _ ((length_growFix _ v).trans hlen)]
  exact ⟨a, b, c, d, ha, hb, hc, hd, rfl, hbody⟩

/-! ## Writing the data part -/

/-- The variables of the formula of the data part inside the reset rule: the position and the
length of the data part. -/
def resetRen : Fin 2 → Fin 3 := fun i => if i.val = 0 then 1 else 0

theorem extend_resetRen (j L len : Nat) :
    (fun i => extend L (extend j (fun _ => len)) (resetRen i)) = extend j (fun _ => L) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- The rule of the reset: the position lies in the data part and `ψ` holds, a formula in the
variables `j` (the position) and `L` (the length of the data part). -/
def resetRule (K : Nat) (ψ : Fm 2) : Fm 2 :=
  Fm.exLen (winM K) (.var 1) (.and (Fm.lt (.var 1) (.var 0)) (ψ.rename resetRen))

/-- **The reset**: the data part written by `ψ`, followed by empty windows. -/
def resetW (K : Nat) (ψ : Fm 2) (w : Word) : Word := parStep (.var 0) (resetRule K ψ) w

theorem polyTime_resetW (K : Nat) (ψ : Fm 2) : PolyTime (resetW K ψ) := polyTime_parStep _ _

@[simp] theorem length_resetW (K : Nat) (ψ : Fm 2) (w : Word) :
    (resetW K ψ w).length = w.length := by
  simp [resetW, NumExpr.eval]

theorem resetW_bit (K : Nat) (ψ : Fm 2) {w : Word} {L : Nat} (hlen : w.length = L + K * quads L)
    (j : Nat) : (resetW K ψ w)[j]? = some true ↔ j < L ∧ ψ.eval w (extend j (fun _ => L)) := by
  unfold resetW
  rw [parStep_eq_true]
  unfold resetRule
  simp only [NumExpr.eval]
  rw [Fm.eval_exLen (monoSize_winM K) _ _ _ _ (by simp only [NumExpr.eval, extend_at_one]; exact hlen)]
  simp only [Fm.eval_and, Fm.eval_lt, Fm.eval_rename, extend_resetRen, NumExpr.eval, extend_zero,
    extend_at_one]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, h2⟩

/-! ## Laid words -/

/-- The word has a data part of length `L` and `K` empty windows. -/
def Laid (K L : Nat) (w : Word) : Prop :=
  w.length = L + K * quads L ∧ ∀ j, L ≤ j → w[j]? ≠ some true

theorem Laid.zero {K L : Nat} {w : Word} (h : Laid K L w) {k a b c d : Nat} :
    ¬ WBit w L k a b c d := h.2 _ (by unfold wpos; omega)

/-- The reset of a word of the layout is laid out. -/
theorem laid_resetW (K : Nat) (ψ : Fm 2) {w : Word} {L : Nat}
    (hlen : w.length = L + K * quads L) : Laid K L (resetW K ψ w) :=
  ⟨by rw [length_resetW]; exact hlen, fun j hj h => by
    have := ((resetW_bit K ψ hlen j).mp h).1
    omega⟩

/-- The cells of the data part. -/
def dataCells (w : Word) (L : Nat) : Cell → Prop := wordCells (w.take L)

theorem inSW_data {w : Word} {L : Nat} (h : L ≤ w.length) (x y : Nat) :
    InSW w L x y ↔ dataCells w L ((x : Int), (y : Int)) := by
  have hext : Extends (w.take L) w := fun p hp => by
    rw [List.getElem?_take]
    simp only [List.length_take] at hp
    rw [ite_eq_left (by omega)]
  have hl : (w.take L).length = L := by rw [List.length_take]; omega
  unfold dataCells
  have := hext.inSW x y
  rw [hl] at this
  rw [this, wordCells_natCast]

/-! ## The initial word -/

/-- The bit at the position `j` of the data part: an even position of a one of the input. -/
def cleanF : Fm 2 := .ex (.add (.var 0) (.const 1)) (.and (Fm.eq (.var 1)
  (.mul (.const 2) (.var 0))) (Fm.one (.var 1)))

/-- The data part of length `M |u|`: the bits of `u` at even positions. -/
def cleanW (M : NumExpr 1) (u : Word) : Word := parStep M cleanF u

theorem cleanW_bit (M : NumExpr 1) (u : Word) (j : Nat) :
    (cleanW M u)[j]? = some true ↔
      j < M.eval (fun _ => u.length) ∧ (∃ h, j = 2 * h) ∧ u[j]? = some true := by
  unfold cleanW
  rw [parStep_eq_true]
  simp only [cleanF, Fm.eval_ex, Fm.eval_and, Fm.eval_eq, Fm.eval_one, NumExpr.eval, extend_zero,
    extend_at_one]
  constructor
  · rintro ⟨h1, h, _, h2, h3⟩; exact ⟨h1, ⟨h, h2⟩, h3⟩
  · rintro ⟨h1, ⟨h, h2⟩, h3⟩; exact ⟨h1, h, by omega, h2, h3⟩

/-- **The initial word**: the data part of length `M |u|` followed by `K` empty windows. -/
def initW (K : Nat) (M : NumExpr 1) (u : Word) : Word := pad (winM K) (cleanW M u)

theorem polyTime_initW (K : Nat) (M : NumExpr 1) : PolyTime (initW K M) := by
  have h : PolyTime (fun u => pad (winM K) (cleanW M u)) :=
    polyTime_comp (polyTime_pad _) (polyTime_parStep M cleanF)
  exact h

theorem laid_initW (K : Nat) (M : NumExpr 1) (u : Word) :
    Laid K (M.eval (fun _ => u.length)) (initW K M u) := by
  have hl : (cleanW M u).length = M.eval (fun _ => u.length) := by
    unfold cleanW; rw [length_parStep]
  refine ⟨by unfold initW; rw [length_pad, hl]; rfl, fun j hj h => ?_⟩
  unfold initW at h
  rw [pad_eq_true] at h
  have := (List.getElem?_eq_some_iff.mp h).1
  omega

/-- The cells of the initial word are the cells of the input, if `|u| ≤ M |u|`. -/
theorem dataCells_initW (K : Nat) (M : NumExpr 1) (u : Word)
    (hM : u.length ≤ M.eval (fun _ => u.length)) :
    dataCells (initW K M u) (M.eval (fun _ => u.length)) = wordCells u := by
  have hlaid := laid_initW K M u
  funext c
  apply propext
  by_cases hc : 1 ≤ c.1 ∧ 1 ≤ c.2
  · obtain ⟨x, y, rfl⟩ : ∃ x y : Nat, c = ((x : Int), (y : Int)) :=
      ⟨c.1.toNat, c.2.toNat, Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩
    rw [← inSW_data (by rw [hlaid.1]; omega), ← inSW_self]
    unfold InSW initW
    rw [pad_eq_true, cleanW_bit]
    constructor
    · rintro ⟨h1, h2, h3, _, _, h4⟩
      exact ⟨h1, h2, (List.getElem?_eq_some_iff.mp h4).1, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, by omega, by omega, ⟨_, rfl⟩, h4⟩
  · constructor
    · intro h; exact absurd (by have := wordCells_bound _ c h; omega) hc
    · intro h; exact absurd (by have := wordCells_bound _ c h; omega) hc

/-- The flag at the position `1` of the initial word is not set. -/
theorem initW_flag (K : Nat) (M : NumExpr 1) (u : Word) : (initW K M u)[1]? ≠ some true := by
  intro h
  unfold initW at h
  rw [pad_eq_true, cleanW_bit] at h
  obtain ⟨_, ⟨k, hk⟩, _⟩ := h
  omega

/-- **Iterating a round that keeps the length** on the initial word, a number of times given by a
numeric expression in the length of the input, is computed in polynomial time. -/
theorem polyTime_iter_initW (K : Nat) (M R : NumExpr 1) {g : Word → Word} (hg : PolyTime g)
    (hglen : ∀ w, (g w).length = w.length) :
    PolyTime (fun u => iter g (R.eval (fun _ => u.length)) (initW K M u)) := by
  have hlen : ∀ u, (initW K M u).length = (.add M (.mul (.const K) (quadsE M)) : NumExpr 1).eval
      (fun _ => u.length) := by
    intro u
    rw [(laid_initW K M u).1]
    rfl
  exact polyTime_iter _ g (polyTime_initW K M) hg R _
    (polynomialBound_numExpr (.add M (.mul (.const K) (quadsE M))))
    (fun u i _ => by rw [iter_length hglen, hlen u]; exact Nat.le_refl _)

end Tiling.Rect2
