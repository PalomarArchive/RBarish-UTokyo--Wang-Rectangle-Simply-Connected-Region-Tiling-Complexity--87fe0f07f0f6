module

public import Tiling.Rect2.MachGMis
import Lean.Elab.Tactic.Omega

/-!
# Reading windows inside rules, divisibility formulas, and recursive windows

The rules of the later windows of a round read earlier windows. A read of the quadruple
`(a, b, c, d)` of the window `k` is *guarded*: it holds only if the four numbers are at most `L`
(`WR`), so that a read never reaches a position outside the window. If the window `k` is exactly
a relation `T` (on quadruples of numbers at most `L`), then the guarded reads are the relation
`T` restricted to such quadruples (`wr_eq`): a rule written with guarded reads of words turns
into the same rule written with the relations of the windows.

Divisibility of a difference of two numbers by a constant is a formula with one bounded
quantifier (`dvdF`, `ndvdF`).

A window whose rule reads the window itself positively is the least relation closed under the
rule (`LFP`, `winFix_exact_lfp`). A window computed by a fixed point changes only its own
positions (`winFix_agree`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

@[simp] theorem extend_at_eleven {n : Nat} (a : Nat) (env : Env (n + 11)) :
    extend a env 11 = env 10 := rfl
@[simp] theorem extend_at_twelve {n : Nat} (a : Nat) (env : Env (n + 12)) :
    extend a env 12 = env 11 := rfl
@[simp] theorem extend_at_thirteen {n : Nat} (a : Nat) (env : Env (n + 13)) :
    extend a env 13 = env 12 := rfl
@[simp] theorem extend_at_fourteen {n : Nat} (a : Nat) (env : Env (n + 14)) :
    extend a env 14 = env 13 := rfl

/-- Relations on quadruples of numbers. -/
abbrev Rel4 : Type := Nat → Nat → Nat → Nat → Prop

/-- **A guarded read**: the four numbers are at most `L` and the bit of the quadruple in the
window `k` is set. -/
def WR (w : Word) (L k a b c d : Nat) : Prop :=
  a ≤ L ∧ b ≤ L ∧ c ≤ L ∧ d ≤ L ∧ WBit w L k a b c d

/-- The relation `T` restricted to quadruples of numbers at most `L`. -/
def Bnd (L : Nat) (T : Rel4) (a b c d : Nat) : Prop :=
  a ≤ L ∧ b ≤ L ∧ c ≤ L ∧ d ≤ L ∧ T a b c d

/-- **The guarded reads of an exact window** are the restriction of its relation. -/
theorem wr_eq {w : Word} {L k : Nat} {T : Rel4}
    (h : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit w L k a b c d ↔ T a b c d)) :
    WR w L k = Bnd L T := by
  funext a b c d
  apply propext
  unfold WR Bnd
  constructor
  · rintro ⟨ha, hb, hc, hd, h'⟩; exact ⟨ha, hb, hc, hd, (h a b c d ha hb hc hd).mp h'⟩
  · rintro ⟨ha, hb, hc, hd, h'⟩; exact ⟨ha, hb, hc, hd, (h a b c d ha hb hc hd).mpr h'⟩

theorem bnd_mono {L : Nat} {T T' : Rel4} (h : ∀ a b c d, T a b c d → T' a b c d) :
    ∀ a b c d, Bnd L T a b c d → Bnd L T' a b c d :=
  fun a b c d ⟨ha, hb, hc, hd, h'⟩ => ⟨ha, hb, hc, hd, h a b c d h'⟩

/-- Integer divisibility of the difference `a - b` of two numbers by `q`. -/
def DvdN (q a b : Nat) : Prop := (q : Int) ∣ (a : Int) - (b : Int)

section formulas

variable {n : Nat}

/-- The formula of a guarded read. -/
def rdF (k : Nat) (L a b c d : NumExpr n) : Fm n :=
  .and (.le a L) (.and (.le b L) (.and (.le c L) (.and (.le d L) (winF k L a b c d))))

@[simp] theorem eval_rdF (k : Nat) (w : Word) (L a b c d : NumExpr n) (env : Env n) :
    (rdF k L a b c d).eval w env ↔
      WR w (L.eval env) k (a.eval env) (b.eval env) (c.eval env) (d.eval env) := by
  simp only [rdF, WR, Fm.eval_and, Fm.eval_le, eval_winF]

/-- The formula of the negation of a guarded read. -/
def nrdF (k : Nat) (L a b c d : NumExpr n) : Fm n :=
  .or (Fm.lt L a) (.or (Fm.lt L b) (.or (Fm.lt L c) (.or (Fm.lt L d) (notWinF k L a b c d))))

@[simp] theorem eval_nrdF (k : Nat) (w : Word) (L a b c d : NumExpr n) (env : Env n) :
    (nrdF k L a b c d).eval w env ↔
      ¬ WR w (L.eval env) k (a.eval env) (b.eval env) (c.eval env) (d.eval env) := by
  simp only [nrdF, WR, Fm.eval_or, Fm.eval_lt, eval_notWinF]
  constructor
  · rintro (h | h | h | h | h) ⟨h1, h2, h3, h4, h5⟩
    · omega
    · omega
    · omega
    · omega
    · exact h h5
  · intro h
    by_cases h1 : a.eval env ≤ L.eval env
    · by_cases h2 : b.eval env ≤ L.eval env
      · by_cases h3 : c.eval env ≤ L.eval env
        · by_cases h4 : d.eval env ≤ L.eval env
          · exact Or.inr (Or.inr (Or.inr (Or.inr (fun h5 => h ⟨h1, h2, h3, h4, h5⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
        · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inl (by omega))
    · exact Or.inl (by omega)

/-- The formula of `DvdN q a b`. -/
def dvdF (q : Nat) (a b : NumExpr n) : Fm n :=
  .ex (.add (.add a b) (.const 1))
    (.or (Fm.eq a.lift (.add b.lift (.mul (.var 0) (.const q))))
      (Fm.eq b.lift (.add a.lift (.mul (.var 0) (.const q)))))

theorem dvdN_iff_ex {q a b : Nat} (hq : 0 < q) :
    DvdN q a b ↔ ∃ z, z < a + b + 1 ∧ (a = b + z * q ∨ b = a + z * q) := by
  unfold DvdN
  constructor
  · rintro ⟨t, ht⟩
    by_cases h0 : 0 ≤ t
    · have e : ((t.toNat * q : Nat) : Int) = (a : Int) - (b : Int) := by
        rw [Int.natCast_mul, Int.toNat_of_nonneg h0, Int.mul_comm, ht]
      have hle := Nat.le_mul_of_pos_right t.toNat hq
      refine ⟨t.toNat, ?_, Or.inl ?_⟩
      · generalize t.toNat * q = P at e hle; omega
      · generalize t.toNat * q = P at e hle; omega
    · have e : (((-t).toNat * q : Nat) : Int) = (b : Int) - (a : Int) := by
        rw [Int.natCast_mul, Int.toNat_of_nonneg (by omega), Int.mul_comm, Int.mul_neg, ← ht]
        omega
      have hle := Nat.le_mul_of_pos_right (-t).toNat hq
      refine ⟨(-t).toNat, ?_, Or.inr ?_⟩
      · generalize (-t).toNat * q = P at e hle; omega
      · generalize (-t).toNat * q = P at e hle; omega
  · rintro ⟨z, _, h | h⟩
    · refine ⟨z, ?_⟩
      have e : (q : Int) * (z : Int) = ((z * q : Nat) : Int) := by
        rw [Int.natCast_mul, Int.mul_comm]
      rw [e]
      generalize z * q = P at h ⊢
      omega
    · refine ⟨-(z : Int), ?_⟩
      have e : (q : Int) * (-(z : Int)) = -((z * q : Nat) : Int) := by
        rw [Int.natCast_mul, Int.mul_neg, Int.mul_comm]
      rw [e]
      generalize z * q = P at h ⊢
      omega

@[simp] theorem eval_dvdF {q : Nat} (hq : 0 < q) (w : Word) (a b : NumExpr n) (env : Env n) :
    (dvdF q a b).eval w env ↔ DvdN q (a.eval env) (b.eval env) := by
  rw [dvdN_iff_ex hq]
  simp only [dvdF, Fm.eval_ex, Fm.eval_or, Fm.eval_eq, NumExpr.eval, NumExpr.eval_lift,
    extend_zero]

/-- The formula of `¬ DvdN q a b`. -/
def ndvdF (q : Nat) (a b : NumExpr n) : Fm n :=
  .ex (.const q) (.and (.le (.const 1) (.var 0)) (dvdF q a.lift (.add b.lift (.var 0))))

theorem not_dvdN_iff {q a b : Nat} (hq : 0 < q) :
    ¬ DvdN q a b ↔ ∃ ρ, ρ < q ∧ 1 ≤ ρ ∧ DvdN q a (b + ρ) := by
  unfold DvdN
  constructor
  · intro h
    have hq' : (0 : Int) < q := by omega
    have h1 := Int.emod_nonneg ((a : Int) - b) (by omega : (q : Int) ≠ 0)
    have h2 := Int.emod_lt_of_pos ((a : Int) - b) hq'
    have h3 : ((a : Int) - b) % q ≠ 0 := fun h0 => h (Int.dvd_of_emod_eq_zero h0)
    refine ⟨(((a : Int) - b) % q).toNat, by omega, by omega, ?_⟩
    have e := Int.emod_def ((a : Int) - b) q
    refine ⟨((a : Int) - b) / q, ?_⟩
    rw [Int.natCast_add, Int.toNat_of_nonneg h1]
    generalize (q : Int) * (((a : Int) - b) / q) = P at e ⊢
    generalize ((a : Int) - b) % q = R at e ⊢
    omega
  · rintro ⟨ρ, hρ, hρ1, hd⟩ hd'
    have := Int.dvd_sub hd' hd
    rw [show (a : Int) - b - ((a : Int) - ((b + ρ : Nat) : Int)) = (ρ : Int) by
      rw [Int.natCast_add]; omega] at this
    have := Int.le_of_dvd (by omega) this
    omega

@[simp] theorem eval_ndvdF {q : Nat} (hq : 0 < q) (w : Word) (a b : NumExpr n) (env : Env n) :
    (ndvdF q a b).eval w env ↔ ¬ DvdN q (a.eval env) (b.eval env) := by
  rw [not_dvdN_iff hq]
  simp only [ndvdF, Fm.eval_ex, Fm.eval_and, Fm.eval_le, eval_dvdF hq, NumExpr.eval,
    NumExpr.eval_lift, extend_zero]

end formulas

/-! ## Windows computed by fixed points -/

/-- **A window fixed point changes only the window.** -/
theorem winFix_agree {K k L : Nat} (body : Fm 5) {v : Word}
    (hlen : v.length = L + K * quads L) : Agree (InWin L k) v (winFix K k body v) := by
  apply growFix_induction (φ := winRule K k body) (fun w => Agree (InWin L k) v w)
  · exact Agree.refl _ v
  · intro w hag
    have hwl : w.length = L + K * quads L := hag.1.trans hlen
    refine ⟨(length_grow _ w).trans hag.1, fun j hj => ?_⟩
    rw [← hag.2 j hj]
    apply getElem?_eq_of_true_iff (length_grow _ w)
    rw [grow_eq_true]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact h
      · rw [eval_winRule K k body w L j hwl] at h
        obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl, _⟩ := h
        exact absurd (inWin_wpos ha hb hc hd) hj
    · exact Or.inl

/-- **The least relation closed under a rule**, on quadruples of numbers at most `L`. The rule
`R` reads the window itself through its argument. -/
def LFP (L : Nat) (R : Rel4 → Rel4) (a b c d : Nat) : Prop :=
  ∀ S : Rel4, (∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → R (Bnd L S) a b c d → S a b c d) →
    S a b c d

/-- A rule is monotone in the relation it reads. -/
def MonoR (R : Rel4 → Rel4) : Prop :=
  ∀ S S' : Rel4, (∀ a b c d, S a b c d → S' a b c d) → ∀ a b c d, R S a b c d → R S' a b c d

/-- The least closed relation is closed. -/
theorem LFP.closed {L : Nat} {R : Rel4 → Rel4} (hR : MonoR R) {a b c d : Nat} (ha : a ≤ L)
    (hb : b ≤ L) (hc : c ≤ L) (hd : d ≤ L) (h : R (Bnd L (LFP L R)) a b c d) :
    LFP L R a b c d := by
  intro S hS
  apply hS a b c d ha hb hc hd
  exact hR _ _ (bnd_mono (fun a b c d h' => h' S hS)) a b c d h

/-- **Induction on the least closed relation.** -/
theorem LFP.induct {L : Nat} {R : Rel4 → Rel4} {S : Rel4}
    (hS : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → R (Bnd L S) a b c d → S a b c d)
    {a b c d : Nat} (h : LFP L R a b c d) : S a b c d := h S hS

/-- **A window whose rule reads the window itself positively is the least closed relation.**
On words that agree with `v` outside the window, the rule of the window is `R` applied to the
guarded reads of the window. -/
theorem winFix_exact_lfp {K k L : Nat} (hk : k < K) (body : Fm 5) {v : Word}
    (hlen : v.length = L + K * quads L)
    (hzero : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit v L k a b c d)
    (R : Rel4 → Rel4) (hR : MonoR R)
    (heval : ∀ w, Agree (InWin L k) v w → ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
      (body.eval w (env4 a b c d L) ↔ R (WR w L k) a b c d)) :
    Agree (InWin L k) v (winFix K k body v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (winFix K k body v) L k a b c d ↔ LFP L R a b c d) := by
  refine winFix_exact hk body hlen hzero (LFP L R) ?_ ?_
  · intro w hag hsub a b c d ha hb hc hd hbody
    have h1 := (heval w hag a b c d ha hb hc hd).mp hbody
    have h2 : R (Bnd L (LFP L R)) a b c d :=
      hR _ _ (fun a b c d ⟨ha, hb, hc, hd, h⟩ => ⟨ha, hb, hc, hd, hsub a b c d ha hb hc hd h⟩)
        a b c d h1
    exact LFP.closed hR ha hb hc hd h2
  · intro w hag hcl a b c d ha hb hc hd hT
    apply hT (fun a b c d => WBit w L k a b c d)
    intro a b c d ha hb hc hd hRS
    exact hcl a b c d ha hb hc hd ((heval w hag a b c d ha hb hc hd).mpr hRS)

/-- Reads of an exact window other than `k` do not change under a fixed point of the window
`k`. -/
theorem wr_keep {L k k' : Nat} (hk : k' ≠ k) {v w : Word} (hag : Agree (InWin L k) v w) :
    WR w L k' = WR v L k' := by
  funext a b c d
  apply propext
  unfold WR
  constructor
  · rintro ⟨ha, hb, hc, hd, h⟩
    exact ⟨ha, hb, hc, hd, (hag.wbit (inWin_ne (inWin_wpos ha hb hc hd) hk.symm)).mp h⟩
  · rintro ⟨ha, hb, hc, hd, h⟩
    exact ⟨ha, hb, hc, hd, (hag.wbit (inWin_ne (inWin_wpos ha hb hc hd) hk.symm)).mpr h⟩

end Tiling.Rect2
