module

public import Tiling.Rect2.FreeProd
import Lean.Elab.Tactic.Omega

/-!
# Products in a free product of two cyclic groups, and the elements `Q_c` and `Z_c`

For the group `⟨H, V | H^p = V^q = 1⟩` (`FP p q`, elements in normal form) this file defines
the right multiplication by a list of syllables (`FP.apL`), the product of two elements
(`FP.mulE`) and the inverse (`FP.invE`), and proves associativity and left cancellation. The
proofs rest on one computation: multiplying the syllables of `k H^a` (or `k V^a`) one after the
other gives the same result as multiplying those of `k` and then `H^a` (`FP.apL_syl_act`).

In the second group `G₂ = ⟨h, v | h^r = v^n = 1⟩` of the general case of tilings by two
rectangles, the *color* of an abscissa `x` is `x` modulo `r`, and

* `Q_c = h^c v h^(-c)`; the right multiplication by `Q_c^e` is `g.qz c e`;
* `Z_c = Q_c^s`; a *positive word* is a list of colors `[c₁, …, c_k]`, read as the product
  `Z_{c₁} ⋯ Z_{c_k}`; `g.zw s u` is `g` multiplied on the right by this product;
* a *word in the `Q_c`* is a list of pairs `(c, e)`, read as `Q_{c₁}^{e₁} ⋯`; `g.qw w` is `g`
  multiplied on the right by this product.

A positive word is *irreducible* if it contains no `n` consecutive equal letters. The main
result, `FP.zw_inj`, says that two irreducible positive words with colors in `[0, r)` that have
the same value are equal, provided `n ≥ 2` and `gcd(n, s) = 1`: grouping equal letters, such a
word is a reduced word `Z_{c₁}^{L₁} ⋯ Z_{c_k}^{L_k}` (consecutive colors distinct,
`0 < L_j < n`), and its expansion `h^{c₁} v^{s L₁} h^{c₂ - c₁} ⋯ v^{s L_k} h^{-c_k}` is in
normal form, so the last block can be read off from the normal form of the value multiplied by
`h^{c_k}`. In other words, the `Z_c` generate a free product of `r` cyclic groups of order `n`.
-/

@[expose] public section

namespace Tiling.Rect2

/-! ### Bezout's identity -/

/-- Bezout's identity for natural numbers. -/
theorem bezout_nat (a b : Nat) : ∃ u v : Int, u * a + v * b = (Nat.gcd a b : Int) := by
  induction a, b using Nat.gcd.induction with
  | H0 n => exact ⟨0, 1, by rw [Nat.gcd_zero_left]; omega⟩
  | H1 m n _ ih =>
    obtain ⟨u, v, h⟩ := ih
    refine ⟨v - u * ((n / m : Nat) : Int), u, ?_⟩
    rw [Nat.gcd_rec m n, ← h]
    have e1 := Nat.mod_add_div n m
    have e2 : ((n % m : Nat) : Int) = (n : Int) - (m : Int) * ((n / m : Nat) : Int) := by
      have := congrArg (fun x : Nat => (x : Int)) e1
      simp only [Int.natCast_add, Int.natCast_mul] at this
      omega
    rw [e2, Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_comm ((n / m : Nat) : Int) (m : Int)]
    omega

/-- If `gcd(a, b) = 1`, then `a` has an inverse modulo `b`. -/
theorem exists_inv_mod {a b : Nat} (h : Nat.Coprime a b) : ∃ u : Int, (b : Int) ∣ a * u - 1 := by
  obtain ⟨u, v, huv⟩ := bezout_nat a b
  rw [show Nat.gcd a b = 1 from h] at huv
  refine ⟨u, -v, ?_⟩
  rw [Int.mul_comm (a : Int) u, Int.mul_neg, Int.mul_comm (b : Int) v]
  omega

/-- If `gcd(a, b) = 1` and `b` divides `a x`, then `b` divides `x`. -/
theorem dvd_of_coprime_mul {a b : Nat} (h : Nat.Coprime a b) {x : Int}
    (hx : (b : Int) ∣ a * x) : (b : Int) ∣ x := by
  obtain ⟨u, v, huv⟩ := bezout_nat a b
  rw [show Nat.gcd a b = 1 from h] at huv
  obtain ⟨c, hc⟩ := hx
  refine ⟨u * c + v * x, ?_⟩
  have e : x = x * (u * a + v * b) := by rw [huv]; omega
  rw [Int.mul_add] at e
  rw [Int.mul_add]
  have e1 : x * (u * (a : Int)) = (b : Int) * (u * c) := by
    rw [Int.mul_comm u (a : Int), ← Int.mul_assoc, Int.mul_comm x (a : Int), hc, Int.mul_assoc,
      Int.mul_comm c u]
  have e2 : x * (v * (b : Int)) = (b : Int) * (v * x) := by
    rw [Int.mul_comm v (b : Int), ← Int.mul_assoc, Int.mul_comm x (b : Int), Int.mul_assoc,
      Int.mul_comm x v]
  omega

namespace FP

variable {p q : Nat}

/-! ### Products -/

/-- The right multiplication by the syllables of a list `(kind, exponent)`, the first element
first. -/
def apL (g : FP p q) (w : List (Bool × Int)) : FP p q :=
  w.foldl (fun acc x => acc.act x.1 x.2) g

theorem apL_nil (g : FP p q) : g.apL [] = g := rfl

theorem apL_cons (g : FP p q) (x : Bool × Int) (w : List (Bool × Int)) :
    g.apL (x :: w) = (g.act x.1 x.2).apL w := rfl

theorem apL_append (g : FP p q) (w w' : List (Bool × Int)) :
    g.apL (w ++ w') = (g.apL w).apL w' := List.foldl_append

/-- The syllables of an element with integer exponents, the first syllable first. -/
def syl (g : FP p q) : List (Bool × Int) := g.word.reverse.map (fun x => (x.1, (x.2 : Int)))

/-- The product `g k`. -/
def mulE (g k : FP p q) : FP p q := g.apL k.syl

/-- The inverse syllables of a list, in reverse order. -/
def winv (w : List (Bool × Int)) : List (Bool × Int) := (w.map (fun x => (x.1, -x.2))).reverse

/-- The inverse of an element. -/
def invE (g : FP p q) : FP p q := one.apL (winv g.syl)

/-- Multiplication by a power of a generator of period `0` does nothing. -/
theorem act_of_per_zero (g : FP p q) (k : Bool) (a : Int) (h : per p q k = 0) :
    g.act k a = g := by
  apply ext'
  show actW p q k a g.word = g.word
  have h0 : ∀ x : Int, rexp (per p q k) x = 0 := fun x => by rw [h]; exact ite_eq_left rfl
  obtain ⟨w, hw⟩ := g
  cases w with
  | nil => exact ite_eq_right (by rw [h0]; exact Nat.lt_irrefl 0)
  | cons x w =>
    have hx : x.1 ≠ k := by
      intro e
      have := hw.2.1
      rw [e, h] at this
      omega
    rw [actW_cons, ite_eq_right hx, ite_eq_right (by rw [h0]; exact Nat.lt_irrefl 0)]

theorem act_rexp (g : FP p q) (k : Bool) (a : Int) :
    g.act k (rexp (per p q k) a) = g.act k a := by
  by_cases h : per p q k = 0
  · rw [act_of_per_zero g k _ h, act_of_per_zero g k _ h]
  · apply act_congr
    rw [rexp_cast (by omega), Int.emod_emod]

theorem apL_syl_act_of_not_ends (g k : FP p q) (b : Bool) (c : Int) (h : ¬ k.ends b) :
    g.apL (k.act b c).syl = (g.apL k.syl).act b c := by
  have hw : (k.act b c).word =
      if 0 < rexp (per p q b) c then (b, rexp (per p q b) c) :: k.word else k.word :=
    actW_ne b c ((not_ends_iff k b).mp h)
  unfold syl
  rw [hw]
  by_cases h0 : 0 < rexp (per p q b) c
  · rw [ite_eq_left h0, List.reverse_cons, List.map_append, apL_append]
    exact act_rexp _ b c
  · rw [ite_eq_right h0, ← act_rexp _ b c, show rexp (per p q b) c = 0 by omega]
    exact (act_zero _ b).symm

/-- Multiplying the syllables of `k X^a` gives the same as multiplying those of `k`, then
`X^a`. -/
theorem apL_syl_act (g k : FP p q) (b : Bool) (a : Int) :
    g.apL (k.act b a).syl = (g.apL k.syl).act b a := by
  by_cases hk : k.ends b
  · obtain ⟨k', e, h1, _, _, h4, _⟩ := exists_of_ends k hk
    rw [← h4, act_add, apL_syl_act_of_not_ends g k' b _ h1, apL_syl_act_of_not_ends g k' b _ h1,
      act_add]
  · exact apL_syl_act_of_not_ends g k b a hk

theorem mulE_act (g k : FP p q) (b : Bool) (a : Int) :
    g.mulE (k.act b a) = (g.mulE k).act b a := apL_syl_act g k b a

theorem mulE_one (g : FP p q) : g.mulE one = g := rfl

theorem one_mulE (k : FP p q) : one.mulE k = k := by
  obtain ⟨w, hw⟩ := k
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hw' : Red p q w := hw.2.2.2
    have e : (⟨x :: w, hw⟩ : FP p q) = (⟨w, hw'⟩ : FP p q).act x.1 x.2 := by
      apply ext'
      show x :: w = actW p q x.1 x.2 w
      rw [actW_ne x.1 _ hw.2.2.1, rexp_natCast hw.2.1, ite_eq_left hw.1]
    rw [e, mulE_act, ih hw']

theorem apL_mulE (g k : FP p q) (w : List (Bool × Int)) :
    (g.mulE k).apL w = g.mulE (k.apL w) := by
  induction w generalizing k with
  | nil => rfl
  | cons x w ih => rw [apL_cons, apL_cons, ← mulE_act, ih]

/-- Right multiplication by a list of syllables is multiplication by its value. -/
theorem apL_eq_mulE (g : FP p q) (w : List (Bool × Int)) : g.apL w = g.mulE (one.apL w) := by
  rw [← apL_mulE, mulE_one]

theorem mulE_assoc (a b c : FP p q) : (a.mulE b).mulE c = a.mulE (b.mulE c) :=
  apL_mulE a b c.syl

theorem apL_winv (g : FP p q) (w : List (Bool × Int)) : (g.apL w).apL (winv w) = g := by
  induction w generalizing g with
  | nil => rfl
  | cons x w ih =>
    have e : winv (x :: w) = winv w ++ [(x.1, -x.2)] := by
      unfold winv; rw [List.map_cons, List.reverse_cons]
    rw [e, apL_append, apL_cons g x w, ih]
    show (g.act x.1 x.2).act x.1 (-x.2) = g
    rw [act_add, Int.add_right_neg, act_zero]

theorem winv_winv (w : List (Bool × Int)) : winv (winv w) = w := by
  unfold winv
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  conv => rhs; rw [← List.map_id w]
  apply List.map_congr_left
  intro x _
  show (x.1, -(-x.2)) = x
  rw [Int.neg_neg]

theorem invE_mulE (g : FP p q) : g.invE.mulE g = one := by
  unfold invE mulE
  have := apL_winv (one : FP p q) (winv g.syl)
  rw [winv_winv] at this
  exact this

/-- Left cancellation. -/
theorem mulE_left_cancel {g a b : FP p q} (h : g.mulE a = g.mulE b) : a = b := by
  rw [← one_mulE a, ← one_mulE b, ← invE_mulE g, mulE_assoc, mulE_assoc, h]

/-- If two lists of syllables give the same product from one element, they give the same
product from every element. -/
theorem apL_congr {g : FP p q} {w w' : List (Bool × Int)} (h : g.apL w = g.apL w')
    (g' : FP p q) : g'.apL w = g'.apL w' := by
  rw [apL_eq_mulE g, apL_eq_mulE g] at h
  rw [apL_eq_mulE g', apL_eq_mulE g', mulE_left_cancel h]

/-! ### The elements `Q_c` and `Z_c` -/

/-- `g Q_c^e`, where `Q_c = h^c v h^(-c)`. -/
def qz (g : FP p q) (c e : Int) : FP p q := ((g.hz c).vz e).hz (-c)

theorem qz_eq_apL (g : FP p q) (c e : Int) : g.qz c e = g.apL [(true, c), (false, e), (true, -c)] :=
  rfl

theorem qz_zero (g : FP p q) (c : Int) : g.qz c 0 = g := by
  unfold qz
  rw [vz_zero, hz_add, Int.add_right_neg, hz_zero]

theorem qz_add (g : FP p q) (c e e' : Int) : (g.qz c e).qz c e' = g.qz c (e + e') := by
  unfold qz
  rw [hz_add, Int.add_left_neg, hz_zero, vz_add]

theorem qz_neg (g : FP p q) (c e : Int) : (g.qz c e).qz c (-e) = g := by
  rw [qz_add, Int.add_right_neg, qz_zero]

/-- `Q_c` depends only on the color of `c`. -/
theorem qz_congr_c (g : FP p q) {c c' : Int} (h : c % (p : Int) = c' % (p : Int)) (e : Int) :
    g.qz c e = g.qz c' e := by
  unfold qz hz
  rw [act_congr g true (a := c) (b := c') h]
  apply act_congr
  show -c % (p : Int) = -c' % (p : Int)
  have h1 : (p : Int) ∣ c - c' :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  rw [show -c - -c' = -(c - c') by omega]
  exact Int.dvd_neg.mpr h1

theorem qz_congr_e (g : FP p q) (c : Int) {e e' : Int} (h : e % (q : Int) = e' % (q : Int)) :
    g.qz c e = g.qz c e' := by
  unfold qz vz
  rw [act_congr _ false (a := e) (b := e') h]

theorem qz_of_dvd (g : FP p q) (c : Int) {e : Int} (h : (q : Int) ∣ e) : g.qz c e = g := by
  rw [qz_congr_e g c (e' := 0) (by rw [Int.emod_eq_zero_of_dvd h, Int.zero_emod]), qz_zero]

/-- `g Q_{c₁}^{e₁} ⋯ Q_{c_k}^{e_k}` for the word `[(c₁, e₁), …, (c_k, e_k)]`. -/
def qw (g : FP p q) (w : List (Int × Int)) : FP p q := w.foldl (fun acc x => acc.qz x.1 x.2) g

/-- `g Z_{c₁} ⋯ Z_{c_k}` for the positive word `[c₁, …, c_k]`, where `Z_c = Q_c^s`. -/
def zw (g : FP p q) (s : Nat) (u : List Int) : FP p q := u.foldl (fun acc c => acc.qz c s) g

theorem qw_nil (g : FP p q) : g.qw [] = g := rfl

theorem qw_cons (g : FP p q) (x : Int × Int) (w : List (Int × Int)) :
    g.qw (x :: w) = (g.qz x.1 x.2).qw w := rfl

theorem qw_append (g : FP p q) (w w' : List (Int × Int)) : g.qw (w ++ w') = (g.qw w).qw w' :=
  List.foldl_append

theorem qw_singleton (g : FP p q) (x : Int × Int) : g.qw [x] = g.qz x.1 x.2 := rfl

theorem zw_nil (g : FP p q) (s : Nat) : g.zw s [] = g := rfl

theorem zw_cons (g : FP p q) (s : Nat) (c : Int) (u : List Int) :
    g.zw s (c :: u) = (g.qz c s).zw s u := rfl

theorem zw_append (g : FP p q) (s : Nat) (u u' : List Int) :
    g.zw s (u ++ u') = (g.zw s u).zw s u' := List.foldl_append

theorem zw_eq_qw (g : FP p q) (s : Nat) (u : List Int) :
    g.zw s u = g.qw (u.map (·, (s : Int))) := by
  induction u generalizing g with
  | nil => rfl
  | cons c u ih => rw [zw_cons, List.map_cons, qw_cons, ih]

theorem zw_replicate (g : FP p q) (s L : Nat) (c : Int) :
    g.zw s (List.replicate L c) = g.qz c ((s : Int) * L) := by
  induction L generalizing g with
  | zero => rw [List.replicate_zero, zw_nil, Int.natCast_zero, Int.mul_zero, qz_zero]
  | succ L ih =>
    rw [List.replicate_succ, zw_cons, ih, qz_add]
    congr 1
    rw [Int.natCast_add, Int.mul_add, Int.natCast_one, Int.mul_one, Int.add_comm]

/-- The syllables of a word in the `Q_c`. -/
def qsyl (w : List (Int × Int)) : List (Bool × Int) :=
  w.flatMap (fun x => [(true, x.1), (false, x.2), (true, -x.1)])

theorem qw_eq_apL (g : FP p q) (w : List (Int × Int)) : g.qw w = g.apL (qsyl w) := by
  induction w generalizing g with
  | nil => rfl
  | cons x w ih =>
    rw [qw_cons, ih]
    unfold qsyl
    rw [List.flatMap_cons, apL_append]
    rfl

/-- If two words in the `Q_c` have the same value from one element, they have the same value
from every element. -/
theorem qw_congr {g : FP p q} {w w' : List (Int × Int)} (h : g.qw w = g.qw w') (g' : FP p q) :
    g'.qw w = g'.qw w' := by
  rw [qw_eq_apL, qw_eq_apL] at h ⊢
  exact apL_congr h g'

theorem zw_congr {g : FP p q} {s : Nat} {u u' : List Int} (h : g.zw s u = g.zw s u')
    (g' : FP p q) : g'.zw s u = g'.zw s u' := by
  rw [zw_eq_qw, zw_eq_qw] at h ⊢
  exact qw_congr h g'

/-- The inverse of a word in the `Q_c`. -/
def qinv (w : List (Int × Int)) : List (Int × Int) := (w.map (fun x => (x.1, -x.2))).reverse

theorem qw_qinv (g : FP p q) (w : List (Int × Int)) : (g.qw w).qw (qinv w) = g := by
  induction w generalizing g with
  | nil => rfl
  | cons x w ih =>
    have e : qinv (x :: w) = qinv w ++ [(x.1, -x.2)] := by
      unfold qinv; rw [List.map_cons, List.reverse_cons]
    rw [e, qw_append, qw_cons g x w, ih, qw_singleton]
    exact qz_neg g x.1 x.2

theorem eq_qw_qinv {g g' : FP p q} {w : List (Int × Int)} (h : g' = g.qw w) :
    g = g'.qw (qinv w) := by
  rw [h, qw_qinv]

/-! ### Irreducible positive words are normal forms -/

/-- A positive word is irreducible if it contains no `n` consecutive equal letters. -/
def Irred (n : Nat) (u : List Int) : Prop :=
  ∀ (x y : List Int) (c : Int), u ≠ x ++ List.replicate n c ++ y

/-- All colors of the word lie in `[0, r)`. -/
def Canon (r : Nat) (u : List Int) : Prop := ∀ c, c ∈ u → 0 ≤ c ∧ c < r

theorem Irred.left {n : Nat} {u v : List Int} (h : Irred n (u ++ v)) : Irred n u := by
  intro x y c e
  apply h x (y ++ v) c
  rw [e]
  simp only [List.append_assoc]

theorem Irred.lt {n : Nat} {u : List Int} {L : Nat} {c : Int}
    (h : Irred n (u ++ List.replicate L c)) : L < n := by
  apply Classical.byContradiction
  intro hL
  apply h u (List.replicate (L - n) c) c
  rw [List.append_assoc, List.replicate_append_replicate, Nat.add_sub_cancel' (by omega)]

/-- Every nonempty word ends with a maximal block of equal letters. -/
theorem last_block (u : List Int) (h : u ≠ []) :
    ∃ u' c L, 0 < L ∧ u = u' ++ List.replicate L c ∧ u'.getLast? ≠ some c := by
  induction u with
  | nil => exact absurd rfl h
  | cons a v ih =>
    by_cases hv : v = []
    · subst hv
      exact ⟨[], a, 1, by omega, rfl, by simp⟩
    · obtain ⟨v', c, L, hL, e, hl⟩ := ih hv
      cases v' with
      | nil =>
        by_cases hac : a = c
        · refine ⟨[], c, L + 1, by omega, ?_, by simp⟩
          rw [e, hac]
          simp [List.replicate_succ]
        · refine ⟨[a], c, L, hL, ?_, ?_⟩
          · rw [e, List.nil_append]; rfl
          · simp only [List.getLast?_singleton, ne_eq, Option.some.injEq]; exact hac
      | cons b v'' =>
        refine ⟨a :: b :: v'', c, L, hL, ?_, ?_⟩
        · rw [e]; rfl
        · exact hl

theorem getLast?_append_replicate (u : List Int) {L : Nat} (hL : 0 < L) (c : Int) :
    (u ++ List.replicate L c).getLast? = some c := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  simp [List.replicate_succ', List.getLast?_append]

variable {r n : Nat}

theorem qz_hz (g : FP r n) (c c' e : Int) : (g.qz c e).hz c' = ((g.hz c).vz e).hz (c' - c) := by
  unfold qz
  rw [hz_add, Int.add_comm, ← Int.sub_eq_add_neg]

theorem not_endsV_one_hz (c : Int) : ¬ ((one : FP r n).hz c).endsV := by
  intro h
  obtain ⟨e, he⟩ := h
  have hw : ((one : FP r n).hz c).word = if 0 < rexp (per r n true) c then
      [(true, rexp (per r n true) c)] else [] := rfl
  unfold last at he
  rw [hw] at he
  by_cases h0 : 0 < rexp (per r n true) c
  · rw [ite_eq_left h0] at he; simp at he
  · rw [ite_eq_right h0] at he; simp at he

theorem endsV_of_word {g : FP r n} {e : Nat} {w : List (Bool × Nat)}
    (h : g.word = (false, e) :: w) : g.endsV :=
  ⟨e, by unfold last; rw [h]; rfl⟩

theorem not_dvd_sL {s L : Nat} (hns : Nat.Coprime n s) (hL : 0 < L) (hLn : L < n) :
    ¬ (n : Int) ∣ (s : Int) * L := by
  intro h
  have := dvd_of_coprime_mul (Nat.Coprime.symm hns) h
  exact not_dvd_of_abs_lt (p := n) (d := (L : Int)) (by omega) (by omega) (by omega) this

theorem not_dvd_sub_color {c c' : Int} (hc : 0 ≤ c ∧ c < r) (hc' : 0 ≤ c' ∧ c' < r)
    (hne : c ≠ c') : ¬ (r : Int) ∣ c - c' :=
  not_dvd_of_abs_lt (by omega) (by omega) (by omega)

/-- If an irreducible word does not end with the color `c`, then its value multiplied by `h^c`
does not end with a power of `v`. -/
theorem not_endsV_zw_hz {s : Nat} (hr : 0 < r) (hn : 0 < n) (hns : Nat.Coprime n s) :
    ∀ (N : Nat) (u : List Int), u.length ≤ N → Irred n u → Canon r u → ∀ c : Int, 0 ≤ c →
      c < r → u.getLast? ≠ some c → ¬ (((one : FP r n).zw s u).hz c).endsV := by
  intro N
  induction N with
  | zero =>
    intro u hlen _ _ c _ _ _
    have h0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0
    exact not_endsV_one_hz c
  | succ N ih =>
    intro u hlen hu cu c hc0 hc1 hl
    by_cases h0 : u = []
    · subst h0; exact not_endsV_one_hz c
    obtain ⟨u', c', L, hL, e, hl'⟩ := last_block u h0
    subst e
    have hc' : c' ≠ c := by
      intro h
      apply hl
      rw [getLast?_append_replicate u' hL, h]
    have hc'0 := cu c' (List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩))
    have hLn := hu.lt
    rw [zw_append, zw_replicate, qz_hz]
    simp only [List.length_append, List.length_replicate] at hlen
    have ih' := ih u' (by omega) hu.left (fun x hx => cu x (List.mem_append_left _ hx)) c'
      hc'0.1 hc'0.2 hl'
    have h1 := endsV_vz _ ih' hn (not_dvd_sL hns hL hLn)
    have h2 := endsH_hz _ (not_endsH_of_endsV h1) hr
      (not_dvd_sub_color ⟨hc0, hc1⟩ hc'0 hc'.symm)
    exact not_endsV_of_endsH h2

/-- The normal form of `(value of u' Z_c^L) h^c` begins with the syllable `v^(s L)`, followed by
the normal form of `(value of u') h^c`. -/
theorem zw_hz_word {s : Nat} (hr : 0 < r) (hn : 0 < n) (hns : Nat.Coprime n s)
    {u' : List Int} {c : Int} {L : Nat} (hL : 0 < L)
    (hu : Irred n (u' ++ List.replicate L c)) (cu : Canon r (u' ++ List.replicate L c))
    (hl : u'.getLast? ≠ some c) :
    (((one : FP r n).zw s (u' ++ List.replicate L c)).hz c).word =
      (false, rexp n ((s : Int) * L)) :: (((one : FP r n).zw s u').hz c).word := by
  have hc := cu c (List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩))
  rw [zw_append, zw_replicate, qz_hz, Int.sub_self, hz_zero]
  exact word_act_of_not_ends _ false (not_endsV_zw_hz hr hn hns _ u' (Nat.le_refl _) hu.left
    (fun x hx => cu x (List.mem_append_left _ hx)) c hc.1 hc.2 hl) hn (not_dvd_sL hns hL hu.lt)

theorem hz_cancel {g g' : FP r n} {c : Int} (h : g.hz c = g'.hz c) : g = g' := by
  have e1 : g = (g.hz c).hz (-c) := by rw [hz_add, Int.add_right_neg, hz_zero]
  have e2 : g' = (g'.hz c).hz (-c) := by rw [hz_add, Int.add_right_neg, hz_zero]
  rw [e1, e2, h]

/-- Two irreducible positive words with colors in `[0, r)` and the same value are equal
(`n ≥ 1`, `r ≥ 1`, `gcd(n, s) = 1`). -/
theorem zw_inj_one {s : Nat} (hr : 0 < r) (hn : 0 < n) (hns : Nat.Coprime n s) :
    ∀ (N : Nat) (u u' : List Int), u.length + u'.length ≤ N → Irred n u → Irred n u' →
      Canon r u → Canon r u' → (one : FP r n).zw s u = one.zw s u' → u = u' := by
  intro N
  induction N with
  | zero =>
    intro u u' hlen _ _ _ _ _
    rw [List.eq_nil_of_length_eq_zero (show u.length = 0 by omega),
      List.eq_nil_of_length_eq_zero (show u'.length = 0 by omega)]
  | succ N ih =>
    intro u u' hlen hu hu' cu cu' h
    by_cases h0 : u = []
    · subst h0
      by_cases h0' : u' = []
      · rw [h0']
      · exfalso
        obtain ⟨v', c', L', hL', e', hl'⟩ := last_block u' h0'
        subst e'
        have hw := zw_hz_word hr hn hns hL' hu' cu' hl'
        rw [← h] at hw
        exact not_endsV_one_hz c' (endsV_of_word hw)
    by_cases h0' : u' = []
    · exfalso
      subst h0'
      obtain ⟨v, c, L, hL, e, hl⟩ := last_block u h0
      subst e
      have hw := zw_hz_word hr hn hns hL hu cu hl
      rw [h] at hw
      exact not_endsV_one_hz c (endsV_of_word hw)
    obtain ⟨v, c, L, hL, e, hl⟩ := last_block u h0
    obtain ⟨v', c', L', hL', e', hl'⟩ := last_block u' h0'
    subst e e'
    have hw := zw_hz_word hr hn hns hL hu cu hl
    have hw' := zw_hz_word hr hn hns hL' hu' cu' hl'
    have hc := cu c (List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩))
    have hc' := cu' c' (List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩))
    have hcc : c = c' := by
      apply Classical.byContradiction
      intro hne
      have h1 := endsV_of_word hw'
      rw [← h] at h1
      have h2 := endsV_of_word hw
      have h3 := endsH_hz _ (not_endsH_of_endsV h2) hr (not_dvd_sub_color hc' hc (Ne.symm hne))
      rw [hz_add, show c + (c' - c) = c' by omega] at h3
      exact not_endsV_of_endsH h3 h1
    subst hcc
    rw [h, hw'] at hw
    simp only [List.cons.injEq, Prod.mk.injEq, true_and] at hw
    obtain ⟨hL1, hL2⟩ := hw
    have e1 := hz_cancel (ext' hL2)
    simp only [List.length_append, List.length_replicate] at hlen
    have hvv := ih v' v (by omega) hu'.left hu.left (fun x hx => cu' x (List.mem_append_left _ hx))
      (fun x hx => cu x (List.mem_append_left _ hx)) e1
    have hLL : L = L' := by
      have q1 := rexp_cast (p := n) hn ((s : Int) * L)
      have q2 := rexp_cast (p := n) hn ((s : Int) * L')
      rw [hL1] at q2
      have q3 : (n : Int) ∣ (s : Int) * L - (s : Int) * L' :=
        Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by omega))
      rw [← Int.mul_sub] at q3
      have q4 := dvd_of_coprime_mul (Nat.Coprime.symm hns) q3
      have hl1 := hu.lt
      have hl2 := hu'.lt
      apply Classical.byContradiction
      intro hne
      exact not_dvd_of_abs_lt (p := n) (d := (L : Int) - L') (by omega) (by omega) (by omega) q4
    rw [hvv, hLL]

/-- Two irreducible positive words with colors in `[0, r)` that have the same value from some
element are equal. -/
theorem zw_inj {s : Nat} (hr : 0 < r) (hn : 0 < n) (hns : Nat.Coprime n s) {g : FP r n}
    {u u' : List Int} (hu : Irred n u) (hu' : Irred n u') (cu : Canon r u) (cu' : Canon r u')
    (h : g.zw s u = g.zw s u') : u = u' :=
  zw_inj_one hr hn hns _ u u' (Nat.le_refl _) hu hu' cu cu' (zw_congr h one)

end FP

end Tiling.Rect2
