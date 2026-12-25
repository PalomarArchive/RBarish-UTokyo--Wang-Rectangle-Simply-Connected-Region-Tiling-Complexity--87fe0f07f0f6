module

public import Tiling.Rect2.ExtStair
import Lean.Elab.Tactic.Omega

/-!
# Products of the `Z_c` in the second group: recognition and uniqueness

A *block list* `[(c₁, L₁), …, (c_k, L_k)]` stands for the product
`Z_{c₁}^{L₁} ⋯ Z_{c_k}^{L_k}` in `G₂ = ⟨h, v | h^r = v^n = 1⟩`, where `Z_c = h^c v^s h^(-c)`; its
value is `zprod s l = 1 · Z_{c₁} ⋯` (the expansion `zexpand l` is the positive word with `L_j`
letters `c_j`). It is *valid* (`ZValid`) if the colors lie in `[0, r)`, consecutive colors differ
and `0 < L_j < n`.

The *decomposition* `zdecomp r n s' g` (with `s'` an inverse of `s` modulo `n`) reads the normal
form of `g` from its last syllable to its first, keeping the accumulated exponent `a` of `h`: a
syllable `h^e` adds `e` to `a`, and a syllable `v^b` gives the block of the color `-a mod r` and
length `b s' mod n`, placed in front of the blocks of the later syllables. The word is accepted
if the final exponent is divisible by `r` and at least one block was found. Indeed
`Z_{c₁}^{L₁} ⋯ Z_{c_k}^{L_k} = h^{c₁} v^{s L₁} h^{c₂ - c₁} ⋯ v^{s L_k} h^{-c_k}`, and for a valid
list this expansion is in normal form.

* `zdecomp_sound`: if the decomposition returns a list, the list is valid, nonempty and its value
  is `g`;
* `zdecomp_complete`: for every valid nonempty list `l`, the decomposition of `zprod s l` is `l`;
* `zprod_inj`: two valid lists with the same value are equal.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling FP

/-! ### Block lists -/

/-- The positive word of a block list: `L` letters `c` for each block `(c, L)`. -/
def zexpand (l : List (Int × Nat)) : List Int := l.flatMap (fun x => List.replicate x.2 x.1)

/-- The value `Z_{c₁}^{L₁} ⋯ Z_{c_k}^{L_k}` of a block list. -/
def zprod {r n : Nat} (s : Nat) (l : List (Int × Nat)) : FP r n :=
  (FP.one : FP r n).zw s (zexpand l)

/-- A block is admissible: its color lies in `[0, r)` and its length in `(0, n)`. -/
def ZBlock (r n : Nat) (x : Int × Nat) : Prop := 0 ≤ x.1 ∧ x.1 < r ∧ 0 < x.2 ∧ x.2 < n

/-- A block list is valid: all blocks are admissible and consecutive colors differ. -/
def ZValid (r n : Nat) : List (Int × Nat) → Prop
  | [] => True
  | x :: l => ZBlock r n x ∧ (∀ y, l.head? = some y → x.1 ≠ y.1) ∧ ZValid r n l

theorem zexpand_append (l l' : List (Int × Nat)) :
    zexpand (l ++ l') = zexpand l ++ zexpand l' := List.flatMap_append

theorem zexpand_single (c : Int) (L : Nat) : zexpand [(c, L)] = List.replicate L c := by
  unfold zexpand; simp

theorem zValid_append_single {r n : Nat} {z : Int × Nat} :
    ∀ l : List (Int × Nat), ZValid r n (l ++ [z]) ↔
      ZValid r n l ∧ ZBlock r n z ∧ ∀ y, l.getLast? = some y → y.1 ≠ z.1
  | [] => by simp [ZValid]
  | [x] => by
    simp only [List.cons_append, List.nil_append, ZValid, List.head?_cons, Option.some.injEq,
      List.getLast?_singleton]
    constructor
    · rintro ⟨h1, h2, h3, _, _⟩
      exact ⟨⟨h1, fun y hy => absurd hy (by simp), trivial⟩, h3, fun y hy => by
        rw [← hy]; exact h2 z rfl⟩
    · rintro ⟨⟨h1, _, _⟩, h3, h4⟩
      exact ⟨h1, fun y hy => by rw [← hy]; exact h4 x rfl, h3, fun y hy => absurd hy (by simp),
        trivial⟩
  | x :: x' :: l => by
    have ih := zValid_append_single (r := r) (n := n) (z := z) (x' :: l)
    simp only [List.cons_append] at ih ⊢
    simp only [ZValid, List.head?_cons] at ih ⊢
    rw [ih]
    have hl : (x :: x' :: l).getLast? = (x' :: l).getLast? := rfl
    rw [hl]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2, h3⟩, h4⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨h1, h2, h3, h4⟩

theorem zexpand_getLast {l : List (Int × Nat)} {c : Int} {L : Nat} (hL : 0 < L) :
    (zexpand (l ++ [(c, L)])).getLast? = some c := by
  rw [zexpand_append, zexpand_single]
  exact getLast?_append_replicate _ hL c

theorem zexpand_getLast_ne {r n : Nat} {l : List (Int × Nat)} (hl : ZValid r n l) {c : Int}
    (h : ∀ y, l.getLast? = some y → y.1 ≠ c) : (zexpand l).getLast? ≠ some c := by
  rcases List.eq_nil_or_concat l with h0 | ⟨l₀, z, rfl⟩
  · subst h0; simp [zexpand]
  · rw [List.concat_eq_append] at hl h ⊢
    have hz := ((zValid_append_single l₀).mp hl).2.1
    obtain ⟨zc, zL⟩ := z
    rw [zexpand_getLast hz.2.2.1]
    intro e
    exact h (zc, zL) (by simp) (Option.some.inj e)

/-- The expansion of a valid block list is irreducible and has colors in `[0, r)`. -/
theorem zValid_irred {r n : Nat} (hn : 0 < n) :
    ∀ (N : Nat) (l : List (Int × Nat)), l.length ≤ N → ZValid r n l →
      Irred n (zexpand l) ∧ Canon r (zexpand l) := by
  intro N
  induction N with
  | zero =>
    intro l hl _
    have h0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0
    refine ⟨fun x y c e => ?_, fun c hc => absurd hc (by simp [zexpand])⟩
    have := congrArg List.length e
    simp [zexpand] at this
    omega
  | succ N ih =>
    intro l hl hv
    rcases List.eq_nil_or_concat l with h0 | ⟨l₀, z, rfl⟩
    · exact ih l (by rw [h0]; simp) hv
    · rw [List.concat_eq_append] at hl hv ⊢
      obtain ⟨hv0, hz, hlast⟩ := (zValid_append_single l₀).mp hv
      have := ih l₀ (by rw [List.length_append, List.length_singleton] at hl; omega) hv0
      obtain ⟨zc, zL⟩ := z
      rw [zexpand_append, zexpand_single]
      refine ⟨irred_append_block this.1 (zexpand_getLast_ne hv0 hlast) hz.2.2.1 hz.2.2.2,
        fun c hc => ?_⟩
      rcases List.mem_append.mp hc with h | h
      · exact this.2 c h
      · rw [(List.mem_replicate.mp h).2]; exact ⟨hz.1, hz.2.1⟩

/-! ### The decomposition -/

/-- The decomposition read on a word stored with its last syllable first, with the accumulated
exponent `a` of `h`. -/
def zdecR (r n sinv : Nat) : Int → List (Bool × Nat) → Option (List (Int × Nat))
  | a, [] => if a % (r : Int) = 0 then some [] else none
  | a, (k, e) :: w => if k then zdecR r n sinv (a + e) w else
      (zdecR r n sinv a w).map (fun l => l ++ [((-a) % (r : Int), (e * sinv) % n)])

/-- The decomposition of an element of `G₂` as a product `Z_{c₁}^{L₁} ⋯ Z_{c_k}^{L_k}` with
`k ≥ 1` (`sinv` is an inverse of `s` modulo `n`): the list of blocks, if there is one. -/
def zdecomp (r n sinv : Nat) (g : FP r n) : Option (List (Int × Nat)) :=
  match zdecR r n sinv 0 g.word with
  | some [] => none
  | o => o

theorem zdecR_nil (r n sinv : Nat) (a : Int) :
    zdecR r n sinv a [] = if a % (r : Int) = 0 then some [] else none := rfl

theorem zdecR_true (r n sinv : Nat) (a : Int) (e : Nat) (w : List (Bool × Nat)) :
    zdecR r n sinv a ((true, e) :: w) = zdecR r n sinv (a + e) w := rfl

theorem zdecR_false (r n sinv : Nat) (a : Int) (b : Nat) (w : List (Bool × Nat)) :
    zdecR r n sinv a ((false, b) :: w) =
      (zdecR r n sinv a w).map (fun l => l ++ [((-a) % (r : Int), (b * sinv) % n)]) := rfl

/-- The decomposition depends on the accumulated exponent only modulo `r`. -/
theorem zdecR_congr (r n sinv : Nat) :
    ∀ (w : List (Bool × Nat)) {a a' : Int}, a % (r : Int) = a' % r →
      zdecR r n sinv a w = zdecR r n sinv a' w
  | [], a, a', h => by rw [zdecR_nil, zdecR_nil, h]
  | (k, e) :: w, a, a', h => by
    cases k
    · rw [zdecR_false, zdecR_false, zdecR_congr r n sinv w h]
      have : (-a) % (r : Int) = (-a') % r := by
        apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        apply Int.emod_eq_zero_of_dvd
        have := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
        rw [show -a - -a' = -(a - a') by omega]
        exact Int.dvd_neg.mpr this
      rw [this]
    · rw [zdecR_true, zdecR_true]
      apply zdecR_congr r n sinv w
      rw [Int.add_emod, h, ← Int.add_emod]

theorem zdecR_actW_true {r n sinv : Nat} (hr : 0 < r) (a c : Int) (w : List (Bool × Nat)) :
    zdecR r n sinv a (actW r n true c w) = zdecR r n sinv (a + c) w := by
  have hc := rexp_cast (p := r) hr c
  cases w with
  | nil =>
    show zdecR r n sinv a (if 0 < rexp r c then [(true, rexp r c)] else []) = _
    by_cases h0 : 0 < rexp r c
    · rw [ite_eq_left h0, zdecR_true]
      apply zdecR_congr
      rw [hc, Int.add_emod, Int.emod_emod, ← Int.add_emod]
    · rw [ite_eq_right h0]
      apply zdecR_congr
      rw [Int.add_emod, ← hc, show rexp r c = 0 by omega]
      simp
  | cons x w =>
    obtain ⟨k, e⟩ := x
    cases k
    · rw [actW_cons, ite_eq_right (by intro h; cases h)]
      by_cases h0 : 0 < rexp (per r n true) c
      · rw [ite_eq_left h0, zdecR_true]
        apply zdecR_congr
        show (a + (rexp r c : Int)) % r = (a + c) % r
        rw [hc, Int.add_emod, Int.emod_emod, ← Int.add_emod]
      · rw [ite_eq_right h0]
        apply zdecR_congr
        show a % (r : Int) = (a + c) % r
        rw [Int.add_emod, ← hc, show rexp r c = 0 by
          show rexp (per r n true) c = 0; omega]
        simp
    · rw [actW_eq, zdecR_true]
      have he := rexp_cast (p := r) hr ((e : Int) + c)
      by_cases h0 : 0 < rexp (per r n true) ((e : Int) + c)
      · rw [ite_eq_left h0, zdecR_true]
        apply zdecR_congr
        show (a + (rexp r ((e : Int) + c) : Int)) % r = (a + c + e) % r
        rw [he, Int.add_emod, Int.emod_emod, ← Int.add_emod]
        congr 1
        omega
      · rw [ite_eq_right h0]
        apply zdecR_congr
        have h1 : rexp r ((e : Int) + c) = 0 := by
          show rexp (per r n true) ((e : Int) + c) = 0; omega
        rw [h1] at he
        have h2 : (r : Int) ∣ (e : Int) + c := Int.dvd_of_emod_eq_zero (by omega)
        rw [show a + c + e = a + ((e : Int) + c) by omega, Int.add_emod,
          Int.emod_eq_zero_of_dvd h2]
        simp

/-! ### Arithmetic of the inverse of `s` -/

theorem mul_inv_mod {n s sinv : Nat} (hsinv : (s * sinv) % n = 1 % n) (b : Nat) :
    (s * ((b * sinv) % n)) % n = b % n := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show s * (b * sinv) = b * (s * sinv) by
    rw [Nat.mul_left_comm], Nat.mul_mod, hsinv, ← Nat.mul_mod, Nat.mul_one]

theorem inv_mul_mod {n s sinv : Nat} (hsinv : (s * sinv) % n = 1 % n) {L : Nat} (hL : L < n) :
    (((s * L) % n) * sinv) % n = L := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show s * L * sinv = L * (s * sinv) by
    rw [Nat.mul_comm s L, Nat.mul_assoc], Nat.mul_mod, hsinv, ← Nat.mul_mod, Nat.mul_one,
    Nat.mod_eq_of_lt hL]

/-! ### Soundness -/

/-- The value read by the decomposition: if it returns `l` from the stored word `w` with the
accumulated exponent `a`, then `x Z_{c₁}^{L₁} ⋯ = (x · w) h^a` for every `x`. -/
theorem zdecR_value {r n s sinv : Nat} (hr : 0 < r) (hsinv : (s * sinv) % n = 1 % n) :
    ∀ (w : List (Bool × Nat)) (a : Int) (l : List (Int × Nat)), zdecR r n sinv a w = some l →
      ∀ x : FP r n, x.zw s (zexpand l) =
        (x.apL (w.reverse.map (fun y => (y.1, (y.2 : Int))))).hz a
  | [], a, l, h, x => by
    rw [zdecR_nil] at h
    by_cases h0 : a % (r : Int) = 0
    · rw [ite_eq_left h0] at h
      cases h
      rw [hz_of_dvd _ (Int.dvd_of_emod_eq_zero h0)]
      rfl
    · rw [ite_eq_right h0] at h; cases h
  | (k, e) :: w, a, l, h, x => by
    rw [List.reverse_cons, List.map_append, apL_append]
    cases k
    · rw [zdecR_false] at h
      obtain ⟨l', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [zexpand_append, zexpand_single, zw_append, zdecR_value hr hsinv w a l' h1 x,
        zw_replicate]
      show qz ((x.apL (w.reverse.map (fun y => (y.1, (y.2 : Int))))).hz a) _ _ =
        (((x.apL (w.reverse.map (fun y => (y.1, (y.2 : Int))))).act false e)).hz a
      generalize x.apL (w.reverse.map (fun y => (y.1, (y.2 : Int)))) = y
      have hca : (a + (-a) % (r : Int)) % r = 0 := by
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, Int.add_right_neg, Int.zero_emod]
      unfold qz
      rw [hz_add, hz_of_dvd _ (Int.dvd_of_emod_eq_zero hca)]
      have hv : y.vz ((s : Int) * (((e * sinv) % n : Nat) : Int)) = y.vz e := by
        apply act_congr
        show (s : Int) * (((e * sinv) % n : Nat) : Int) % (n : Int) = (e : Int) % n
        have := mul_inv_mod hsinv e
        rw [← Int.natCast_mul, ← Int.natCast_emod, this, Int.natCast_emod]
      rw [hv]
      show (y.vz e).hz (-((-a) % (r : Int))) = (y.vz e).hz a
      apply act_congr
      show (-((-a) % (r : Int))) % (r : Int) = a % r
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      have := Int.dvd_of_emod_eq_zero hca
      rw [show -((-a) % (r : Int)) - a = -(a + (-a) % (r : Int)) by omega]
      exact Int.dvd_neg.mpr this
    · rw [zdecR_true] at h
      rw [zdecR_value hr hsinv w (a + e) l h x]
      show _ = ((x.apL (w.reverse.map (fun y => (y.1, (y.2 : Int))))).hz e).hz a
      rw [hz_add, Int.add_comm]

/-- The leading exponent of `h` of a stored word. -/
def leadH : List (Bool × Nat) → Int
  | (true, e) :: _ => e
  | _ => 0

/-- The decomposition of a reduced word returns a valid list, whose last block has the color
`-(a + leading exponent) mod r`. -/
theorem zdecR_valid {r n s sinv : Nat} (hr : 0 < r) (hn : 0 < n) (hns : Nat.Coprime n s)
    (hsinv : (s * sinv) % n = 1 % n) :
    ∀ (w : List (Bool × Nat)) (a : Int) (l : List (Int × Nat)), Red r n w →
      zdecR r n sinv a w = some l →
      ZValid r n l ∧ ∀ z, l.getLast? = some z → z.1 = (-(a + leadH w)) % (r : Int)
  | [], a, l, _, h => by
    rw [zdecR_nil] at h
    by_cases h0 : a % (r : Int) = 0
    · rw [ite_eq_left h0] at h; cases h; exact ⟨trivial, fun z hz => by cases hz⟩
    · rw [ite_eq_right h0] at h; cases h
  | (k, e) :: w, a, l, hw, h => by
    cases k
    · rw [zdecR_false] at h
      obtain ⟨l', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨he0, hen, hhead, hw'⟩ := hw
      obtain ⟨hv', hlast'⟩ := zdecR_valid hr hn hns hsinv w a l' hw' h1
      refine ⟨(zValid_append_single l').mpr ⟨hv', ⟨Int.emod_nonneg _ (by omega),
        Int.emod_lt_of_pos _ (by omega), ?_, Nat.mod_lt _ hn⟩, ?_⟩, ?_⟩
      · -- the length is positive
        apply Nat.pos_of_ne_zero
        intro h0
        have h0' : e * sinv % n = 0 := h0
        have hen' : e < n := hen
        have := mul_inv_mod hsinv e
        rw [h0', Nat.mul_zero, Nat.zero_mod, Nat.mod_eq_of_lt hen'] at this
        have : 0 < e := he0
        omega
      · intro y hy
        have := hlast' y hy
        rw [this]
        cases w with
        | nil =>
          exfalso
          rw [zdecR_nil] at h1
          by_cases h0 : a % (r : Int) = 0
          · rw [ite_eq_left h0] at h1
            cases h1
            cases hy
          · rw [ite_eq_right h0] at h1; cases h1
        | cons x w =>
          obtain ⟨xk, xe⟩ := x
          have hxk : xk = true := by
            have := hhead (xk, xe) rfl
            cases xk <;> simp_all
          subst hxk
          have hxe : 0 < xe := hw'.1
          have hxr : xe < r := hw'.2.1
          show (-(a + (xe : Int))) % (r : Int) ≠ (-a) % r
          intro e2
          have := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e2)
          rw [show -(a + (xe : Int)) - -a = -(xe : Int) by omega] at this
          exact not_dvd_of_abs_lt (p := r) (d := (xe : Int)) (by omega) (by omega)
            (by omega) (Int.dvd_neg.mp this)
      · intro z hz
        rw [List.getLast?_append, List.getLast?_singleton] at hz
        simp only [Option.some_or, Option.some.injEq] at hz
        rw [← hz]
        show (-a) % (r : Int) = (-(a + 0)) % r
        rw [Int.add_zero]
    · rw [zdecR_true] at h
      obtain ⟨_, _, hhead, hw'⟩ := hw
      obtain ⟨hv, hlast⟩ := zdecR_valid hr hn hns hsinv w (a + e) l hw' h
      refine ⟨hv, fun z hz => ?_⟩
      rw [hlast z hz]
      cases w with
      | nil =>
        show (-(a + (e : Int) + 0)) % (r : Int) = (-(a + (e : Int))) % r
        rw [Int.add_zero]
      | cons x w =>
        obtain ⟨xk, xe⟩ := x
        have hxk : xk = false := by
          have := hhead (xk, xe) rfl
          cases xk <;> simp_all
        subst hxk
        show (-(a + e + 0)) % (r : Int) = (-(a + e)) % r
        rw [Int.add_zero]

/-- Soundness of the decomposition. -/
theorem zdecomp_sound {r n s sinv : Nat} (hr : 0 < r) (hn : 0 < n) (hns : Nat.Coprime n s)
    (hsinv : (s * sinv) % n = 1 % n) (g : FP r n) (l : List (Int × Nat))
    (h : zdecomp r n sinv g = some l) : l ≠ [] ∧ ZValid r n l ∧ zprod s l = g := by
  have h' : zdecR r n sinv 0 g.word = some l ∧ l ≠ [] := by
    unfold zdecomp at h
    revert h
    generalize zdecR r n sinv 0 g.word = o
    intro h
    rcases o with _ | _ | ⟨x, l'⟩
    · cases h
    · cases h
    · cases h
      exact ⟨rfl, List.cons_ne_nil _ _⟩
  refine ⟨h'.2, (zdecR_valid hr hn hns hsinv g.word 0 l g.red h'.1).1, ?_⟩
  unfold zprod
  rw [zdecR_value hr hsinv g.word 0 l h'.1 FP.one, hz_zero]
  exact one_mulE g

/-! ### Completeness -/

/-- The decomposition of the value of a valid block list, with any accumulated exponent. -/
theorem zdecR_zprod {r n s sinv : Nat} (hr : 0 < r) (hn : 0 < n) (hns : Nat.Coprime n s)
    (hsinv : (s * sinv) % n = 1 % n) :
    ∀ (N : Nat) (l : List (Int × Nat)), l.length ≤ N → ZValid r n l → ∀ a : Int,
      zdecR r n sinv a (zprod (r := r) (n := n) s l).word =
        if a % (r : Int) = 0 then some l else none := by
  intro N
  induction N with
  | zero =>
    intro l hl _ a
    have h0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0
    rfl
  | succ N ih =>
    intro l hl hv a
    rcases List.eq_nil_or_concat l with h0 | ⟨l₀, z, rfl⟩
    · subst h0; rfl
    rw [List.concat_eq_append] at hl hv ⊢
    obtain ⟨hv0, hz, hlast⟩ := (zValid_append_single l₀).mp hv
    obtain ⟨c, L⟩ := z
    have hirr := zValid_irred hn _ l₀ (Nat.le_refl _) hv0
    have hne : ¬ (((FP.one : FP r n).zw s (zexpand l₀)).hz c).endsV :=
      not_endsV_zw_hz hr hn hns _ (zexpand l₀) (Nat.le_refl _) hirr.1 hirr.2 c hz.1 hz.2.1
        (zexpand_getLast_ne hv0 hlast)
    unfold zprod
    rw [zexpand_append, zexpand_single, zw_append, zw_replicate]
    show zdecR r n sinv a (actW r n true (-c) (actW r n false ((s : Int) * L)
      (actW r n true c ((FP.one : FP r n).zw s (zexpand l₀)).word))) = _
    rw [zdecR_actW_true hr]
    have hw := word_act_of_not_ends _ false hne hn (not_dvd_sL hns hz.2.2.1 hz.2.2.2)
    have hw' : actW r n false ((s : Int) * L)
        (actW r n true c ((FP.one : FP r n).zw s (zexpand l₀)).word) =
        (false, rexp n ((s : Int) * L)) ::
          (actW r n true c ((FP.one : FP r n).zw s (zexpand l₀)).word) := hw
    rw [hw', zdecR_false, zdecR_actW_true hr, show a + -c + c = a by omega]
    have := ih l₀ (by rw [List.length_append, List.length_singleton] at hl; omega) hv0 a
    unfold zprod at this
    rw [this]
    have hrexp : rexp n ((s : Int) * L) = (s * L) % n := by
      have h1 := rexp_cast (p := n) hn ((s : Int) * L)
      have h2 : (s : Int) * L % n = ((s * L % n : Nat) : Int) := by
        rw [Int.natCast_emod, Int.natCast_mul]
      omega
    by_cases ha : a % (r : Int) = 0
    · rw [ite_eq_left ha, ite_eq_left ha]
      simp only [Option.map_some, Option.some.injEq]
      rw [hrexp, inv_mul_mod hsinv hz.2.2.2]
      congr
      show (-(a + -c)) % (r : Int) = c
      rw [show -(a + -c) = c + -a by omega, Int.add_emod, show (-a) % (r : Int) = 0 by
        have := Int.dvd_of_emod_eq_zero ha
        exact Int.emod_eq_zero_of_dvd (Int.dvd_neg.mpr this), Int.add_zero, Int.emod_emod,
        Int.emod_eq_of_lt hz.1 hz.2.1]
    · rw [ite_eq_right ha, ite_eq_right ha]
      rfl

/-- Completeness of the decomposition. -/
theorem zdecomp_complete {r n s sinv : Nat} (hr : 0 < r) (hn : 0 < n) (hns : Nat.Coprime n s)
    (hsinv : (s * sinv) % n = 1 % n) (l : List (Int × Nat)) (hl : ZValid r n l) (hne : l ≠ []) :
    zdecomp r n sinv (zprod (r := r) (n := n) s l) = some l := by
  unfold zdecomp
  rw [zdecR_zprod hr hn hns hsinv _ l (Nat.le_refl _) hl 0, ite_eq_left (Int.zero_emod _)]
  cases l with
  | nil => exact absurd rfl hne
  | cons x l => rfl

/-- The decomposition, as an equivalence. -/
theorem zdecomp_spec {r n s sinv : Nat} (hr : 0 < r) (hn : 0 < n) (hns : Nat.Coprime n s)
    (hsinv : (s * sinv) % n = 1 % n) (g : FP r n) (l : List (Int × Nat)) :
    zdecomp r n sinv g = some l ↔ l ≠ [] ∧ ZValid r n l ∧ zprod s l = g := by
  constructor
  · exact zdecomp_sound hr hn hns hsinv g l
  · rintro ⟨h1, h2, rfl⟩
    exact zdecomp_complete hr hn hns hsinv l h2 h1

/-- Two valid block lists with the same value are equal: the `Z_c` generate a free product of `r`
cyclic groups of order `n`. -/
theorem zprod_inj {r n s sinv : Nat} (hr : 0 < r) (hn : 0 < n) (hns : Nat.Coprime n s)
    (hsinv : (s * sinv) % n = 1 % n) {l l' : List (Int × Nat)} (hl : ZValid r n l)
    (hl' : ZValid r n l') (h : zprod (r := r) (n := n) s l = zprod s l') : l = l' := by
  have e1 := zdecR_zprod (sinv := sinv) hr hn hns hsinv _ l (Nat.le_refl _) hl 0
  have e2 := zdecR_zprod (sinv := sinv) hr hn hns hsinv _ l' (Nat.le_refl _) hl' 0
  rw [h, e2, ite_eq_left (Int.zero_emod _), ite_eq_left (Int.zero_emod _)] at e1
  exact (Option.some.inj e1).symm

/-- The reduction of a positive word to the normal form: if a positive word `u` with colors in
`[0, r)` has the value of a valid block list `l`, then deleting `n` consecutive copies of one letter
as long as possible leaves exactly the letters of `zexpand l`; the surviving letters form a good
marking of `u` (the deleted letters between two consecutive survivors have the value `1`). -/
theorem exists_marking_normal {r n s : Nat} (hr : 0 < r) (hn : 0 < n) (hns : Nat.Coprime n s)
    {u : List Int} (hu : Canon r u) {l : List (Int × Nat)} (hl : ZValid r n l) {g : FP r n}
    (h : g.zw s u = g.zw s (zexpand l)) :
    ∃ mw, plainW mw = u ∧ marksW mw = zexpand l ∧ GoodMark r n s mw := by
  obtain ⟨mw, h1, h2, h3⟩ := exists_goodMark r n s hn _ u (Nat.le_refl _)
  have hirr := zValid_irred hn _ l (Nat.le_refl _) hl
  refine ⟨mw, h1, ?_, h3⟩
  apply zw_inj hr hn hns h2 hirr.1
    (fun c hc => hu c (by rw [← h1]; exact (marksW_sublist mw).mem hc)) hirr.2 (g := g)
  rw [← h3.value g, h1, h]

/-- An inverse of `s` modulo `n` exists when `gcd(n, s) = 1`. -/
theorem exists_sinv {n s : Nat} (hn : 0 < n) (hns : Nat.Coprime n s) :
    ∃ sinv : Nat, (s * sinv) % n = 1 % n := by
  obtain ⟨u, hu⟩ := exists_inv_mod (Nat.Coprime.symm hns)
  refine ⟨(u % n).toNat, ?_⟩
  have h1 := Int.emod_nonneg u (show (n : Int) ≠ 0 by omega)
  have h2 : ((s * (u % n).toNat : Nat) : Int) % n = (1 : Int) % n := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg h1]
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    obtain ⟨c, hc⟩ := hu
    refine ⟨c - s * (u / n), ?_⟩
    rw [Int.emod_def, Int.mul_sub, Int.mul_sub]
    have : (s : Int) * (n * (u / n)) = n * (s * (u / n)) := Int.mul_left_comm _ _ _
    omega
  have h3 := Int.natCast_emod (s * (u % n).toNat) n
  have h4 := Int.natCast_emod 1 n
  rw [Int.natCast_one] at h4
  omega

/-- An inverse of `s` modulo `n`, found by search (`0` if there is none). -/
def invMod (n s : Nat) : Nat :=
  ((List.range n).find? (fun x => (s * x) % n == 1 % n)).getD 0

theorem invMod_spec {n s : Nat} (hn : 0 < n) (hns : Nat.Coprime n s) :
    (s * invMod n s) % n = 1 % n := by
  obtain ⟨sinv, h⟩ := exists_sinv hn hns
  have hs : ((List.range n).find? (fun x => (s * x) % n == 1 % n)).isSome = true := by
    apply List.find?_isSome.mpr
    refine ⟨sinv % n, List.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
    rw [beq_iff_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, h]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
  have := List.find?_some hx
  rw [beq_iff_eq] at this
  unfold invMod
  rw [hx]
  exact this

/-- The decomposition with the inverse of `s` modulo `n` computed by `invMod`. -/
def zdecompS (r n s : Nat) (g : FP r n) : Option (List (Int × Nat)) := zdecomp r n (invMod n s) g

/-- The decomposition `zdecompS` returns the block list of `g` exactly when `g` is a product
`Z_{c₁}^{L₁} ⋯ Z_{c_k}^{L_k}` with `k ≥ 1`, colors in `[0, r)`, consecutive colors distinct and
`0 < L_j < n`. -/
theorem zdecompS_spec {r n s : Nat} (hr : 0 < r) (hn : 0 < n) (hns : Nat.Coprime n s)
    (g : FP r n) (l : List (Int × Nat)) :
    zdecompS r n s g = some l ↔ l ≠ [] ∧ ZValid r n l ∧ zprod s l = g :=
  zdecomp_spec hr hn hns (invMod_spec hn hns) g l

end Tiling.Rect2
