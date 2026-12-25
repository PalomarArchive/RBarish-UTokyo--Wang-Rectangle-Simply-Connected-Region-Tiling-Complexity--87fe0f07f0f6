module

public import Tiling.Rect2.Basic
import Lean.Elab.Tactic.Omega

/-!
# The free product of two finite cyclic groups: normal forms

The group `⟨H, V | H^m = V^s = 1⟩` is the free product of two cyclic groups of orders `m` and
`s`. Every element is in a unique way a product of *syllables* `H^a` with `0 < a < m` and `V^b`
with `0 < b < s` in which the two kinds alternate. An element is represented here by this
normal form: a list of syllables `(kind, exponent)`, with the kind `true` for a power of `H` and
`false` for a power of `V`, stored with the last syllable first (`FP m s`).

This file defines the right multiplication by a power of a generator, `g.act k a` (written
`g.hz a` for `g H^a` and `g.vz b` for `g V^b`, with integer exponents), the number of syllables
`g.len`, and the kind of the last syllable (`g.endsH`, `g.endsV`), and proves the facts that
arguments with labels in this group use:

* `(g H^a) H^b = g H^(a+b)`, `g H^0 = g`, and `g H^a = g` if `m` divides `a`;
* if `g` does not end with `H` and `m` does not divide `a`, then `g H^a` has one syllable more
  than `g` and ends with `H`;
* if `g` ends with `H`, then `g = g' H^e` with `0 < e < m` for an element `g'` with one syllable
  less that does not end with `H`; hence `g H^a` has at most as many syllables as `g`;

and the same for `V`. The multiplication of two elements, inverses and the group laws are in
`Tiling.Rect2.FreeProdGroup`.
-/

@[expose] public section

namespace Tiling.Rect2

/-- The period of a kind of syllable: `m` for powers of `H` (kind `true`) and `s` for powers of
`V` (kind `false`). -/
def per (m s : Nat) : Bool → Nat
  | true => m
  | false => s

/-- The exponent `x` reduced modulo the period `p`, as a natural number less than `p`; it is
`0` if `p = 0`. -/
def rexp (p : Nat) (x : Int) : Nat := if p = 0 then 0 else (x % (p : Int)).toNat

theorem rexp_lt {p : Nat} {x : Int} (h : 0 < rexp p x) : rexp p x < p := by
  unfold rexp at h ⊢
  by_cases hp : p = 0
  · rw [ite_eq_left hp] at h; omega
  · rw [ite_eq_right hp]
    have h1 := Int.emod_lt_of_pos x (b := (p : Int)) (by omega)
    have h2 := Int.emod_nonneg x (b := (p : Int)) (by omega)
    omega

theorem rexp_cast {p : Nat} (hp : 0 < p) (x : Int) : ((rexp p x : Nat) : Int) = x % (p : Int) := by
  unfold rexp
  rw [ite_eq_right (by omega)]
  exact Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

theorem rexp_congr {p : Nat} {x y : Int} (h : x % (p : Int) = y % (p : Int)) :
    rexp p x = rexp p y := by
  unfold rexp; rw [h]

theorem rexp_zero (p : Nat) : rexp p 0 = 0 := by
  unfold rexp
  by_cases hp : p = 0
  · rw [ite_eq_left hp]
  · rw [ite_eq_right hp, Int.zero_emod]; rfl

theorem rexp_natCast {p e : Nat} (h : e < p) : rexp p (e : Int) = e := by
  have h1 := rexp_cast (p := p) (by omega) (e : Int)
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
  omega

theorem rexp_eq_zero_iff {p : Nat} (hp : 0 < p) (x : Int) : rexp p x = 0 ↔ (p : Int) ∣ x := by
  rw [Int.dvd_iff_emod_eq_zero]
  have := rexp_cast hp x
  omega

theorem rexp_add_left (p : Nat) (x y : Int) :
    rexp p (((rexp p x : Nat) : Int) + y) = rexp p (x + y) := by
  by_cases hp : p = 0
  · unfold rexp; rw [ite_eq_left hp, ite_eq_left hp]
  · apply rexp_congr
    rw [rexp_cast (by omega) x, Int.emod_add_emod]

/-- An integer of absolute value less than `p` that is not zero is not divisible by `p`. -/
theorem not_dvd_of_abs_lt {p : Nat} {d : Int} (hne : d ≠ 0) (h1 : -(p : Int) < d)
    (h2 : d < p) : ¬ (p : Int) ∣ d := by
  rintro ⟨c, hc⟩
  by_cases hc1 : 1 ≤ c
  · have := Int.mul_le_mul_of_nonneg_left hc1 (show (0 : Int) ≤ p by omega)
    omega
  · by_cases hc0 : c = 0
    · rw [hc0] at hc; omega
    · have := Int.mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) (show (0 : Int) ≤ p by omega)
      omega

/-! ### Reduced words -/

/-- A reduced word: every exponent is positive and less than the period of its kind, and
consecutive syllables have different kinds. -/
def Red (m s : Nat) : List (Bool × Nat) → Prop
  | [] => True
  | x :: w => 0 < x.2 ∧ x.2 < per m s x.1 ∧ (∀ y, w.head? = some y → y.1 ≠ x.1) ∧ Red m s w

/-- The word of `g H^a` (for the kind `k = true`) or `g V^a` (for `k = false`). -/
def actW (m s : Nat) (k : Bool) (a : Int) : List (Bool × Nat) → List (Bool × Nat)
  | [] => if 0 < rexp (per m s k) a then [(k, rexp (per m s k) a)] else []
  | x :: w =>
    if x.1 = k then
      if 0 < rexp (per m s k) ((x.2 : Int) + a) then (k, rexp (per m s k) ((x.2 : Int) + a)) :: w
      else w
    else
      if 0 < rexp (per m s k) a then (k, rexp (per m s k) a) :: x :: w else x :: w

theorem actW_cons (m s : Nat) (k : Bool) (a : Int) (x : Bool × Nat) (w : List (Bool × Nat)) :
    actW m s k a (x :: w) =
      if x.1 = k then
        if 0 < rexp (per m s k) ((x.2 : Int) + a) then
          (k, rexp (per m s k) ((x.2 : Int) + a)) :: w
        else w
      else
        if 0 < rexp (per m s k) a then (k, rexp (per m s k) a) :: x :: w else x :: w := rfl

/-- The action on a word that does not end with a syllable of the kind `k`. -/
theorem actW_ne {m s : Nat} (k : Bool) (a : Int) {w : List (Bool × Nat)}
    (h : ∀ y, w.head? = some y → y.1 ≠ k) :
    actW m s k a w = if 0 < rexp (per m s k) a then (k, rexp (per m s k) a) :: w else w := by
  cases w with
  | nil => rfl
  | cons x w => rw [actW_cons, ite_eq_right (h x rfl)]

/-- The action on a word that ends with a syllable of the kind `k`. -/
theorem actW_eq (m s : Nat) (k : Bool) (a : Int) (e : Nat) (w : List (Bool × Nat)) :
    actW m s k a ((k, e) :: w) =
      if 0 < rexp (per m s k) ((e : Int) + a) then (k, rexp (per m s k) ((e : Int) + a)) :: w
      else w := by
  rw [actW_cons, ite_eq_left rfl]

theorem red_actW {m s : Nat} (k : Bool) (a : Int) {w : List (Bool × Nat)} (h : Red m s w) :
    Red m s (actW m s k a w) := by
  by_cases hw : ∀ y, w.head? = some y → y.1 ≠ k
  · rw [actW_ne k a hw]
    by_cases h0 : 0 < rexp (per m s k) a
    · rw [ite_eq_left h0]; exact ⟨h0, rexp_lt h0, hw, h⟩
    · rw [ite_eq_right h0]; exact h
  · cases w with
    | nil => exact absurd (fun y hy => by simp at hy) hw
    | cons x w =>
      have hx : x.1 = k := by
        apply Classical.byContradiction
        intro hne
        apply hw
        intro y hy
        simp only [List.head?_cons, Option.some.injEq] at hy
        rw [← hy]; exact hne
      rw [actW_cons, ite_eq_left hx]
      by_cases h0 : 0 < rexp (per m s k) ((x.2 : Int) + a)
      · rw [ite_eq_left h0]
        exact ⟨h0, rexp_lt h0, fun y hy => by rw [← hx]; exact h.2.2.1 y hy, h.2.2.2⟩
      · rw [ite_eq_right h0]; exact h.2.2.2

theorem actW_zero {m s : Nat} (k : Bool) {w : List (Bool × Nat)} (h : Red m s w) :
    actW m s k 0 w = w := by
  cases w with
  | nil => show (if 0 < rexp (per m s k) 0 then _ else _) = _; rw [rexp_zero]; rfl
  | cons x w =>
    rw [actW_cons]
    by_cases hx : x.1 = k
    · have h2 : x.2 < per m s k := by rw [← hx]; exact h.2.1
      rw [ite_eq_left hx, Int.add_zero, rexp_natCast h2, ite_eq_left h.1, ← hx]
    · rw [ite_eq_right hx, rexp_zero]; rfl

theorem actW_add {m s : Nat} (k : Bool) (a b : Int) {w : List (Bool × Nat)} (h : Red m s w) :
    actW m s k b (actW m s k a w) = actW m s k (a + b) w := by
  by_cases hw : ∀ y, w.head? = some y → y.1 ≠ k
  · rw [actW_ne k a hw, actW_ne k (a + b) hw]
    by_cases h0 : 0 < rexp (per m s k) a
    · rw [ite_eq_left h0, actW_eq, rexp_add_left]
    · rw [ite_eq_right h0, actW_ne k b hw]
      have h1 := rexp_add_left (per m s k) a b
      rw [show rexp (per m s k) a = 0 by omega] at h1
      rw [show ((0 : Nat) : Int) + b = b by omega] at h1
      rw [h1]
  · cases w with
    | nil => exact absurd (fun y hy => by simp at hy) hw
    | cons x w' =>
      have hx : x.1 = k := by
        apply Classical.byContradiction
        intro hne
        apply hw
        intro y hy
        simp only [List.head?_cons, Option.some.injEq] at hy
        rw [← hy]; exact hne
      obtain ⟨k', e⟩ := x
      dsimp only at hx
      subst hx
      have hw' : ∀ y, w'.head? = some y → y.1 ≠ k' := h.2.2.1
      rw [actW_eq, actW_eq]
      by_cases h0 : 0 < rexp (per m s k') ((e : Int) + a)
      · rw [ite_eq_left h0, actW_eq, rexp_add_left, Int.add_assoc]
      · rw [ite_eq_right h0, actW_ne k' b hw']
        have h1 := rexp_add_left (per m s k') ((e : Int) + a) b
        rw [show rexp (per m s k') ((e : Int) + a) = 0 by omega] at h1
        rw [show ((0 : Nat) : Int) + b = b by omega, Int.add_assoc] at h1
        rw [h1]

theorem actW_congr {m s : Nat} (k : Bool) {a b : Int}
    (h : a % (per m s k : Int) = b % (per m s k : Int)) (w : List (Bool × Nat)) :
    actW m s k a w = actW m s k b w := by
  have h1 : rexp (per m s k) a = rexp (per m s k) b := rexp_congr h
  cases w with
  | nil => show (if 0 < rexp (per m s k) a then _ else _) =
             (if 0 < rexp (per m s k) b then _ else _)
           rw [h1]
  | cons x w =>
    have h2 : rexp (per m s k) ((x.2 : Int) + a) = rexp (per m s k) ((x.2 : Int) + b) := by
      apply rexp_congr
      rw [Int.add_emod, h, ← Int.add_emod]
    rw [actW_cons, actW_cons, h1, h2]

/-! ### The elements -/

/-- An element of the free product `⟨H, V | H^m = V^s = 1⟩` of two cyclic groups, in normal
form: the reduced word of its syllables, the last syllable first. -/
structure FP (m s : Nat) where
  /-- The syllables `(kind, exponent)`, the last syllable first. -/
  word : List (Bool × Nat)
  /-- The word is reduced. -/
  red : Red m s word

namespace FP

variable {m s : Nat}

theorem ext' {g h : FP m s} (e : g.word = h.word) : g = h := by
  obtain ⟨w, hw⟩ := g
  obtain ⟨w', hw'⟩ := h
  dsimp only at e
  subst e
  rfl

instance : DecidableEq (FP m s) := fun g h =>
  if e : g.word = h.word then isTrue (ext' e) else isFalse (fun e' => e (by rw [e']))

/-- The identity: the empty word. -/
def one : FP m s := ⟨[], trivial⟩

/-- Right multiplication by a power of a generator: `g.act true a = g H^a` and
`g.act false a = g V^a`. -/
def act (g : FP m s) (k : Bool) (a : Int) : FP m s := ⟨actW m s k a g.word, red_actW k a g.red⟩

/-- The number of syllables. -/
def len (g : FP m s) : Nat := g.word.length

/-- The last syllable, if there is one. -/
def last (g : FP m s) : Option (Bool × Nat) := g.word.head?

/-- The element ends with a syllable of the kind `k`. -/
def ends (g : FP m s) (k : Bool) : Prop := ∃ e, g.last = some (k, e)

instance (g : FP m s) (k : Bool) : Decidable (g.ends k) :=
  match h : g.last with
  | none => isFalse (by rintro ⟨e, he⟩; rw [h] at he; cases he)
  | some (k', e) =>
    if hk : k' = k then isTrue ⟨e, by rw [h, hk]⟩
    else isFalse (by rintro ⟨e', he⟩; rw [h] at he; cases he; exact hk rfl)

theorem not_ends_iff (g : FP m s) (k : Bool) :
    ¬ g.ends k ↔ ∀ y, g.word.head? = some y → y.1 ≠ k := by
  constructor
  · intro h y hy e
    exact h ⟨y.2, by unfold last; rw [hy, ← e]⟩
  · rintro h ⟨e, he⟩
    exact h (k, e) he rfl

theorem act_zero (g : FP m s) (k : Bool) : g.act k 0 = g := ext' (actW_zero k g.red)

theorem act_add (g : FP m s) (k : Bool) (a b : Int) : (g.act k a).act k b = g.act k (a + b) :=
  ext' (actW_add k a b g.red)

theorem act_congr (g : FP m s) (k : Bool) {a b : Int}
    (h : a % (per m s k : Int) = b % (per m s k : Int)) : g.act k a = g.act k b :=
  ext' (actW_congr k h g.word)

theorem act_of_dvd (g : FP m s) (k : Bool) {a : Int} (h : (per m s k : Int) ∣ a) :
    g.act k a = g := by
  rw [act_congr g k (b := 0) (by rw [Int.emod_eq_zero_of_dvd h, Int.zero_emod]), act_zero]

/-- If `g` does not end with a syllable of the kind `k` and the period does not divide `a`,
the word of `g.act k a` is the word of `g` with one more syllable. -/
theorem word_act_of_not_ends (g : FP m s) (k : Bool) {a : Int} (h : ¬ g.ends k)
    (hp : 0 < per m s k) (ha : ¬ (per m s k : Int) ∣ a) :
    (g.act k a).word = (k, rexp (per m s k) a) :: g.word := by
  show actW m s k a g.word = _
  rw [actW_ne k a ((not_ends_iff g k).mp h), ite_eq_left]
  have := rexp_eq_zero_iff hp a
  omega

theorem len_act_of_not_ends (g : FP m s) (k : Bool) {a : Int} (h : ¬ g.ends k)
    (hp : 0 < per m s k) (ha : ¬ (per m s k : Int) ∣ a) : (g.act k a).len = g.len + 1 := by
  unfold len
  rw [word_act_of_not_ends g k h hp ha]
  rfl

theorem ends_act_of_not_ends (g : FP m s) (k : Bool) {a : Int} (h : ¬ g.ends k)
    (hp : 0 < per m s k) (ha : ¬ (per m s k : Int) ∣ a) : (g.act k a).ends k :=
  ⟨rexp (per m s k) a, by unfold last; rw [word_act_of_not_ends g k h hp ha]; rfl⟩

/-- An element that ends with a syllable of the kind `k` is `g'.act k e` for an element `g'`
with one syllable less that does not end with such a syllable, where `e` is the exponent of the
last syllable. -/
theorem exists_of_last (g : FP m s) {k : Bool} {e : Nat} (h : g.last = some (k, e)) :
    ∃ g' : FP m s, ¬ g'.ends k ∧ 0 < e ∧ e < per m s k ∧ g'.act k e = g ∧
      g.act k (-(e : Int)) = g' ∧ g.len = g'.len + 1 := by
  obtain ⟨w, hw⟩ := g
  cases w with
  | nil => cases h
  | cons x w' =>
    have hx : x = (k, e) := by
      unfold last at h
      simpa using h
    subst hx
    have hne : ∀ y, w'.head? = some y → y.1 ≠ k := hw.2.2.1
    have he : e < per m s k := hw.2.1
    refine ⟨⟨w', hw.2.2.2⟩, (not_ends_iff _ k).mpr hne, hw.1, he, ext' ?_, ext' ?_, rfl⟩
    · show actW m s k e w' = (k, e) :: w'
      rw [actW_ne k _ hne, rexp_natCast he, ite_eq_left hw.1]
    · show actW m s k (-(e : Int)) ((k, e) :: w') = w'
      rw [actW_eq, show (e : Int) + -(e : Int) = 0 by omega, rexp_zero]
      rfl

theorem exists_of_ends (g : FP m s) {k : Bool} (h : g.ends k) :
    ∃ (g' : FP m s) (e : Nat), ¬ g'.ends k ∧ 0 < e ∧ e < per m s k ∧ g'.act k e = g ∧
      g.len = g'.len + 1 := by
  obtain ⟨e, he⟩ := h
  obtain ⟨g', h1, h2, h3, h4, _, h6⟩ := exists_of_last g he
  exact ⟨g', e, h1, h2, h3, h4, h6⟩

/-- Multiplication by a power of a generator adds at most one syllable. -/
theorem len_act_le (g : FP m s) (k : Bool) (a : Int) : (g.act k a).len ≤ g.len + 1 := by
  by_cases h : g.ends k
  · obtain ⟨g', e, h1, _, _, h4, h5⟩ := exists_of_ends g h
    rw [← h4, act_add]
    have : (g'.act k ((e : Int) + a)).word.length ≤ g'.word.length + 1 := by
      show (actW m s k _ g'.word).length ≤ _
      rw [actW_ne k _ ((not_ends_iff g' k).mp h1)]
      split
      · exact Nat.le_refl _
      · exact Nat.le_succ _
    rw [← h4] at h5
    unfold len at h5 ⊢
    omega
  · show (actW m s k a g.word).length ≤ g.word.length + 1
    rw [actW_ne k a ((not_ends_iff g k).mp h)]
    split
    · exact Nat.le_refl _
    · exact Nat.le_succ _

/-- If `g` ends with a syllable of the kind `k`, multiplication by a power of the same
generator does not add a syllable; if the number of syllables stays the same, the product ends
with a syllable of the kind `k`. -/
theorem len_act_of_ends (g : FP m s) {k : Bool} (a : Int) (h : g.ends k) :
    (g.act k a).len ≤ g.len ∧ ((g.act k a).len = g.len → (g.act k a).ends k) := by
  obtain ⟨g', e, h1, h2, h3, h4, h5⟩ := exists_of_ends g h
  have hp : 0 < per m s k := by omega
  rw [← h4, act_add]
  rw [← h4] at h5
  by_cases hd : (per m s k : Int) ∣ (e : Int) + a
  · rw [act_of_dvd g' k hd]
    exact ⟨by omega, fun e' => by omega⟩
  · have := len_act_of_not_ends g' k h1 hp hd
    exact ⟨by omega, fun _ => ends_act_of_not_ends g' k h1 hp hd⟩

theorem len_one : (one : FP m s).len = 0 := rfl

theorem not_ends_one (k : Bool) : ¬ (one : FP m s).ends k := by
  rintro ⟨e, he⟩
  cases he

theorem eq_one_of_len (g : FP m s) (h : g.len = 0) : g = one :=
  ext' (List.eq_nil_of_length_eq_zero h)

/-- An element ends with at most one kind of syllable. -/
theorem ends_unique (g : FP m s) {k k' : Bool} (h : g.ends k) (h' : g.ends k') : k = k' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  rw [he] at he'
  cases he'
  rfl

/-- An element with at least one syllable that does not end with a syllable of the kind `k`
ends with a syllable of the other kind. -/
theorem ends_not_of_not_ends (g : FP m s) {k : Bool} (h : ¬ g.ends k) (hl : 0 < g.len) :
    g.ends (!k) := by
  obtain ⟨w, hw⟩ := g
  cases w with
  | nil => exact absurd hl (Nat.lt_irrefl 0)
  | cons x w' =>
    refine ⟨x.2, ?_⟩
    have : x.1 ≠ k := (not_ends_iff _ k).mp h x rfl
    have e : (!k) = x.1 := by
      cases k <;> cases hx : x.1 <;> simp_all
    show some x = some (!k, x.2)
    rw [e]

/-! ### Powers of `H` and of `V` -/

/-- `g H^a`. -/
def hz (g : FP m s) (a : Int) : FP m s := g.act true a

/-- `g V^b`. -/
def vz (g : FP m s) (b : Int) : FP m s := g.act false b

/-- The element ends with a power of `H`. -/
def endsH (g : FP m s) : Prop := g.ends true

/-- The element ends with a power of `V`. -/
def endsV (g : FP m s) : Prop := g.ends false

instance (g : FP m s) : Decidable g.endsH := inferInstanceAs (Decidable (g.ends true))

instance (g : FP m s) : Decidable g.endsV := inferInstanceAs (Decidable (g.ends false))

theorem hz_zero (g : FP m s) : g.hz 0 = g := act_zero g true

theorem vz_zero (g : FP m s) : g.vz 0 = g := act_zero g false

theorem hz_add (g : FP m s) (a b : Int) : (g.hz a).hz b = g.hz (a + b) := act_add g true a b

theorem vz_add (g : FP m s) (a b : Int) : (g.vz a).vz b = g.vz (a + b) := act_add g false a b

theorem hz_of_dvd (g : FP m s) {a : Int} (h : (m : Int) ∣ a) : g.hz a = g := act_of_dvd g true h

theorem vz_of_dvd (g : FP m s) {b : Int} (h : (s : Int) ∣ b) : g.vz b = g := act_of_dvd g false h

theorem hz_self (g : FP m s) : g.hz m = g := hz_of_dvd g (Int.dvd_refl _)

theorem vz_self (g : FP m s) : g.vz s = g := vz_of_dvd g (Int.dvd_refl _)

/-- `g H^a H^b = g` if `m` divides `a + b`. -/
theorem hz_hz_of_dvd (g : FP m s) {a b : Int} (h : (m : Int) ∣ a + b) : (g.hz a).hz b = g := by
  rw [hz_add, hz_of_dvd g h]

theorem vz_vz_of_dvd (g : FP m s) {a b : Int} (h : (s : Int) ∣ a + b) : (g.vz a).vz b = g := by
  rw [vz_add, vz_of_dvd g h]

/-- If `g H^a = h`, then `g = h H^(-a)`. -/
theorem eq_hz_neg {g h : FP m s} {a : Int} (e : g.hz a = h) : g = h.hz (-a) := by
  rw [← e, hz_add, Int.add_right_neg, hz_zero]

theorem eq_vz_neg {g h : FP m s} {b : Int} (e : g.vz b = h) : g = h.vz (-b) := by
  rw [← e, vz_add, Int.add_right_neg, vz_zero]

theorem len_hz (g : FP m s) {a : Int} (h : ¬ g.endsH) (hm : 0 < m) (ha : ¬ (m : Int) ∣ a) :
    (g.hz a).len = g.len + 1 := len_act_of_not_ends g true h hm ha

theorem len_vz (g : FP m s) {b : Int} (h : ¬ g.endsV) (hs : 0 < s) (hb : ¬ (s : Int) ∣ b) :
    (g.vz b).len = g.len + 1 := len_act_of_not_ends g false h hs hb

theorem endsH_hz (g : FP m s) {a : Int} (h : ¬ g.endsH) (hm : 0 < m) (ha : ¬ (m : Int) ∣ a) :
    (g.hz a).endsH := ends_act_of_not_ends g true h hm ha

theorem endsV_vz (g : FP m s) {b : Int} (h : ¬ g.endsV) (hs : 0 < s) (hb : ¬ (s : Int) ∣ b) :
    (g.vz b).endsV := ends_act_of_not_ends g false h hs hb

theorem len_hz_le (g : FP m s) (a : Int) : (g.hz a).len ≤ g.len + 1 := len_act_le g true a

theorem len_vz_le (g : FP m s) (b : Int) : (g.vz b).len ≤ g.len + 1 := len_act_le g false b

theorem len_hz_of_endsH (g : FP m s) (a : Int) (h : g.endsH) :
    (g.hz a).len ≤ g.len ∧ ((g.hz a).len = g.len → (g.hz a).endsH) := len_act_of_ends g a h

theorem len_vz_of_endsV (g : FP m s) (b : Int) (h : g.endsV) :
    (g.vz b).len ≤ g.len ∧ ((g.vz b).len = g.len → (g.vz b).endsV) := len_act_of_ends g b h

theorem not_endsV_of_endsH {g : FP m s} (h : g.endsH) : ¬ g.endsV := fun h' =>
  absurd (ends_unique g h h') (by decide)

theorem not_endsH_of_endsV {g : FP m s} (h : g.endsV) : ¬ g.endsH := fun h' =>
  absurd (ends_unique g h' h) (by decide)

theorem endsV_of_not_endsH {g : FP m s} (h : ¬ g.endsH) (hl : 0 < g.len) : g.endsV :=
  ends_not_of_not_ends g h hl

theorem endsH_of_not_endsV {g : FP m s} (h : ¬ g.endsV) (hl : 0 < g.len) : g.endsH :=
  ends_not_of_not_ends g h hl

/-- An element that ends with a power of `H` is `g' H^e` with `0 < e < m`, where `g'` has one
syllable less and does not end with a power of `H`. -/
theorem exists_of_endsH (g : FP m s) (h : g.endsH) :
    ∃ (g' : FP m s) (e : Nat), ¬ g'.endsH ∧ 0 < e ∧ e < m ∧ g'.hz e = g ∧ g.len = g'.len + 1 :=
  exists_of_ends g h

theorem exists_of_endsV (g : FP m s) (h : g.endsV) :
    ∃ (g' : FP m s) (e : Nat), ¬ g'.endsV ∧ 0 < e ∧ e < s ∧ g'.vz e = g ∧ g.len = g'.len + 1 :=
  exists_of_ends g h

/-- The decomposition of an element with a given last syllable `H^e`. -/
theorem of_last_H (g : FP m s) {e : Nat} (h : g.last = some (true, e)) :
    ¬ (g.hz (-(e : Int))).endsH ∧ 0 < e ∧ e < m ∧ (g.hz (-(e : Int))).hz e = g ∧
      g.len = (g.hz (-(e : Int))).len + 1 := by
  obtain ⟨g', h1, h2, h3, h4, h5, h6⟩ := exists_of_last g h
  have h5' : g.hz (-(e : Int)) = g' := h5
  rw [h5']
  exact ⟨h1, h2, h3, h4, h6⟩

/-- The decomposition of an element with a given last syllable `V^e`. -/
theorem of_last_V (g : FP m s) {e : Nat} (h : g.last = some (false, e)) :
    ¬ (g.vz (-(e : Int))).endsV ∧ 0 < e ∧ e < s ∧ (g.vz (-(e : Int))).vz e = g ∧
      g.len = (g.vz (-(e : Int))).len + 1 := by
  obtain ⟨g', h1, h2, h3, h4, h5, h6⟩ := exists_of_last g h
  have h5' : g.vz (-(e : Int)) = g' := h5
  rw [h5']
  exact ⟨h1, h2, h3, h4, h6⟩

end FP

end Tiling.Rect2
