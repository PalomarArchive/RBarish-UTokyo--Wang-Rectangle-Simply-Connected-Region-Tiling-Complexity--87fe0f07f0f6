module

public import Tiling.Rect2.FreeProd
public import Tiling.Topo.Potential
import Lean.Elab.Tactic.Omega

/-!
# The free product of two finite cyclic groups: the group laws

The elements of `⟨H, V | H^m = V^s = 1⟩` are represented by their normal forms (`FP m s`, see
`Tiling.Rect2.FreeProd`). The product `g h` is obtained by letting the syllables of `h` act on
`g` from the right, the first syllable first (`FP.mul`); the inverse of `x₁ ⋯ x_k` is
`x_k⁻¹ ⋯ x₁⁻¹` (`FP.inv`). The group laws follow from one fact: the right action of a power of a
generator commutes with the multiplication from the left (`FP.mul_act`). In particular the right
multiplications `g ↦ g H^a` and `g ↦ g V^b` are the products with `H^a` and `V^b`
(`FP.hz_eq_mul`, `FP.vz_eq_mul`), and `fpGroup m s` is the group as a value of `Topo.Group`.

For arguments by symmetry the file also contains the exchange of the two generators, an
isomorphism from `⟨H, V | H^m = V^s = 1⟩` onto `⟨H, V | H^s = V^m = 1⟩` that maps `H` to `V` and
`V` to `H` (`FP.swap`). It preserves the number of syllables and exchanges the kinds of the
syllables.
-/

@[expose] public section

namespace Tiling.Rect2

namespace FP

variable {m s : Nat}

/-! ### The product -/

/-- The right action of the syllables of a word on an element; the first syllable (the last
entry of the list) acts first. -/
def actList (g : FP m s) (w : List (Bool × Nat)) : FP m s :=
  w.foldr (fun x acc => acc.act x.1 (x.2 : Int)) g

theorem actList_cons (g : FP m s) (x : Bool × Nat) (w : List (Bool × Nat)) :
    g.actList (x :: w) = (g.actList w).act x.1 (x.2 : Int) := rfl

/-- The product `g h` of two elements. -/
def mul (g h : FP m s) : FP m s := g.actList h.word

/-- The element with the reduced word `x :: w` is the element with the word `w` multiplied by
the syllable `x`. -/
theorem mk_cons {x : Bool × Nat} {w : List (Bool × Nat)} (h : Red m s (x :: w)) :
    (⟨x :: w, h⟩ : FP m s) = (⟨w, h.2.2.2⟩ : FP m s).act x.1 (x.2 : Int) := by
  apply ext'
  show x :: w = actW m s x.1 (x.2 : Int) w
  rw [actW_ne x.1 _ (fun y hy => h.2.2.1 y hy), rexp_natCast h.2.1, ite_eq_left h.1]

/-- The syllables of a reduced word, acting on `1`, give the element with this word. -/
theorem one_actList : ∀ (w : List (Bool × Nat)) (hw : Red m s w),
    (one : FP m s).actList w = ⟨w, hw⟩
  | [], _ => rfl
  | x :: w, hw => by
    rw [actList_cons, one_actList w hw.2.2.2, ← mk_cons hw]

theorem one_mul (g : FP m s) : mul one g = g := one_actList g.word g.red

theorem mul_one (g : FP m s) : mul g one = g := rfl

/-- The action of a power of a generator whose reduced exponent is `0` changes nothing. -/
theorem act_eq_self {k : Bool} {a : Int} (h : rexp (per m s k) a = 0) (g : FP m s) :
    g.act k a = g := by
  by_cases hp : per m s k = 0
  · obtain ⟨w, hw⟩ := g
    apply ext'
    show actW m s k a w = w
    have hne : ∀ y, w.head? = some y → y.1 ≠ k := by
      intro y hy e
      cases w with
      | nil => cases hy
      | cons x w =>
        simp only [List.head?_cons, Option.some.injEq] at hy
        subst hy
        have := hw.2.1
        rw [e, hp] at this
        omega
    rw [actW_ne k a hne, h]
    exact ite_eq_right (Nat.lt_irrefl 0)
  · exact act_of_dvd g k ((rexp_eq_zero_iff (by omega) a).mp h)

theorem mul_act_of_not_ends (g h : FP m s) {k : Bool} (hk : ¬ h.ends k) (a : Int) :
    mul g (h.act k a) = (mul g h).act k a := by
  have hw : (h.act k a).word =
      if 0 < rexp (per m s k) a then (k, rexp (per m s k) a) :: h.word else h.word :=
    actW_ne k a ((not_ends_iff h k).mp hk)
  by_cases h0 : 0 < rexp (per m s k) a
  · rw [ite_eq_left h0] at hw
    show g.actList (h.act k a).word = _
    rw [hw, actList_cons]
    apply act_congr
    have hp : 0 < per m s k := by have := rexp_lt h0; omega
    show ((rexp (per m s k) a : Nat) : Int) % (per m s k : Int) = a % (per m s k : Int)
    rw [rexp_cast hp, Int.emod_emod]
  · rw [ite_eq_right h0] at hw
    show g.actList (h.act k a).word = _
    rw [hw, act_eq_self (by omega)]
    rfl

/-- **The right action commutes with the multiplication from the left**:
`g (h X^a) = (g h) X^a` for a generator `X`. -/
theorem mul_act (g h : FP m s) (k : Bool) (a : Int) :
    mul g (h.act k a) = (mul g h).act k a := by
  by_cases hk : h.ends k
  · obtain ⟨h', e, h1, _, _, h4, _⟩ := exists_of_ends h hk
    rw [← h4, act_add, mul_act_of_not_ends g h' h1, mul_act_of_not_ends g h' h1, act_add]
  · exact mul_act_of_not_ends g h hk a

/-- Induction on elements: every element is obtained from `1` by right multiplications with
powers of the generators. -/
theorem induction_on {P : FP m s → Prop} (h1 : P one)
    (h2 : ∀ (g : FP m s) (k : Bool) (e : Nat), P g → P (g.act k e)) : ∀ g, P g := by
  intro g
  obtain ⟨w, hw⟩ := g
  induction w with
  | nil => exact h1
  | cons x w ih => rw [mk_cons hw]; exact h2 _ _ _ (ih hw.2.2.2)

theorem mul_assoc (g h k : FP m s) : mul (mul g h) k = mul g (mul h k) := by
  revert k
  apply induction_on
  · rfl
  · intro k x e ih
    rw [mul_act, mul_act, mul_act, ih]

/-! ### The inverse -/

/-- The inverse of the element with the reduced word `w`: the inverses of the syllables in the
reverse order. -/
def invW : List (Bool × Nat) → FP m s
  | [] => one
  | x :: w => mul (one.act x.1 (-(x.2 : Int))) (invW w)

/-- The inverse of an element. -/
def inv (g : FP m s) : FP m s := invW g.word

theorem mul_inv (g : FP m s) : mul g (inv g) = one := by
  obtain ⟨w, hw⟩ := g
  show mul ⟨w, hw⟩ (invW w) = one
  induction w with
  | nil => rfl
  | cons x w ih =>
    show mul ⟨x :: w, hw⟩ (mul (one.act x.1 (-(x.2 : Int))) (invW w)) = one
    rw [← mul_assoc, mul_act, mul_one, mk_cons hw, act_add, Int.add_right_neg, act_zero]
    exact ih hw.2.2.2

theorem inv_mul (g : FP m s) : mul (inv g) g = one := by
  obtain ⟨w, hw⟩ := g
  show mul (invW w) ⟨w, hw⟩ = one
  induction w with
  | nil => rfl
  | cons x w ih =>
    show mul (mul (one.act x.1 (-(x.2 : Int))) (invW w)) ⟨x :: w, hw⟩ = one
    rw [mk_cons hw, mul_act, mul_assoc, ih hw.2.2.2, mul_one, act_add, Int.add_left_neg,
      act_zero]

/-- Cancellation of a common factor on the left. -/
theorem mul_left_cancel {g h h' : FP m s} (e : mul g h = mul g h') : h = h' := by
  have := congrArg (mul (inv g)) e
  rw [← mul_assoc, ← mul_assoc, inv_mul, one_mul, one_mul] at this
  exact this

/-- Cancellation of a common factor on the right. -/
theorem mul_right_cancel {g g' h : FP m s} (e : mul g h = mul g' h) : g = g' := by
  have := congrArg (fun x => mul x (inv h)) e
  rw [mul_assoc, mul_assoc, mul_inv, mul_one, mul_one] at this
  exact this

/-- The group `⟨H, V | H^m = V^s = 1⟩` as a value of `Topo.Group`. -/
def fpGroup (m s : Nat) : Topo.Group (FP m s) where
  mul := mul
  one := one
  inv := inv
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  inv_mul := inv_mul
  mul_inv := mul_inv

/-! ### Right multiplications by powers of the generators -/

theorem mul_hz (g h : FP m s) (a : Int) : mul g (h.hz a) = (mul g h).hz a := mul_act g h true a

theorem mul_vz (g h : FP m s) (b : Int) : mul g (h.vz b) = (mul g h).vz b := mul_act g h false b

/-- `g H^a` is the product of `g` and `H^a`. -/
theorem hz_eq_mul (g : FP m s) (a : Int) : g.hz a = mul g (one.hz a) := by
  rw [mul_hz, mul_one]

/-- `g V^b` is the product of `g` and `V^b`. -/
theorem vz_eq_mul (g : FP m s) (b : Int) : g.vz b = mul g (one.vz b) := by
  rw [mul_vz, mul_one]

theorem act_eq_mul (g : FP m s) (k : Bool) (a : Int) : g.act k a = mul g (one.act k a) := by
  rw [mul_act, mul_one]

/-- The right action of a power of a generator is injective. -/
theorem act_inj {g g' : FP m s} {k : Bool} {a : Int} (e : g.act k a = g'.act k a) : g = g' := by
  have := congrArg (fun x => x.act k (-a)) e
  rw [act_add, act_add, Int.add_right_neg, act_zero, act_zero] at this
  exact this

/-- If `g H^a = g`, then `m` divides `a` (for `m > 0`). -/
theorem dvd_of_hz_eq {g : FP m s} {a : Int} (hm : 0 < m) (e : g.hz a = g) : (m : Int) ∣ a := by
  apply Classical.byContradiction
  intro hd
  have e' : one.hz a = (one : FP m s) := by
    have := congrArg (mul (inv g)) e
    rw [mul_hz, inv_mul] at this
    exact this
  have := len_hz (one : FP m s) (not_ends_one true) hm hd
  rw [e', len_one] at this
  omega

/-- If `g V^b = g`, then `s` divides `b` (for `s > 0`). -/
theorem dvd_of_vz_eq {g : FP m s} {b : Int} (hs : 0 < s) (e : g.vz b = g) : (s : Int) ∣ b := by
  apply Classical.byContradiction
  intro hd
  have e' : one.vz b = (one : FP m s) := by
    have := congrArg (mul (inv g)) e
    rw [mul_vz, inv_mul] at this
    exact this
  have := len_vz (one : FP m s) (not_ends_one false) hs hd
  rw [e', len_one] at this
  omega

theorem hz_eq_hz_iff {g : FP m s} {a b : Int} (hm : 0 < m) :
    g.hz a = g.hz b ↔ (m : Int) ∣ b - a := by
  constructor
  · intro e
    apply dvd_of_hz_eq (g := g.hz a) hm
    rw [hz_add, show a + (b - a) = b by omega, e]
  · intro h
    rw [show b = a + (b - a) by omega, ← hz_add, hz_of_dvd _ h]

theorem vz_eq_vz_iff {g : FP m s} {a b : Int} (hs : 0 < s) :
    g.vz a = g.vz b ↔ (s : Int) ∣ b - a := by
  constructor
  · intro e
    apply dvd_of_vz_eq (g := g.vz a) hs
    rw [vz_add, show a + (b - a) = b by omega, e]
  · intro h
    rw [show b = a + (b - a) by omega, ← vz_add, vz_of_dvd _ h]

/-! ### The exchange of the generators -/

theorem per_not (k : Bool) : per s m (!k) = per m s k := by cases k <;> rfl

/-- The word with the kinds of all syllables exchanged. -/
def swapW (w : List (Bool × Nat)) : List (Bool × Nat) := w.map (fun x => (!x.1, x.2))

theorem red_swapW : ∀ {w : List (Bool × Nat)}, Red m s w → Red s m (swapW w)
  | [], _ => trivial
  | x :: w, h => by
    refine ⟨h.1, ?_, ?_, red_swapW h.2.2.2⟩
    · show x.2 < per s m (!x.1)
      rw [per_not]; exact h.2.1
    · intro y hy
      cases w with
      | nil => cases hy
      | cons z w =>
        have hz := h.2.2.1 z rfl
        simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hy
        subst hy
        dsimp only
        intro e
        apply hz
        cases h1 : z.1 <;> cases h2 : x.1 <;> rw [h1, h2] at e <;> simp_all

/-- The exchange of the generators: the isomorphism from `⟨H, V | H^m = V^s = 1⟩` onto
`⟨H, V | H^s = V^m = 1⟩` that maps `H` to `V` and `V` to `H`. -/
def swap (g : FP m s) : FP s m := ⟨swapW g.word, red_swapW g.red⟩

theorem swapW_swapW (w : List (Bool × Nat)) : swapW (swapW w) = w := by
  unfold swapW
  rw [List.map_map]
  conv => rhs; rw [← List.map_id w]
  apply List.map_congr_left
  intro x _
  simp

theorem swap_swap (g : FP m s) : swap (swap g) = g := ext' (swapW_swapW g.word)

theorem swapW_actW (k : Bool) (a : Int) (w : List (Bool × Nat)) :
    swapW (actW m s k a w) = actW s m (!k) a (swapW w) := by
  cases w with
  | nil =>
    show swapW (if 0 < rexp (per m s k) a then [(k, rexp (per m s k) a)] else []) =
      (if 0 < rexp (per s m (!k)) a then [(!k, rexp (per s m (!k)) a)] else [])
    rw [per_not]
    by_cases h0 : 0 < rexp (per m s k) a
    · rw [ite_eq_left h0, ite_eq_left h0]; rfl
    · rw [ite_eq_right h0, ite_eq_right h0]; rfl
  | cons x w =>
    show swapW (actW m s k a (x :: w)) = actW s m (!k) a ((!x.1, x.2) :: swapW w)
    rw [actW_cons, actW_cons, per_not]
    dsimp only
    by_cases hx : x.1 = k
    · have hx' : (!x.1) = !k := by rw [hx]
      rw [ite_eq_left hx, ite_eq_left hx']
      by_cases h0 : 0 < rexp (per m s k) ((x.2 : Int) + a)
      · rw [ite_eq_left h0, ite_eq_left h0]; rfl
      · rw [ite_eq_right h0, ite_eq_right h0]
    · have hx' : ¬ (!x.1) = !k := by
        intro e; apply hx
        cases h1 : x.1 <;> cases h2 : k <;> rw [h1, h2] at e <;> simp_all
      rw [ite_eq_right hx, ite_eq_right hx']
      by_cases h0 : 0 < rexp (per m s k) a
      · rw [ite_eq_left h0, ite_eq_left h0]; rfl
      · rw [ite_eq_right h0, ite_eq_right h0]; rfl

/-- The exchange of the generators maps `g X^a` to `swap(g) Y^a`, where `Y` is the generator of
the other kind. -/
theorem swap_act (g : FP m s) (k : Bool) (a : Int) : swap (g.act k a) = (swap g).act (!k) a :=
  ext' (swapW_actW k a g.word)

theorem swap_hz (g : FP m s) (a : Int) : swap (g.hz a) = (swap g).vz a := swap_act g true a

theorem swap_vz (g : FP m s) (b : Int) : swap (g.vz b) = (swap g).hz b := swap_act g false b

theorem swap_one : swap (one : FP m s) = one := rfl

theorem len_swap (g : FP m s) : (swap g).len = g.len := by
  unfold len swap swapW
  exact List.length_map _

theorem ends_swap (g : FP m s) (k : Bool) : (swap g).ends (!k) ↔ g.ends k := by
  unfold ends last swap swapW
  dsimp only
  cases g.word with
  | nil => simp
  | cons x w =>
    simp only [List.map_cons, List.head?_cons, Option.some.injEq]
    constructor
    · rintro ⟨e, he⟩
      refine ⟨e, ?_⟩
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      dsimp only at h1 h2
      cases hx : x.1 <;> cases hk : k <;> rw [hx, hk] at h1 <;>
        simp_all [Prod.ext_iff]
    · rintro ⟨e, he⟩
      exact ⟨e, by rw [he]⟩

/-- The exchange of the generators is injective. -/
theorem swap_inj {g g' : FP m s} (e : swap g = swap g') : g = g' := by
  rw [← swap_swap g, e, swap_swap]

end FP

end Tiling.Rect2
