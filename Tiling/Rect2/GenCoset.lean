module

public import Tiling.Rect2.FreeProdGroup
import Lean.Elab.Tactic.Omega

/-!
# The tree of cosets of `⟨H, V | H^m = V^s = 1⟩`

The *nodes* are the cosets `g⟨H⟩` (*horizontal* nodes, kind `true`) and `g⟨V⟩` (*vertical*
nodes, kind `false`); the *edges* are the elements `g`, each joining the two cosets `g⟨H⟩` and
`g⟨V⟩` that contain it. A node is represented by its shortest element, which does not end with
a syllable of the kind of the node (`Node`); `nodeOf k g` is the coset of the kind `k` that
contains `g` (`FP.strip` removes the last syllable if it has the kind `k`).

The *height* of a node is its distance from the *root*, the coset of the kind `ρ` that contains
`1` (`height ρ`, `root ρ`). It is computed from the normal form: for a node with shortest element
`c` it is the number of syllables of `c`, plus one if `c` starts with a syllable of the kind
other than `ρ`, or if `c = 1` and the node is not the root. The facts about heights:

* the two nodes that contain an element have heights that differ by one (`height_adj`);
* a node of positive height has exactly one element that joins it to a node of smaller height,
  namely its shortest element (`IsLow`, `isLow_iff`, `isLow_unique`, `isLow_rep`); all its other
  elements join it to nodes of larger height; on the coset `g⟨H⟩` the low element is
  `g H^(-e)`, where `H^e` is the last syllable of `g` (`lastExp`, `isLow_hz_iff_lastExp`);
* the heights of the nodes of the kind `ρ` are even and the others are odd (`height_parity`);
* the height is the distance from the root: there is a walk of this length from the root, every
  walk from the root is at least as long (`exists_walk`, `height_le_length`), and every node other
  than the root has exactly one neighbor of smaller height (`lower_unique`).
-/

@[expose] public section

namespace Tiling.Rect2

namespace FP

variable {m s : Nat}

/-! ### The shortest element of a coset -/

/-- The word without its last syllable if this syllable has the kind `k`. -/
def stripW (k : Bool) : List (Bool × Nat) → List (Bool × Nat)
  | [] => []
  | x :: w => if x.1 = k then w else x :: w

theorem stripW_cons (k : Bool) (x : Bool × Nat) (w : List (Bool × Nat)) :
    stripW k (x :: w) = if x.1 = k then w else x :: w := rfl

theorem red_stripW (k : Bool) {w : List (Bool × Nat)} (h : Red m s w) : Red m s (stripW k w) := by
  cases w with
  | nil => trivial
  | cons x w =>
    rw [stripW_cons]
    by_cases hx : x.1 = k
    · rw [ite_eq_left hx]; exact h.2.2.2
    · rw [ite_eq_right hx]; exact h

/-- The shortest element of the coset `g⟨X⟩`, where `X` is the generator of the kind `k`: the
element `g` without its last syllable if this syllable is a power of `X`. -/
def strip (k : Bool) (g : FP m s) : FP m s := ⟨stripW k g.word, red_stripW k g.red⟩

theorem not_ends_strip (k : Bool) (g : FP m s) : ¬ (strip k g).ends k := by
  obtain ⟨w, hw⟩ := g
  rw [not_ends_iff]
  show ∀ y, (stripW k w).head? = some y → y.1 ≠ k
  intro y hy
  cases w with
  | nil => cases hy
  | cons x w =>
    rw [stripW_cons] at hy
    by_cases hx : x.1 = k
    · rw [ite_eq_left hx] at hy
      rw [← hx]
      exact hw.2.2.1 y hy
    · rw [ite_eq_right hx] at hy
      simp only [List.head?_cons, Option.some.injEq] at hy
      rw [← hy]
      exact hx

theorem strip_of_not_ends {k : Bool} {g : FP m s} (h : ¬ g.ends k) : strip k g = g := by
  obtain ⟨w, hw⟩ := g
  apply ext'
  show stripW k w = w
  cases w with
  | nil => rfl
  | cons x w =>
    have hx : x.1 ≠ k := (not_ends_iff _ k).mp h x rfl
    show (if x.1 = k then w else x :: w) = x :: w
    rw [ite_eq_right hx]

theorem strip_act_of_not_ends {k : Bool} {c : FP m s} (hc : ¬ c.ends k) (b : Int) :
    strip k (c.act k b) = c := by
  have hw : (c.act k b).word =
      if 0 < rexp (per m s k) b then (k, rexp (per m s k) b) :: c.word else c.word :=
    actW_ne k b ((not_ends_iff c k).mp hc)
  by_cases h0 : 0 < rexp (per m s k) b
  · rw [ite_eq_left h0] at hw
    apply ext'
    show stripW k (c.act k b).word = c.word
    rw [hw]
    show (if k = k then c.word else _) = c.word
    rw [ite_eq_left rfl]
  · rw [act_eq_self (by omega)]
    exact strip_of_not_ends hc

/-- Every element is its shortest coset element times a power of the generator. -/
theorem exists_strip (k : Bool) (g : FP m s) : ∃ e : Nat, (strip k g).act k e = g := by
  by_cases h : g.ends k
  · obtain ⟨c, e, hc, _, _, hce, _⟩ := exists_of_ends g h
    refine ⟨e, ?_⟩
    rw [← hce, strip_act_of_not_ends hc]
  · exact ⟨0, by rw [strip_of_not_ends h]; exact act_zero g k⟩

theorem strip_act (k : Bool) (g : FP m s) (a : Int) : strip k (g.act k a) = strip k g := by
  obtain ⟨e, he⟩ := exists_strip k g
  rw [← he, act_add, strip_act_of_not_ends (not_ends_strip k g),
    strip_act_of_not_ends (not_ends_strip k g)]

theorem strip_strip (k : Bool) (g : FP m s) : strip k (strip k g) = strip k g :=
  strip_of_not_ends (not_ends_strip k g)

/-- The exponent of the last syllable if it has the kind `k`, and `0` otherwise. -/
def lastExp (k : Bool) (g : FP m s) : Nat :=
  match g.word with
  | [] => 0
  | x :: _ => if x.1 = k then x.2 else 0

/-- The shortest element of the coset `g⟨X⟩` is `g X^(-e)`, where `X^e` is the last syllable
of `g` if it is a power of `X`. -/
theorem strip_eq_act (k : Bool) (g : FP m s) : strip k g = g.act k (-(lastExp k g : Int)) := by
  obtain ⟨w, hw⟩ := g
  cases w with
  | nil =>
    show strip k ⟨[], hw⟩ = (⟨[], hw⟩ : FP m s).act k (-((0 : Nat) : Int))
    rw [show -((0 : Nat) : Int) = 0 by rfl, act_zero]
    rfl
  | cons x w =>
    obtain ⟨k', e⟩ := x
    by_cases hx : k' = k
    · subst hx
      have e1 : lastExp k' (⟨(k', e) :: w, hw⟩ : FP m s) = e := by
        show (if k' = k' then e else 0) = e
        rw [ite_eq_left rfl]
      rw [e1, mk_cons hw]
      dsimp only
      rw [act_add, Int.add_right_neg, act_zero]
      exact strip_act_of_not_ends ((not_ends_iff _ _).mpr (fun y hy => hw.2.2.1 y hy)) _
    · have e1 : lastExp k (⟨(k', e) :: w, hw⟩ : FP m s) = 0 := by
        show (if k' = k then e else 0) = 0
        rw [ite_eq_right hx]
      rw [e1, show -((0 : Nat) : Int) = 0 by rfl, act_zero]
      exact strip_of_not_ends ((not_ends_iff _ k).mpr (fun y hy => by
        simp only [List.head?_cons, Option.some.injEq] at hy
        rw [← hy]; exact hx))

/-- The kind of the first syllable, if there is one. -/
def firstKind (g : FP m s) : Option Bool := g.word.getLast?.map (·.1)

theorem firstKind_of_len {g : FP m s} (h : g.len = 0) : g.firstKind = none := by
  obtain ⟨w, hw⟩ := g
  cases w with
  | nil => rfl
  | cons x w => cases h

theorem firstKind_act_of_not_ends {c : FP m s} {k : Bool} (hc : ¬ c.ends k) {b : Int}
    (hp : 0 < per m s k) (hb : ¬ (per m s k : Int) ∣ b) :
    (c.act k b).firstKind = if c.len = 0 then some k else c.firstKind := by
  unfold firstKind len
  rw [word_act_of_not_ends c k hc hp hb]
  obtain ⟨w, hw⟩ := c
  dsimp only
  cases w with
  | nil => rfl
  | cons y l =>
    rw [List.getLast?_cons_cons, ite_eq_right (by simp)]

end FP

/-! ### Nodes -/

/-- A node of the tree of cosets: the coset `c⟨H⟩` (kind `true`) or `c⟨V⟩` (kind `false`),
given by its shortest element `c`, which does not end with a syllable of the kind of the node. -/
structure Node (m s : Nat) where
  /-- The kind: `true` for a coset of `⟨H⟩`, `false` for a coset of `⟨V⟩`. -/
  kind : Bool
  /-- The shortest element of the coset. -/
  rep : FP m s
  not_ends : ¬ rep.ends kind

variable {m s : Nat}

theorem Node.ext' {N N' : Node m s} (h1 : N.kind = N'.kind) (h2 : N.rep = N'.rep) : N = N' := by
  obtain ⟨k, c, h⟩ := N
  obtain ⟨k', c', h'⟩ := N'
  dsimp only at h1 h2
  subst h1 h2
  rfl

instance : DecidableEq (Node m s) := fun N N' =>
  if h : N.kind = N'.kind ∧ N.rep = N'.rep then isTrue (Node.ext' h.1 h.2)
  else isFalse (fun e => h ⟨by rw [e], by rw [e]⟩)

/-- The coset of the kind `k` that contains `g`. -/
def nodeOf (k : Bool) (g : FP m s) : Node m s := ⟨k, FP.strip k g, FP.not_ends_strip k g⟩

theorem nodeOf_act (k : Bool) (g : FP m s) (a : Int) : nodeOf k (g.act k a) = nodeOf k g :=
  Node.ext' rfl (FP.strip_act k g a)

theorem nodeOf_hz (g : FP m s) (a : Int) : nodeOf true (g.hz a) = nodeOf true g :=
  nodeOf_act true g a

theorem nodeOf_vz (g : FP m s) (b : Int) : nodeOf false (g.vz b) = nodeOf false g :=
  nodeOf_act false g b

theorem nodeOf_rep (N : Node m s) : nodeOf N.kind N.rep = N :=
  Node.ext' rfl (FP.strip_of_not_ends N.not_ends)

theorem nodeOf_strip (k : Bool) (g : FP m s) : nodeOf k (FP.strip k g) = nodeOf k g :=
  Node.ext' rfl (FP.strip_strip k g)

/-- Two elements lie in the same coset of the kind `k` if and only if they differ by a power of
the generator of the kind `k` on the right. -/
theorem nodeOf_eq_iff {k : Bool} {g g' : FP m s} :
    nodeOf k g = nodeOf k g' ↔ ∃ a : Int, g' = g.act k a := by
  constructor
  · intro e
    have e' : FP.strip k g = FP.strip k g' := congrArg Node.rep e
    obtain ⟨a, ha⟩ := FP.exists_strip k g
    obtain ⟨b, hb⟩ := FP.exists_strip k g'
    refine ⟨-(a : Int) + b, ?_⟩
    have h1 : g.act k (-(a : Int) + b) = (FP.strip k g).act k b := by
      conv => lhs; rw [← ha]
      rw [FP.act_add, show (a : Int) + (-(a : Int) + b) = b by omega]
    rw [h1, e', hb]
  · rintro ⟨a, rfl⟩
    exact (nodeOf_act k g a).symm

/-! ### Heights -/

/-- The height of the node of the kind `k` with shortest element `c`, for the root of the kind
`ρ`. -/
def htf (ρ k : Bool) (c : FP m s) : Nat :=
  c.len + if (c.len = 0 ∧ k ≠ ρ) ∨ c.firstKind = some (!ρ) then 1 else 0

/-- The *height* of a node: its distance in the tree of cosets from the root, the coset of the
kind `ρ` that contains `1`. -/
def height (ρ : Bool) (N : Node m s) : Nat := htf ρ N.kind N.rep

/-- The root: the coset of the kind `ρ` that contains `1`. -/
def root (ρ : Bool) : Node m s := nodeOf ρ FP.one

theorem height_nodeOf (ρ k : Bool) (g : FP m s) :
    height ρ (nodeOf k g) = htf ρ k (FP.strip k g) := rfl

theorem len_le_height (ρ : Bool) (N : Node m s) : N.rep.len ≤ height ρ N := by
  unfold height htf
  omega

theorem not_not_bool (k : Bool) : (!!k) = k := by cases k <;> rfl

theorem ne_of_ends_not {k : Bool} {g : FP m s} (h : g.ends k) : ¬ g.ends (!k) := by
  intro h'
  have := FP.ends_unique g h h'
  cases k <;> simp at this

/-- **One level up.** If `g` ends with a syllable of the kind `k`, the coset of the other kind
that contains `g` is one level higher than the coset of the kind `k`. -/
theorem height_of_ends {ρ k : Bool} {g : FP m s} (h : g.ends k) :
    height ρ (nodeOf (!k) g) = height ρ (nodeOf k g) + 1 := by
  obtain ⟨c, e, hc, he0, hep, hce, hlen⟩ := FP.exists_of_ends g h
  have hs1 : FP.strip (!k) g = g := FP.strip_of_not_ends (ne_of_ends_not h)
  have hs2 : FP.strip k g = c := by rw [← hce]; exact FP.strip_act_of_not_ends hc e
  have hfirst : g.firstKind = if c.len = 0 then some k else c.firstKind := by
    rw [← hce]
    exact FP.firstKind_act_of_not_ends hc (by omega)
      (not_dvd_of_abs_lt (by omega) (by omega) (by omega))
  rw [height_nodeOf, height_nodeOf, hs1, hs2]
  unfold htf
  rw [hfirst, hlen]
  by_cases hc0 : c.len = 0
  · rw [FP.firstKind_of_len hc0, hc0]
    cases k <;> cases ρ <;> simp
  · rw [ite_eq_right hc0]
    by_cases hf : c.firstKind = some (!ρ)
    · simp [hf]
    · simp [hf, hc0]

/-- **One level down.** If `g` does not end with a syllable of the kind `k`, and `g ≠ 1` or
`k ≠ ρ`, the coset of the other kind that contains `g` is one level lower than the coset of the
kind `k`. -/
theorem height_of_not_ends {ρ k : Bool} {g : FP m s} (h : ¬ g.ends k) (h' : 0 < g.len ∨ k ≠ ρ) :
    height ρ (nodeOf k g) = height ρ (nodeOf (!k) g) + 1 := by
  by_cases h2 : g.ends (!k)
  · have := height_of_ends (ρ := ρ) h2
    rw [not_not_bool] at this
    exact this
  · have hl : g.len = 0 := by
      apply Classical.byContradiction
      intro hl
      exact h2 (FP.ends_not_of_not_ends g h (by omega))
    have hk : k ≠ ρ := by rcases h' with h' | h'
                          · omega
                          · exact h'
    rw [height_nodeOf, height_nodeOf, FP.strip_of_not_ends h, FP.strip_of_not_ends h2]
    unfold htf
    rw [FP.firstKind_of_len hl, hl]
    cases k <;> cases ρ <;> simp at hk ⊢

theorem height_root (ρ : Bool) : height ρ (root ρ : Node m s) = 0 := by
  unfold root
  rw [height_nodeOf, FP.strip_of_not_ends (FP.not_ends_one ρ)]
  unfold htf
  rw [FP.firstKind_of_len FP.len_one, FP.len_one]
  simp

theorem heigheight_root_other (ρ : Bool) : height ρ (nodeOf (!ρ) (FP.one : FP m s)) = 1 := by
  rw [height_nodeOf, FP.strip_of_not_ends (FP.not_ends_one (!ρ))]
  unfold htf
  rw [FP.firstKind_of_len FP.len_one, FP.len_one]
  cases ρ <;> simp

/-- The element `g` *joins its coset of the kind `k` to the lower neighbor*: the coset of the
other kind that contains `g` is one level lower than the coset of the kind `k`. -/
def IsLow (ρ k : Bool) (g : FP m s) : Prop := height ρ (nodeOf (!k) g) + 1 = height ρ (nodeOf k g)

instance (ρ k : Bool) (g : FP m s) : Decidable (IsLow ρ k g) :=
  inferInstanceAs (Decidable (_ = _))

/-- **Adjacent nodes.** The two cosets that contain `g` have heights that differ by one: either
the coset of the other kind is one level higher, or `g` joins the coset of the kind `k` to its
lower neighbor. -/
theorem height_adj (ρ k : Bool) (g : FP m s) :
    height ρ (nodeOf (!k) g) = height ρ (nodeOf k g) + 1 ∨ IsLow ρ k g := by
  by_cases h : g.ends k
  · exact Or.inl (height_of_ends h)
  · by_cases h' : 0 < g.len ∨ k ≠ ρ
    · exact Or.inr (height_of_not_ends h h').symm
    · left
      have hl : g.len = 0 := by omega
      have hk : k = ρ := by
        apply Classical.byContradiction; intro hk; exact h' (Or.inr hk)
      rw [FP.eq_one_of_len g hl, hk, heigheight_root_other]
      show 1 = height ρ (root ρ) + 1
      rw [height_root]

theorem isLow_iff {ρ k : Bool} {g : FP m s} : IsLow ρ k g ↔ ¬ g.ends k ∧ (0 < g.len ∨ k ≠ ρ) := by
  constructor
  · intro h
    refine ⟨fun he => ?_, ?_⟩
    · have := height_of_ends (ρ := ρ) he
      unfold IsLow at h
      omega
    · apply Classical.byContradiction
      intro h'
      have hl : g.len = 0 := by omega
      have hk : k = ρ := by
        apply Classical.byContradiction; intro hk; exact h' (Or.inr hk)
      unfold IsLow at h
      rw [FP.eq_one_of_len g hl, hk, heigheight_root_other] at h
      have := height_root (m := m) (s := s) ρ
      unfold root at this
      omega
  · rintro ⟨h1, h2⟩
    exact (height_of_not_ends h1 h2).symm

/-- A low element is the shortest element of its coset. -/
theorem strip_of_isLow {ρ k : Bool} {g : FP m s} (h : IsLow ρ k g) : FP.strip k g = g :=
  FP.strip_of_not_ends (isLow_iff.mp h).1

/-- **Uniqueness of the low element.** Two elements of the same coset that join it to its lower
neighbor are equal. -/
theorem isLow_unique {ρ k : Bool} {g g' : FP m s} (e : nodeOf k g = nodeOf k g')
    (h : IsLow ρ k g) (h' : IsLow ρ k g') : g = g' := by
  have := congrArg Node.rep e
  dsimp only [nodeOf] at this
  rw [strip_of_isLow h, strip_of_isLow h'] at this
  exact this

/-- **Existence of the low element.** In a node of positive height the shortest element joins
the node to its lower neighbor. -/
theorem isLow_rep {ρ : Bool} {N : Node m s} (h : 0 < height ρ N) : IsLow ρ N.kind N.rep := by
  apply isLow_iff.mpr
  refine ⟨N.not_ends, ?_⟩
  apply Classical.byContradiction
  intro h'
  have hl : N.rep.len = 0 := by omega
  have hk : N.kind = ρ := by
    apply Classical.byContradiction; intro hk; exact h' (Or.inr hk)
  unfold height htf at h
  rw [FP.firstKind_of_len hl, hl] at h
  simp [hk] at h

/-- The low element of the coset `g⟨H⟩` of positive height is `g H^a` for some `0 ≤ a < m`. -/
theorem exists_isLow_hz {ρ : Bool} {g : FP m s} (hm : 0 < m) (h : 0 < height ρ (nodeOf true g)) :
    ∃ a : Nat, a < m ∧ IsLow ρ true (g.hz a) := by
  have hl := isLow_rep h
  have e1 : (nodeOf true g).rep = g.hz (-(FP.lastExp true g : Int)) := FP.strip_eq_act true g
  refine ⟨rexp m (-(FP.lastExp true g : Int)), ?_, ?_⟩
  · have := rexp_cast hm (-(FP.lastExp true g : Int))
    have := Int.emod_lt_of_pos (-(FP.lastExp true g : Int)) (b := (m : Int)) (by omega)
    omega
  · have e2 : g.hz (rexp m (-(FP.lastExp true g : Int)) : Nat) =
        g.hz (-(FP.lastExp true g : Int)) := by
      apply FP.act_congr
      show ((rexp m _ : Nat) : Int) % (m : Int) = _ % (m : Int)
      rw [rexp_cast hm, Int.emod_emod]
    rw [e2, ← e1]
    exact hl

/-- On a horizontal coset with low element `g`, the low elements `g H^a` are those with `m ∣ a`. -/
theorem isLow_hz_iff {ρ : Bool} {g : FP m s} (hm : 0 < m) (h : IsLow ρ true g) (a : Int) :
    IsLow ρ true (g.hz a) ↔ (m : Int) ∣ a := by
  constructor
  · intro h'
    have e := isLow_unique (nodeOf_hz g a).symm h h'
    exact FP.dvd_of_hz_eq hm e.symm
  · intro hd
    rw [FP.hz_of_dvd g hd]
    exact h

/-- On a vertical coset with low element `g`, the low elements `g V^b` are those with `s ∣ b`. -/
theorem isLow_vz_iff {ρ : Bool} {g : FP m s} (hs : 0 < s) (h : IsLow ρ false g) (b : Int) :
    IsLow ρ false (g.vz b) ↔ (s : Int) ∣ b := by
  constructor
  · intro h'
    have e := isLow_unique (nodeOf_vz g b).symm h h'
    exact FP.dvd_of_vz_eq hs e.symm
  · intro hd
    rw [FP.vz_of_dvd g hd]
    exact h

/-- **The low class, computed from the normal form.** If the coset `g⟨H⟩` has positive height,
then `g H^a` is its low element if and only if `a ≡ -e (mod m)`, where `H^e` is the last syllable
of `g` (and `e = 0` if `g` does not end with `H`). -/
theorem isLow_hz_iff_lastExp {ρ : Bool} {g : FP m s} (hm : 0 < m)
    (h : 0 < height ρ (nodeOf true g)) (a : Int) :
    IsLow ρ true (g.hz a) ↔ (m : Int) ∣ a + FP.lastExp true g := by
  have hl : IsLow ρ true (g.hz (-(FP.lastExp true g : Int))) := by
    have := isLow_rep h
    rw [show (nodeOf true g).rep = g.hz (-(FP.lastExp true g : Int)) from
      FP.strip_eq_act true g] at this
    exact this
  have := isLow_hz_iff hm hl (a + FP.lastExp true g)
  rw [FP.hz_add, show -(FP.lastExp true g : Int) + (a + FP.lastExp true g) = a by omega] at this
  exact this

/-- **The low class on a vertical coset, computed from the normal form.** If the coset `g⟨V⟩`
has positive height, then `g V^b` is its low element if and only if `b ≡ -e (mod s)`, where `V^e`
is the last syllable of `g` (and `e = 0` if `g` does not end with `V`). -/
theorem isLow_vz_iff_lastExp {ρ : Bool} {g : FP m s} (hs : 0 < s)
    (h : 0 < height ρ (nodeOf false g)) (b : Int) :
    IsLow ρ false (g.vz b) ↔ (s : Int) ∣ b + FP.lastExp false g := by
  have hl : IsLow ρ false (g.vz (-(FP.lastExp false g : Int))) := by
    have := isLow_rep h
    rw [show (nodeOf false g).rep = g.vz (-(FP.lastExp false g : Int)) from
      FP.strip_eq_act false g] at this
    exact this
  have := isLow_vz_iff hs hl (b + FP.lastExp false g)
  rw [FP.vz_add, show -(FP.lastExp false g : Int) + (b + FP.lastExp false g) = b by omega] at this
  exact this

/-! ### Parity -/

theorem heigheight_parity_aux (ρ : Bool) : ∀ (L : Nat) (k : Bool) (c : FP m s), ¬ c.ends k →
    c.len ≤ L → height ρ (nodeOf k c) % 2 = if k = ρ then 0 else 1 := by
  intro L
  induction L with
  | zero =>
    intro k c hc hl
    have hl0 : c.len = 0 := by omega
    rw [height_nodeOf, FP.strip_of_not_ends hc]
    unfold htf
    rw [FP.firstKind_of_len hl0, hl0]
    cases k <;> cases ρ <;> simp
  | succ L ih =>
    intro k c hc hl
    by_cases hl0 : c.len = 0
    · exact ih k c hc (by omega)
    · have he : c.ends (!k) := FP.ends_not_of_not_ends c hc (by omega)
      have e1 := height_of_ends (ρ := ρ) he
      rw [not_not_bool] at e1
      obtain ⟨c', e, hc', _, _, hce, hlen⟩ := FP.exists_of_ends c he
      have e2 : nodeOf (!k) c = nodeOf (!k) c' := by rw [← hce, nodeOf_act]
      have := ih (!k) c' hc' (by omega)
      rw [e1, e2]
      cases k <;> cases ρ <;> simp at this ⊢ <;> omega

/-- **Parity.** The heights of the nodes of the kind of the root are even, the others are odd. -/
theorem height_parity (ρ k : Bool) (g : FP m s) :
    height ρ (nodeOf k g) % 2 = if k = ρ then 0 else 1 := by
  rw [← nodeOf_strip]
  exact heigheight_parity_aux ρ _ k _ (FP.not_ends_strip k g) (Nat.le_refl _)

/-! ### The height is the distance from the root -/

/-- Two nodes are adjacent: they have different kinds and a common element. -/
def NodeAdj (N N' : Node m s) : Prop :=
  ∃ (g : FP m s) (k : Bool), N = nodeOf k g ∧ N' = nodeOf (!k) g

/-- A walk in the tree of cosets: consecutive nodes are adjacent. -/
def NodeWalk : List (Node m s) → Prop
  | [] => True
  | [_] => True
  | N :: N' :: l => NodeAdj N N' ∧ NodeWalk (N' :: l)

theorem NodeAdj.symm {N N' : Node m s} (h : NodeAdj N N') : NodeAdj N' N := by
  obtain ⟨g, k, rfl, rfl⟩ := h
  exact ⟨g, !k, rfl, by rw [not_not_bool]⟩

/-- **Corners.** The two cosets that contain an element are adjacent; in particular, at a corner
of a tile the node of the horizontal side and the node of the vertical side are adjacent. -/
theorem nodeAdj_corner (g : FP m s) : NodeAdj (nodeOf true g) (nodeOf false g) :=
  ⟨g, true, rfl, rfl⟩

theorem height_nodeAdj (ρ : Bool) {N N' : Node m s} (h : NodeAdj N N') :
    height ρ N' = height ρ N + 1 ∨ height ρ N = height ρ N' + 1 := by
  obtain ⟨g, k, rfl, rfl⟩ := h
  rcases height_adj ρ k g with h | h
  · exact Or.inl h
  · exact Or.inr h.symm

/-- Along a walk the height grows by at most the number of steps. -/
theorem height_walk (ρ : Bool) : ∀ (l : List (Node m s)) (N₀ N : Node m s), NodeWalk (N₀ :: l) →
    (N₀ :: l).getLast? = some N → height ρ N ≤ height ρ N₀ + l.length := by
  intro l
  induction l with
  | nil =>
    intro N₀ N _ h
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h; simp
  | cons N₁ l ih =>
    intro N₀ N hw h
    rw [List.getLast?_cons_cons] at h
    have h1 := ih N₁ N hw.2 h
    have h2 := height_nodeAdj ρ hw.1
    simp only [List.length_cons]
    omega

/-- **Every walk from the root is at least as long as the height of its end.** -/
theorem height_le_length (ρ : Bool) {l : List (Node m s)} {N : Node m s}
    (hw : NodeWalk (root ρ :: l)) (h : (root ρ :: l).getLast? = some N) :
    height ρ N ≤ l.length := by
  have := height_walk ρ l (root ρ) N hw h
  rw [height_root] at this
  omega

theorem eq_root_of_height {ρ : Bool} {N : Node m s} (h : height ρ N = 0) : N = root ρ := by
  have hl : N.rep.len = 0 := by have := len_le_height ρ N; omega
  have hk : N.kind = ρ := by
    apply Classical.byContradiction
    intro hk
    unfold height htf at h
    rw [hl] at h
    simp [hk] at h
  rw [← nodeOf_rep N, FP.eq_one_of_len _ hl, hk]
  rfl

/-- **The lower neighbor.** Every node `N` other than the root is adjacent to the coset of the
other kind that contains its shortest element, one level lower. -/
theorem lower_neighbor {ρ : Bool} {N : Node m s} (h : 0 < height ρ N) :
    NodeAdj N (nodeOf (!N.kind) N.rep) ∧ height ρ (nodeOf (!N.kind) N.rep) + 1 = height ρ N := by
  refine ⟨⟨N.rep, N.kind, (nodeOf_rep N).symm, rfl⟩, ?_⟩
  have := isLow_rep h
  unfold IsLow at this
  rw [nodeOf_rep] at this
  exact this

/-- **The lower neighbor is unique.** A node adjacent to `N` and one level lower is the coset of
the other kind that contains the shortest element of `N`. -/
theorem lower_unique {ρ : Bool} {N N' : Node m s} (h : NodeAdj N N')
    (h' : height ρ N' + 1 = height ρ N) :
    N' = nodeOf (!N.kind) N.rep := by
  obtain ⟨g, k, rfl, rfl⟩ := h
  have hl : IsLow ρ k g := h'
  show nodeOf (!k) g = nodeOf (!k) (FP.strip k g)
  rw [strip_of_isLow hl]

/-- **There is a walk from the root whose length is the height.** -/
theorem exists_walk (ρ : Bool) : ∀ (h : Nat) (N : Node m s), height ρ N = h →
    ∃ l : List (Node m s), NodeWalk (root ρ :: l) ∧ (root ρ :: l).getLast? = some N ∧
      l.length = h := by
  intro h
  induction h with
  | zero =>
    intro N hN
    exact ⟨[], trivial, by rw [eq_root_of_height hN]; rfl, rfl⟩
  | succ h ih =>
    intro N hN
    obtain ⟨hadj, hlow⟩ := lower_neighbor (ρ := ρ) (N := N) (by omega)
    obtain ⟨l, hw, hl, hlen⟩ := ih (nodeOf (!N.kind) N.rep) (by omega)
    refine ⟨l ++ [N], ?_, ?_, by rw [List.length_append, hlen]; rfl⟩
    · -- the walk extended by one step
      have key : ∀ (l : List (Node m s)) (N₀ N₁ : Node m s), NodeWalk (N₀ :: l) →
          (N₀ :: l).getLast? = some N₁ → NodeAdj N₁ N → NodeWalk (N₀ :: (l ++ [N])) := by
        intro l
        induction l with
        | nil =>
          intro N₀ N₁ _ h1 h2
          simp only [List.getLast?_singleton, Option.some.injEq] at h1
          subst h1
          exact ⟨h2, trivial⟩
        | cons N₂ l ih' =>
          intro N₀ N₁ hw h1 h2
          rw [List.getLast?_cons_cons] at h1
          exact ⟨hw.1, ih' N₂ N₁ hw.2 h1 h2⟩
      exact key l (root ρ) _ hw hl hadj.symm
    · rw [← List.cons_append, List.getLast?_concat]

end Tiling.Rect2
