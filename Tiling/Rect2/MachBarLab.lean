module

public import Tiling.Rect2.MachBarSem
import Lean.Elab.Tactic.Omega

/-!
# Labels in the free product as lists of codes

A machine stores an element `g` of `⟨H, V | H^m = V^s = 1⟩` by the codes of its syllables,
counted from the first syllable (`codeAt g k`): the syllable `H^e` has the code `e` and `V^e` the
code `m + e` (`sylCode`). A step along a boundary edge in the direction `dir` (`0` east, `1`
north, `2` west, `3` south) multiplies `g` on the right by `H`, `V`, `H⁻¹` or `V⁻¹`
(`bmove_dir`). Its effect on the codes depends only on the code of the last syllable
(`act_code`):

* without syllables, the step writes one syllable (`pushC`);
* if the last syllable has the kind of the step, it is changed (`newC`) or removed (`PopC`);
* otherwise the step writes a new last syllable (`pushC`).

The syllables before the last one do not change. All conditions are comparisons of codes with
constants, so that a machine applies a step by formulas without quantifiers.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-! ## Codes -/

/-- The code of a syllable: `e` for `H^e` and `m + e` for `V^e`. -/
def sylCode (m : Nat) (x : Bool × Nat) : Nat := if x.1 then x.2 else m + x.2

/-- The code of the syllable number `k` of `g`, counted from the first syllable. -/
def codeAt {m s : Nat} (g : FP m s) (k : Nat) : Option Nat := (g.word.reverse[k]?).map (sylCode m)

theorem codeAt_lt {m s : Nat} {g : FP m s} {k c : Nat} (h : codeAt g k = some c) : k < g.len := by
  unfold codeAt at h
  unfold FP.len
  cases hk : g.word.reverse[k]? with
  | none => rw [hk] at h; cases h
  | some x =>
    have := (List.getElem?_eq_some_iff.mp hk).1
    rw [List.length_reverse] at this
    exact this

/-- Codes are positive, below `m + s`, and different from `m`. -/
theorem codeAt_bound {m s : Nat} {g : FP m s} {k c : Nat} (h : codeAt g k = some c) :
    1 ≤ c ∧ c < m + s ∧ c ≠ m := by
  unfold codeAt at h
  cases hk : g.word.reverse[k]? with
  | none => rw [hk] at h; cases h
  | some x =>
    rw [hk] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hx : x ∈ g.word := List.mem_reverse.mp (List.mem_of_getElem? hk)
    have hred : ∀ (l : List (Bool × Nat)), Red m s l → ∀ y, y ∈ l →
        0 < y.2 ∧ y.2 < per m s y.1 := by
      intro l
      induction l with
      | nil => intro _ y hy; cases hy
      | cons z w ih =>
        intro hr y hy
        obtain ⟨h1, h2, _, h4⟩ := hr
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨h1, h2⟩
        · exact ih h4 y hy
    obtain ⟨h1, h2⟩ := hred g.word g.red x hx
    unfold sylCode at h
    obtain ⟨b, e⟩ := x
    cases b
    · simp only [per] at h2; dsimp only at h h1 h2; simp at h; omega
    · simp only [per] at h2; dsimp only at h h1 h2; simp at h; omega

/-! ## Directions -/

/-- The kind of a step: `true` (a power of `H`) for the directions `0` and `2`. -/
def dKind (dir : Nat) : Bool := dir % 2 == 0

/-- The sign of a step: `1` for the directions `0` and `1`, `-1` for `2` and `3`. -/
def dSign (dir : Nat) : Int := if dir < 2 then 1 else -1

/-- The code above the codes of the kind of the step. -/
def topC (m s dir : Nat) : Nat := if dir % 2 = 0 then m else m + s

/-- The least code of the kind of the step. -/
def botC (m dir : Nat) : Nat := if dir % 2 = 0 then 1 else m + 1

/-- The code `c` has the kind of the step. -/
def SameK (m dir c : Nat) : Prop := if dir % 2 = 0 then c < m else m < c

/-- The step removes the last syllable with the code `c`. -/
def PopC (m s dir c : Nat) : Prop := if dir < 2 then c + 1 = topC m s dir else c = botC m dir

/-- The new code of the last syllable. -/
def newC (dir c : Nat) : Nat := if dir < 2 then c + 1 else c - 1

/-- The code of a syllable written by the step. -/
def pushC (m s dir : Nat) : Nat := if dir < 2 then botC m dir else topC m s dir - 1

theorem rexp_neg_one {p : Nat} (hp : 2 ≤ p) : rexp p (-1) = p - 1 := by
  unfold rexp
  rw [ite_eq_right (by omega)]
  have e : (-1 : Int) = ((p : Int) - 1) + (p : Int) * (-1) := by omega
  rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- The facts on codes for one direction. -/
theorem dir_facts {m s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) {dir : Nat} (hdir : dir < 4) :
    (∀ e, 0 < e → e < per m s (dKind dir) → SameK m dir (sylCode m (dKind dir, e)) ∧
      (PopC m s dir (sylCode m (dKind dir, e)) ↔
        rexp (per m s (dKind dir)) ((e : Int) + dSign dir) = 0) ∧
      (¬ PopC m s dir (sylCode m (dKind dir, e)) →
        sylCode m (dKind dir, rexp (per m s (dKind dir)) ((e : Int) + dSign dir)) =
          newC dir (sylCode m (dKind dir, e)))) ∧
    (∀ x : Bool × Nat, x.2 < per m s x.1 → x.1 ≠ dKind dir → ¬ SameK m dir (sylCode m x)) ∧
    0 < rexp (per m s (dKind dir)) (dSign dir) ∧
    sylCode m (dKind dir, rexp (per m s (dKind dir)) (dSign dir)) = pushC m s dir := by
  have rs : ∀ {p e : Nat}, e < p → rexp p (e : Int) = e := fun h => rexp_natCast h
  have r1 : ∀ {p : Nat}, 2 ≤ p → rexp p 1 = 1 := by
    intro p hp
    rw [show (1 : Int) = ((1 : Nat) : Int) by omega, rs (by omega)]
  have rsucc : ∀ {p e : Nat}, e + 1 < p → rexp p ((e : Int) + 1) = e + 1 := by
    intro p e h
    rw [show (e : Int) + 1 = ((e + 1 : Nat) : Int) by omega, rs h]
  have rtop : ∀ {p e : Nat}, 0 < p → e + 1 = p → rexp p ((e : Int) + 1) = 0 := by
    intro p e hp h
    exact (rexp_eq_zero_iff hp _).mpr ⟨1, by omega⟩
  have rpred : ∀ {p e : Nat}, 1 ≤ e → e < p → rexp p ((e : Int) + -1) = e - 1 := by
    intro p e h1 h2
    rw [show (e : Int) + -1 = ((e - 1 : Nat) : Int) by omega, rs (by omega)]
  match dir, hdir with
  | 0, _ =>
    show (∀ e, 0 < e → e < m → e < m ∧ (e + 1 = m ↔ rexp m ((e : Int) + 1) = 0) ∧
        (¬ e + 1 = m → rexp m ((e : Int) + 1) = e + 1)) ∧
      (∀ x : Bool × Nat, x.2 < per m s x.1 → x.1 ≠ true → ¬ (sylCode m x < m)) ∧
        0 < rexp m 1 ∧ rexp m 1 = 1
    have hr1 := r1 hm
    refine ⟨fun e he1 he2 => ⟨he2, ?_, fun h => rsucc (by omega)⟩, fun x hx' hx => ?_, by omega,
      hr1⟩
    · by_cases h : e + 1 < m
      · rw [rsucc h]; omega
      · rw [rtop (by omega) (by omega)]; omega
    · obtain ⟨b, e⟩ := x; cases b <;> simp_all [sylCode, per] <;> omega
  | 1, _ =>
    show (∀ e, 0 < e → e < s → m < m + e ∧ (m + e + 1 = m + s ↔ rexp s ((e : Int) + 1) = 0) ∧
        (¬ m + e + 1 = m + s → m + rexp s ((e : Int) + 1) = m + e + 1)) ∧
      (∀ x : Bool × Nat, x.2 < per m s x.1 → x.1 ≠ false → ¬ (m < sylCode m x)) ∧
        0 < rexp s 1 ∧ m + rexp s 1 = m + 1
    have hr1 := r1 hs
    refine ⟨fun e he1 he2 => ⟨by omega, ?_, fun h => by rw [rsucc (by omega)]; omega⟩,
      fun x hx' hx => ?_, by omega, by omega⟩
    · by_cases h : e + 1 < s
      · rw [rsucc h]; omega
      · rw [rtop (by omega) (by omega)]; omega
    · obtain ⟨b, e⟩ := x; cases b <;> simp_all [sylCode, per] <;> omega
  | 2, _ =>
    show (∀ e, 0 < e → e < m → e < m ∧ (e = 1 ↔ rexp m ((e : Int) + -1) = 0) ∧
        (¬ e = 1 → rexp m ((e : Int) + -1) = e - 1)) ∧
      (∀ x : Bool × Nat, x.2 < per m s x.1 → x.1 ≠ true → ¬ (sylCode m x < m)) ∧ 0 < rexp m (-1) ∧
        rexp m (-1) = m - 1
    have hn1 := rexp_neg_one hm
    refine ⟨fun e he1 he2 => ⟨he2, by rw [rpred he1 he2]; omega, fun h => rpred he1 he2⟩,
      fun x hx' hx => ?_, by omega, hn1⟩
    obtain ⟨b, e⟩ := x; cases b <;> simp_all [sylCode, per] <;> omega
  | 3, _ =>
    show (∀ e, 0 < e → e < s → m < m + e ∧ (m + e = m + 1 ↔ rexp s ((e : Int) + -1) = 0) ∧
        (¬ m + e = m + 1 → m + rexp s ((e : Int) + -1) = m + e - 1)) ∧
      (∀ x : Bool × Nat, x.2 < per m s x.1 → x.1 ≠ false → ¬ (m < sylCode m x)) ∧ 0 < rexp s (-1) ∧
        m + rexp s (-1) = m + s - 1
    have hn1 := rexp_neg_one hs
    refine ⟨fun e he1 he2 => ⟨by omega, by rw [rpred he1 he2]; omega,
      fun h => by rw [rpred he1 he2]; omega⟩, fun x hx' hx => ?_, by omega, by omega⟩
    obtain ⟨b, e⟩ := x; cases b <;> simp_all [sylCode, per] <;> omega
  | n + 4, h => exact absurd h (by omega)

/-! ## The effect of a step on the codes -/

theorem reverse_cons_getElem? {α : Type} (x : α) (w : List α) {k : Nat} (hk : k < w.length) :
    (x :: w).reverse[k]? = w.reverse[k]? := by
  rw [List.reverse_cons, List.getElem?_append_left (by rw [List.length_reverse]; exact hk)]

theorem reverse_cons_getElem?_length {α : Type} (x : α) (w : List α) :
    (x :: w).reverse[w.length]? = some x := by
  rw [List.reverse_cons,
    List.getElem?_append_right (by rw [List.length_reverse]; exact Nat.le_refl _),
    List.length_reverse, Nat.sub_self]
  rfl

/-- **The effect of a step on the codes.** -/
theorem act_code {m s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) {dir : Nat} (hdir : dir < 4)
    (g : FP m s) :
    (g.len = 0 → (g.act (dKind dir) (dSign dir)).len = 1 ∧
      codeAt (g.act (dKind dir) (dSign dir)) 0 = some (pushC m s dir)) ∧
    ∀ d c, g.len = d + 1 → codeAt g d = some c →
      (SameK m dir c ∧ ¬ PopC m s dir c → (g.act (dKind dir) (dSign dir)).len = d + 1 ∧
        codeAt (g.act (dKind dir) (dSign dir)) d = some (newC dir c) ∧
        ∀ k, k < d → codeAt (g.act (dKind dir) (dSign dir)) k = codeAt g k) ∧
      (SameK m dir c ∧ PopC m s dir c → (g.act (dKind dir) (dSign dir)).len = d ∧
        ∀ k, k < d → codeAt (g.act (dKind dir) (dSign dir)) k = codeAt g k) ∧
      (¬ SameK m dir c → (g.act (dKind dir) (dSign dir)).len = d + 2 ∧
        codeAt (g.act (dKind dir) (dSign dir)) (d + 1) = some (pushC m s dir) ∧
        ∀ k, k ≤ d → codeAt (g.act (dKind dir) (dSign dir)) k = codeAt g k) := by
  obtain ⟨hsame, hother, hpush, hpushc⟩ := dir_facts hm hs hdir
  obtain ⟨w, hw⟩ := g
  unfold FP.act FP.len codeAt
  dsimp only
  constructor
  · intro h0
    rw [List.length_eq_zero_iff.mp h0]
    have hnil : actW m s (dKind dir) (dSign dir) [] =
        [(dKind dir, rexp (per m s (dKind dir)) (dSign dir))] := by
      unfold actW; exact ite_eq_left hpush
    rw [hnil]
    exact ⟨rfl, by simp [hpushc]⟩
  · intro d c hd hc
    cases w with
    | nil => simp at hd
    | cons x rest =>
      simp only [List.length_cons] at hd
      have hrest : rest.length = d := by omega
      rw [← hrest, reverse_cons_getElem?_length] at hc
      simp only [Option.map_some, Option.some.injEq] at hc
      have hx := hw
      obtain ⟨b, e⟩ := x
      obtain ⟨he1, he2, _, hred⟩ := hx
      dsimp only at he1 he2
      rw [actW_cons]
      by_cases hb : b = dKind dir
      · subst hb
        obtain ⟨hs1, hpop, hnew⟩ := hsame e he1 he2
        rw [← hc]
        dsimp only
        rw [ite_eq_left rfl]
        refine ⟨fun ⟨_, hnp⟩ => ?_, fun ⟨_, hp⟩ => ?_, fun hns => absurd hs1 hns⟩
        · have hpos : 0 < rexp (per m s (dKind dir)) ((e : Int) + dSign dir) := by
            rw [hpop] at hnp; omega
          rw [ite_eq_left hpos]
          refine ⟨by simp [hrest], ?_, fun k hk => ?_⟩
          · rw [← hrest, reverse_cons_getElem?_length]
            simp [hnew hnp]
          · rw [reverse_cons_getElem? _ _ (by omega), reverse_cons_getElem? _ _ (by omega)]
        · rw [ite_eq_right (by rw [hpop.mp hp]; omega)]
          refine ⟨hrest, fun k hk => ?_⟩
          rw [reverse_cons_getElem? _ _ (by omega)]
      · have hns := hother (b, e) he2 hb
        rw [← hc]
        rw [ite_eq_right hb, ite_eq_left hpush]
        refine ⟨fun ⟨h1, _⟩ => absurd h1 hns, fun ⟨h1, _⟩ => absurd h1 hns, fun _ => ?_⟩
        refine ⟨by simp [hrest], ?_, fun k hk => ?_⟩
        · rw [show d + 1 = (((b, e) :: rest)).length by simp [hrest], reverse_cons_getElem?_length]
          simp [hpushc]
        · rw [reverse_cons_getElem? _ _ (by simp; omega)]

/-! ## Steps along boundary edges -/

/-- The point `q` is the neighbor of the point `p` in the direction `dir`. -/
def DirP (dir : Nat) (p q : Cell) : Prop :=
  (dir = 0 ∧ q = (p.1 + 1, p.2)) ∨ (dir = 1 ∧ q = (p.1, p.2 + 1)) ∨
    (dir = 2 ∧ q = (p.1 - 1, p.2)) ∨ (dir = 3 ∧ q = (p.1, p.2 - 1))

theorem DirP.lt {dir : Nat} {p q : Cell} (h : DirP dir p q) : dir < 4 := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega

/-- A boundary edge has a direction. -/
theorem exists_dirP {S : Cell → Prop} {p q : Cell} (h : Topo.BEdge S p q) :
    ∃ dir, DirP dir p q := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact ⟨0, Or.inl ⟨rfl, h⟩⟩
  · exact ⟨1, Or.inr (Or.inl ⟨rfl, h⟩)⟩
  · exact ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))⟩
  · exact ⟨3, Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))⟩

/-- **A step in the direction `dir`** multiplies the label by the generator of the step. -/
theorem bmove_dir {m s : Nat} {dir : Nat} {p q : Cell} (h : DirP dir p q) (g : FP m s) :
    bmove p q g = g.act (dKind dir) (dSign dir) := by
  unfold bmove FP.hz FP.vz
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ite_eq_left rfl]; rfl
  · rw [ite_eq_right (by intro h; have := congrArg Prod.fst h; dsimp only at this; omega),
      ite_eq_left rfl]; rfl
  · rw [ite_eq_right (by intro h; have := congrArg Prod.fst h; dsimp only at this; omega),
      ite_eq_right (by intro h; have := congrArg Prod.fst h; dsimp only at this; omega),
      ite_eq_left rfl]; rfl
  · rw [ite_eq_right (by intro h; have := congrArg Prod.fst h; dsimp only at this; omega),
      ite_eq_right (by intro h; have := congrArg Prod.snd h; dsimp only at this; omega),
      ite_eq_right (by intro h; have := congrArg Prod.fst h; dsimp only at this; omega)]; rfl

/-- The length of a label grows by at most one in a step. -/
theorem len_blab_le {m s : Nat} (C : Cell → Prop) (o : Cell) :
    ∀ i, (blab m s C o i).len ≤ i := by
  intro i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    show (bmove _ _ _).len ≤ _
    unfold bmove
    split
    · have := FP.len_hz_le (blab m s C o i) 1; omega
    · split
      · have := FP.len_vz_le (blab m s C o i) 1; omega
      · split
        · have := FP.len_hz_le (blab m s C o i) (-1); omega
        · have := FP.len_vz_le (blab m s C o i) (-1); omega

end Tiling.Rect2
