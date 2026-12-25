module

public import Tiling.Wang.Fit
import Lean.Elab.Tactic.Omega

/-!
# Counting the cells and the marks of a board

A word that describes a board has one bit for every cell and one bit for every mark. Whether
such a bit is `1` is decided by going through the parts of the columns and through the caps
of the board and counting the hits: the parts that contain the cell, or the parts and caps
that give the mark.

This file defines the hits, shows that a bit of the board is `1` exactly if there is a hit,
defines the word of a board, and bounds the wires of the board of a list of operations.
-/

@[expose] public section

namespace Tiling

/-! ## The pairing -/

theorem sq_succ (s : Nat) : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

/-- The pairing is injective. -/
theorem pair_inj {a b a' b' : Nat} (h : pair a b = pair a' b') : a = a' ∧ b = b' := by
  unfold pair at h
  have key : ∀ s s' : Nat, s < s' → (s + 1) * (s + 1) ≤ s' * s' :=
    fun s s' hlt => Nat.mul_le_mul hlt hlt
  have hs : a + b = a' + b' := by
    rcases Nat.lt_trichotomy (a + b) (a' + b') with hlt | heq | hgt
    · have := key _ _ hlt
      rw [sq_succ] at this
      omega
    · exact heq
    · have := key _ _ hgt
      rw [sq_succ] at this
      omega
  rw [hs] at h
  omega

/-- The pairing is monotone. -/
theorem pair_mono {a b a' b' : Nat} (ha : a ≤ a') (hb : b ≤ b') : pair a b ≤ pair a' b' := by
  unfold pair
  have := Nat.mul_le_mul (Nat.add_le_add ha hb) (Nat.add_le_add ha hb)
  omega

/-! ## Hits -/

/-- The number of hits of the parts of a list of columns that starts at the time `T`; `ph`
counts the hits of one part. -/
def colsHits (ph : Nat → Nat → Nat → Bool → Bool → Nat) : Nat → List Col → Nat
  | _, [] => 0
  | T, c :: cs => ph T c.lo c.hi c.α c.β + ph T c.slo c.shi c.sα c.sβ + colsHits ph (T + 1) cs

/-- The number of hits of a list of caps; `ch` counts the hits of one cap. -/
def capsHits (ch : Nat → Nat → Bool → Nat) : List (Nat × Nat × Bool) → Nat
  | [] => 0
  | x :: xs => ch x.1 x.2.1 x.2.2 + capsHits ch xs

theorem colsHits_append (ph : Nat → Nat → Nat → Bool → Bool → Nat) :
    ∀ (A B : List Col) (T : Nat),
      colsHits ph T (A ++ B) = colsHits ph T A + colsHits ph (T + A.length) B := by
  intro A
  induction A with
  | nil => intro B T; simp [colsHits]
  | cons c A ih =>
    intro B T
    simp only [List.cons_append, colsHits, ih, List.length_cons]
    rw [show T + 1 + A.length = T + (A.length + 1) by omega]
    omega

theorem capsHits_append (ch : Nat → Nat → Bool → Nat) (A B : List (Nat × Nat × Bool)) :
    capsHits ch (A ++ B) = capsHits ch A + capsHits ch B := by
  induction A with
  | nil => simp [capsHits]
  | cons x A ih => simp only [List.cons_append, capsHits, ih]; omega

theorem colsHits_pos (ph : Nat → Nat → Nat → Bool → Bool → Nat) :
    ∀ (cols : List Col) (T : Nat), 0 < colsHits ph T cols ↔
      ∃ i c, cols[i]? = some c ∧
        (0 < ph (T + i) c.lo c.hi c.α c.β ∨ 0 < ph (T + i) c.slo c.shi c.sα c.sβ) := by
  intro cols
  induction cols with
  | nil => intro T; simp [colsHits]
  | cons c cs ih =>
    intro T
    simp only [colsHits]
    constructor
    · intro h
      by_cases h1 : 0 < ph T c.lo c.hi c.α c.β
      · exact ⟨0, c, rfl, Or.inl h1⟩
      by_cases h2 : 0 < ph T c.slo c.shi c.sα c.sβ
      · exact ⟨0, c, rfl, Or.inr h2⟩
      obtain ⟨i, c', hc', h'⟩ := (ih (T + 1)).mp (by omega)
      refine ⟨i + 1, c', by rw [List.getElem?_cons_succ]; exact hc', ?_⟩
      rw [show T + (i + 1) = T + 1 + i by omega]
      exact h'
    · rintro ⟨i, c', hc', h'⟩
      cases i with
      | zero =>
        rw [List.getElem?_cons_zero] at hc'
        cases hc'
        rw [Nat.add_zero] at h'
        rcases h' with h' | h' <;> omega
      | succ j =>
        rw [List.getElem?_cons_succ] at hc'
        rw [show T + (j + 1) = T + 1 + j by omega] at h'
        have := (ih (T + 1)).mpr ⟨j, c', hc', h'⟩
        omega

theorem capsHits_pos (ch : Nat → Nat → Bool → Nat) : ∀ (caps : List (Nat × Nat × Bool)),
    0 < capsHits ch caps ↔ ∃ x ∈ caps, 0 < ch x.1 x.2.1 x.2.2 := by
  intro caps
  induction caps with
  | nil => simp [capsHits]
  | cons x xs ih =>
    simp only [capsHits, List.mem_cons]
    constructor
    · intro h
      by_cases h1 : 0 < ch x.1 x.2.1 x.2.2
      · exact ⟨x, Or.inl rfl, h1⟩
      · obtain ⟨y, hy, h'⟩ := ih.mp (by omega)
        exact ⟨y, Or.inr hy, h'⟩
    · rintro ⟨y, hy | hy, h'⟩
      · rw [hy] at h'; omega
      · have := ih.mpr ⟨y, hy, h'⟩
        omega

/-- The hits of a list of operations that starts at the time `X`. -/
def gHits (ph : Nat → Nat → Nat → Bool → Bool → Nat) (ch : Nat → Nat → Bool → Nat)
    (ops : List GOp) (X ℓ r : Nat) : Nat :=
  colsHits ph X (gcols ops ℓ r) + capsHits ch (gcaps ops X ℓ r)

theorem gHits_nil (ph : Nat → Nat → Nat → Bool → Bool → Nat) (ch : Nat → Nat → Bool → Nat)
    (X ℓ r : Nat) : gHits ph ch [] X ℓ r = 0 := rfl

theorem gHits_append (ph : Nat → Nat → Nat → Bool → Bool → Nat) (ch : Nat → Nat → Bool → Nat)
    (ops ops' : List GOp) (X ℓ r : Nat) :
    gHits ph ch (ops ++ ops') X ℓ r =
      gHits ph ch ops X ℓ r + gHits ph ch ops' (X + gwidth ops) (gnlo ops ℓ) (gnhi ops r) := by
  unfold gHits
  rw [gcols_append, gcaps_append, colsHits_append, capsHits_append, gcols_length]
  omega

/-! ## The hits of the cells and of the marks -/

/-- The hits of a part for the cell with the code `q`: the wires `Y` of the part such that
the cell `(T, Y)` has the code `q`. -/
def cph (q T lo hi : Nat) (_α _β : Bool) : Nat :=
  (List.range (hi - lo)).countP (fun i => decide (pair T (lo + i) = q))

/-- A cap has no hits for a cell. -/
def cch (_q _T _Y : Nat) (_b : Bool) : Nat := 0

/-- `1` if the two numbers are equal, and `0` otherwise. -/
def eqN (a b : Nat) : Nat := if a = b then 1 else 0

theorem eqN_pos (a b : Nat) : 0 < eqN a b ↔ a = b := by
  unfold eqN
  split <;> simp_all

/-- The hits of a part for the mark with the code `q`: the signal at its north end and the
signal at its south end. -/
def mph (q T lo hi : Nat) (α β : Bool) : Nat :=
  if lo + 1 ≤ hi then
    eqN (pair (pair T lo) (pair 0 α.toNat)) q + eqN (pair (pair T (hi - 1)) (pair 2 β.toNat)) q
  else 0

/-- The hits of a cap for the mark with the code `q`: the color on the west side of its cell
and on the east side of the cell to the west. -/
def mch (q T Y : Nat) (b : Bool) : Nat :=
  eqN (pair (pair T Y) (pair 3 b.toNat)) q +
    (if 1 ≤ T then eqN (pair (pair (T - 1) Y) (pair 1 b.toNat)) q else 0)

theorem cph_pos (q T lo hi : Nat) (α β : Bool) :
    0 < cph q T lo hi α β ↔ ∃ Y, lo ≤ Y ∧ Y < hi ∧ pair T Y = q := by
  unfold cph
  rw [List.countP_pos_iff]
  constructor
  · rintro ⟨i, hi', h⟩
    rw [List.mem_range] at hi'
    exact ⟨lo + i, by omega, by omega, by simpa using h⟩
  · rintro ⟨Y, h1, h2, h3⟩
    refine ⟨Y - lo, by rw [List.mem_range]; omega, ?_⟩
    rw [show lo + (Y - lo) = Y by omega]
    simpa using h3

theorem cph_empty (q T a : Nat) (α β : Bool) : cph q T a a α β = 0 := by
  unfold cph
  rw [Nat.sub_self]
  rfl

theorem mph_pos (q T lo hi : Nat) (α β : Bool) :
    0 < mph q T lo hi α β ↔ lo < hi ∧ (pair (pair T lo) (pair 0 α.toNat) = q ∨
      pair (pair T (hi - 1)) (pair 2 β.toNat) = q) := by
  unfold mph
  by_cases h : lo + 1 ≤ hi
  · rw [ite_eq_left h]
    have e1 := eqN_pos (pair (pair T lo) (pair 0 α.toNat)) q
    have e2 := eqN_pos (pair (pair T (hi - 1)) (pair 2 β.toNat)) q
    constructor
    · intro h'
      refine ⟨by omega, ?_⟩
      by_cases h1 : 0 < eqN (pair (pair T lo) (pair 0 α.toNat)) q
      · exact Or.inl (e1.mp h1)
      · exact Or.inr (e2.mp (by omega))
    · rintro ⟨_, h' | h'⟩
      · have := e1.mpr h'; omega
      · have := e2.mpr h'; omega
  · rw [ite_eq_right h]
    constructor
    · intro h'; omega
    · rintro ⟨h', _⟩; omega

theorem mph_empty (q T a : Nat) (α β : Bool) : mph q T a a α β = 0 := by
  unfold mph
  rw [ite_eq_right (by omega)]

theorem mch_pos (q T Y : Nat) (b : Bool) :
    0 < mch q T Y b ↔ pair (pair T Y) (pair 3 b.toNat) = q ∨
      (1 ≤ T ∧ pair (pair (T - 1) Y) (pair 1 b.toNat) = q) := by
  unfold mch
  have e1 := eqN_pos (pair (pair T Y) (pair 3 b.toNat)) q
  have e2 := eqN_pos (pair (pair (T - 1) Y) (pair 1 b.toNat)) q
  by_cases h : 1 ≤ T
  · rw [ite_eq_left h]
    constructor
    · intro h'
      by_cases h1 : 0 < eqN (pair (pair T Y) (pair 3 b.toNat)) q
      · exact Or.inl (e1.mp h1)
      · exact Or.inr ⟨h, e2.mp (by omega)⟩
    · rintro (h' | ⟨_, h'⟩)
      · have := e1.mpr h'; omega
      · have := e2.mpr h'; omega
  · rw [ite_eq_right h]
    constructor
    · intro h'; exact Or.inl (e1.mp (by omega))
    · rintro (h' | ⟨h', _⟩)
      · have := e1.mpr h'; omega
      · exact absurd h' h

theorem Board.colAt_iff (B : Board) (X : Nat) (c : Col) :
    B.colAt X = some c ↔ B.X₀ ≤ X ∧ B.cols[X - B.X₀]? = some c := by
  unfold Board.colAt
  by_cases h : B.X₀ ≤ X
  · rw [ite_eq_left h]; exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · rw [ite_eq_right h]; exact ⟨fun h' => by simp at h', fun h' => absurd h'.1 h⟩

/-- **A cell belongs to the board exactly if its code has a hit.** -/
theorem cellHits_pos (B : Board) (q : Nat) :
    0 < colsHits (cph q) B.X₀ B.cols ↔ ∃ X Y, pair X Y = q ∧ B.cell X Y := by
  rw [colsHits_pos]
  constructor
  · rintro ⟨i, c, hc, h⟩
    have hcol : B.colAt (B.X₀ + i) = some c := by
      rw [B.colAt_iff]
      exact ⟨by omega, by rw [Nat.add_sub_cancel_left]; exact hc⟩
    rcases h with h | h
    · obtain ⟨Y, h1, h2, h3⟩ := (cph_pos _ _ _ _ _ _).mp h
      exact ⟨B.X₀ + i, Y, h3, c, hcol, Or.inl ⟨h1, h2⟩⟩
    · obtain ⟨Y, h1, h2, h3⟩ := (cph_pos _ _ _ _ _ _).mp h
      exact ⟨B.X₀ + i, Y, h3, c, hcol, Or.inr ⟨h1, h2⟩⟩
  · rintro ⟨X, Y, hq, c, hc, hin⟩
    obtain ⟨hX, hc'⟩ := (B.colAt_iff X c).mp hc
    refine ⟨X - B.X₀, c, hc', ?_⟩
    rw [show B.X₀ + (X - B.X₀) = X by omega]
    rcases hin with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ((cph_pos _ _ _ _ _ _).mpr ⟨Y, h1, h2, hq⟩)
    · exact Or.inr ((cph_pos _ _ _ _ _ _).mpr ⟨Y, h1, h2, hq⟩)

/-- **A mark belongs to the board exactly if its code has a hit.** -/
theorem markHits_pos (B : Board) (q : Nat) :
    0 < colsHits (mph q) B.X₀ B.cols + capsHits (mch q) B.caps ↔
      ∃ X Y d k, pair (pair X Y) (pair d.index k) = q ∧ B.Mark X Y d k := by
  constructor
  · intro h
    by_cases h1 : 0 < colsHits (mph q) B.X₀ B.cols
    · obtain ⟨i, c, hc, h'⟩ := (colsHits_pos _ _ _).mp h1
      have hcol : B.colAt (B.X₀ + i) = some c := by
        rw [B.colAt_iff]
        exact ⟨by omega, by rw [Nat.add_sub_cancel_left]; exact hc⟩
      rcases h' with h' | h'
      · obtain ⟨hlt, hq | hq⟩ := (mph_pos _ _ _ _ _ _).mp h'
        · exact ⟨B.X₀ + i, c.lo, .north, c.α.toNat, hq, c, hcol, Or.inl ⟨hlt, rfl, rfl⟩⟩
        · exact ⟨B.X₀ + i, c.hi - 1, .south, c.β.toNat, hq, c, hcol,
            Or.inl ⟨hlt, by omega, rfl⟩⟩
      · obtain ⟨hlt, hq | hq⟩ := (mph_pos _ _ _ _ _ _).mp h'
        · exact ⟨B.X₀ + i, c.slo, .north, c.sα.toNat, hq, c, hcol, Or.inr ⟨hlt, rfl, rfl⟩⟩
        · exact ⟨B.X₀ + i, c.shi - 1, .south, c.sβ.toNat, hq, c, hcol,
            Or.inr ⟨hlt, by omega, rfl⟩⟩
    · obtain ⟨x, hx, h'⟩ := (capsHits_pos _ _).mp (by omega : 0 < capsHits (mch q) B.caps)
      obtain ⟨T, Y, b⟩ := x
      rcases (mch_pos _ _ _ _).mp h' with hq | ⟨hT, hq⟩
      · exact ⟨T, Y, .west, b.toNat, hq, b, hx, rfl⟩
      · exact ⟨T - 1, Y, .east, b.toNat, hq, b, by rw [show T - 1 + 1 = T by omega]; exact hx,
          rfl⟩
  · rintro ⟨X, Y, d, k, hq, hm⟩
    cases d with
    | north =>
      obtain ⟨c, hc, h⟩ := hm
      obtain ⟨hX, hc'⟩ := (B.colAt_iff X c).mp hc
      have : 0 < colsHits (mph q) B.X₀ B.cols := by
        rw [colsHits_pos]
        refine ⟨X - B.X₀, c, hc', ?_⟩
        rw [show B.X₀ + (X - B.X₀) = X by omega]
        rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · subst h2 h3
          exact Or.inl ((mph_pos _ _ _ _ _ _).mpr ⟨h1, Or.inl hq⟩)
        · subst h2 h3
          exact Or.inr ((mph_pos _ _ _ _ _ _).mpr ⟨h1, Or.inl hq⟩)
      omega
    | south =>
      obtain ⟨c, hc, h⟩ := hm
      obtain ⟨hX, hc'⟩ := (B.colAt_iff X c).mp hc
      have : 0 < colsHits (mph q) B.X₀ B.cols := by
        rw [colsHits_pos]
        refine ⟨X - B.X₀, c, hc', ?_⟩
        rw [show B.X₀ + (X - B.X₀) = X by omega]
        rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · subst h3
          have hY : Y = c.hi - 1 := by omega
          subst hY
          exact Or.inl ((mph_pos _ _ _ _ _ _).mpr ⟨h1, Or.inr hq⟩)
        · subst h3
          have hY : Y = c.shi - 1 := by omega
          subst hY
          exact Or.inr ((mph_pos _ _ _ _ _ _).mpr ⟨h1, Or.inr hq⟩)
      omega
    | west =>
      obtain ⟨b, hb, hk⟩ := hm
      subst hk
      have : 0 < capsHits (mch q) B.caps :=
        (capsHits_pos _ _).mpr ⟨(X, Y, b), hb, (mch_pos _ _ _ _).mpr (Or.inl hq)⟩
      omega
    | east =>
      obtain ⟨b, hb, hk⟩ := hm
      subst hk
      have : 0 < capsHits (mch q) B.caps :=
        (capsHits_pos _ _).mpr ⟨(X + 1, Y, b), hb, (mch_pos _ _ _ _).mpr
          (Or.inr ⟨by omega, by rw [Nat.add_sub_cancel]; exact hq⟩)⟩
      omega

/-! ## The word of a board -/

/-- The word of a board for the codes below `Q`: for every code, the bit of the cell and the
bit of the mark. -/
def boardWord (B : Board) (Q : Nat) : List Bool :=
  (List.range Q).flatMap (fun q => [decide (0 < colsHits (cph q) B.X₀ B.cols),
    decide (0 < colsHits (mph q) B.X₀ B.cols + capsHits (mch q) B.caps)])

theorem pairs_length (f g : Nat → Bool) (Q : Nat) :
    ((List.range Q).flatMap (fun q => [f q, g q])).length = 2 * Q := by
  induction Q with
  | zero => rfl
  | succ Q ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp
    omega

theorem pairs_get (f g : Nat → Bool) (Q q : Nat) (h : q < Q) :
    ((List.range Q).flatMap (fun q => [f q, g q]))[2 * q]? = some (f q) ∧
      ((List.range Q).flatMap (fun q => [f q, g q]))[2 * q + 1]? = some (g q) := by
  induction Q with
  | zero => omega
  | succ Q ih =>
    rw [List.range_succ, List.flatMap_append]
    have hlen := pairs_length f g Q
    by_cases hq : q < Q
    · obtain ⟨h1, h2⟩ := ih hq
      rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      exact ⟨h1, h2⟩
    · have hqQ : q = Q := by omega
      subst hqQ
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
      simp

theorem pairs_none (f g : Nat → Bool) (Q i : Nat) (h : 2 * Q ≤ i) :
    ((List.range Q).flatMap (fun q => [f q, g q]))[i]? = none :=
  List.getElem?_eq_none (by rw [pairs_length]; exact h)

/-- **The word of a board describes the board,** if the codes of all cells and marks are below
the bound. -/
theorem encodes_boardWord (B : Board) (Q : Nat) (hcell : ∀ X Y, B.cell X Y → pair X Y < Q)
    (hmark : ∀ X Y d k, B.Mark X Y d k → pair (pair X Y) (pair d.index k) < Q) :
    Encodes (boardWord B Q) B := by
  constructor
  · intro X Y
    unfold boardWord
    by_cases hq : pair X Y < Q
    · rw [(pairs_get _ _ Q _ hq).1]
      simp only [Option.some.injEq, decide_eq_true_eq]
      rw [cellHits_pos]
      constructor
      · rintro ⟨X', Y', he, hc⟩
        obtain ⟨rfl, rfl⟩ := pair_inj he
        exact hc
      · intro hc; exact ⟨X, Y, rfl, hc⟩
    · rw [pairs_none _ _ Q _ (by omega)]
      exact ⟨fun h => by simp at h, fun hc => absurd (hcell X Y hc) hq⟩
  · intro X Y d k
    unfold boardWord
    by_cases hq : pair (pair X Y) (pair d.index k) < Q
    · rw [(pairs_get _ _ Q _ hq).2]
      simp only [Option.some.injEq, decide_eq_true_eq]
      rw [markHits_pos]
      constructor
      · rintro ⟨X', Y', d', k', he, hm⟩
        obtain ⟨h1, h2⟩ := pair_inj he
        obtain ⟨rfl, rfl⟩ := pair_inj h1
        obtain ⟨h3, rfl⟩ := pair_inj h2
        have hd : d' = d := by
          cases d <;> cases d' <;> simp_all [Side.index]
        rw [← hd]
        exact hm
      · intro hm; exact ⟨X, Y, d, k, rfl, hm⟩
    · rw [pairs_none _ _ Q _ (by omega)]
      exact ⟨fun h => by simp at h, fun hm => absurd (hmark X Y d k hm) hq⟩

end Tiling
