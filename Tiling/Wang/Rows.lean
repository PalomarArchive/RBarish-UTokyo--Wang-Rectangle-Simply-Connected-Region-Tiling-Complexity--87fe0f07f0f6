module

public import Tiling.Wang.Words
public import Tiling.Wang.Defs
import Lean.Elab.Tactic.Omega

/-!
# A column of tiles

In the regions of the reduction, wires run from west to east, and time is the first
coordinate of a cell. The tiles of one column of the region, read from north to south, form a
sequence in which every tile receives a signal from the north and a bit from the west, and
passes a signal to the south and a bit to the east. This file describes the sequences that
the five tiles allow: with the signal `0` at both ends the bits pass unchanged; with the
signal `1` at both ends all bits are complemented; with the signal `0` in the north and `1` in
the south the column is a switch at a `0`; and the signal `1` in the north with `0` in the
south is impossible.

The condition on a column is stated in three forms: for the two words of bits, by a recursion
over the tiles, and for a function that gives the bit on every west edge.
-/

@[expose] public section

namespace Tiling

/-- The relation between the bits on the west side and on the east side of a column whose
signal is `α` at the north end and `β` at the south end. -/
def RowRel (α β : Bool) (n s : List Bool) : Prop :=
  match α, β with
  | false, false => s = n
  | true, true => s = n.map not
  | false, true => Sw false n s
  | true, false => False

/-- A tile that receives the signal `a` and the bit `x` and passes the bit `y` and the signal
`a'`: with the signal `0` the bit passes, and the signal may turn to `1` only at a bit `0`;
with the signal `1` the bit is complemented, and the signal stays. -/
def tileOK (a x y a' : Bool) : Prop :=
  y = (x != a) ∧ (a = true → a' = true) ∧ (a = false → x = true → a' = false)

/-- The five tiles are exactly the tiles of this form, with the signals on the north and
south side and the bits on the west and east side. -/
theorem tile_mem_five (a x y a' : Bool) :
    (⟨a.toNat, y.toNat, a'.toNat, x.toNat⟩ : WangTile) ∈ fiveTiles ↔ tileOK a x y a' := by
  cases a <;> cases x <;> cases y <;> cases a' <;> simp [fiveTiles, tileOK]

theorem five_cases (t : WangTile) (h : t ∈ fiveTiles) :
    ∃ a x y a', t = ⟨a.toNat, y.toNat, a'.toNat, x.toNat⟩ ∧ tileOK a x y a' := by
  simp only [fiveTiles, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact ⟨false, false, false, false, rfl, by simp [tileOK]⟩
  · exact ⟨false, false, false, true, rfl, by simp [tileOK]⟩
  · exact ⟨true, false, true, true, rfl, by simp [tileOK]⟩
  · exact ⟨true, true, false, true, rfl, by simp [tileOK]⟩
  · exact ⟨false, true, true, false, rfl, by simp [tileOK]⟩

/-- A column of tiles from the signal `a` to the signal `β`, by recursion over its tiles. -/
def rowOK : Bool → Bool → List Bool → List Bool → Prop
  | a, β, [], [] => a = β
  | a, β, x :: n, y :: s => ∃ a', tileOK a x y a' ∧ rowOK a' β n s
  | _, _, _, _ => False

theorem sw_nil (b : Bool) (s : List Bool) : ¬ Sw b [] s := by
  rintro ⟨pre, post, h, _⟩
  cases pre <;> simp at h

theorem sw_cons_nil (b x : Bool) (n : List Bool) : ¬ Sw b (x :: n) [] := by
  rintro ⟨pre, post, _, h⟩
  cases pre <;> simp at h

theorem sw_cons_cons (b x y : Bool) (n s : List Bool) :
    Sw b (x :: n) (y :: s) ↔ (x = b ∧ y = b ∧ s = n.map not) ∨ (y = x ∧ Sw b n s) := by
  constructor
  · rintro ⟨pre, post, h1, h2⟩
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      exact Or.inl ⟨rfl, h2.1, h2.2⟩
    | cons p pre =>
      simp only [List.cons_append, List.cons.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      exact Or.inr ⟨h2.1, pre, post, rfl, h2.2⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, pre, post, rfl, rfl⟩)
    · exact ⟨[], n, rfl, rfl⟩
    · exact ⟨y :: pre, post, rfl, rfl⟩

/-- **The columns that the five tiles allow.** -/
theorem rowOK_iff (a β : Bool) (n s : List Bool) : rowOK a β n s ↔ RowRel a β n s := by
  induction n generalizing a s with
  | nil =>
    cases s with
    | nil => cases a <;> cases β <;> simp [rowOK, RowRel, sw_nil]
    | cons y s => cases a <;> cases β <;> simp [rowOK, RowRel, sw_nil]
  | cons x n ih =>
    cases s with
    | nil => cases a <;> cases β <;> simp [rowOK, RowRel, sw_cons_nil]
    | cons y s =>
      simp only [rowOK, ih]
      cases a with
      | true =>
        cases β with
        | true =>
          simp only [RowRel, tileOK, List.map_cons, List.cons.injEq]
          constructor
          · rintro ⟨a', ⟨h1, h2, _⟩, h3⟩
            rw [h2 trivial] at h3
            exact ⟨by simpa using h1, h3⟩
          · rintro ⟨h1, h2⟩
            exact ⟨true, ⟨by simpa using h1, fun _ => rfl, by simp⟩, h2⟩
        | false =>
          simp only [RowRel, tileOK]
          constructor
          · rintro ⟨a', ⟨_, h2, _⟩, h3⟩
            rw [h2 trivial] at h3
            exact h3
          · exact False.elim
      | false =>
        cases β with
        | false =>
          simp only [RowRel, tileOK, List.cons.injEq]
          constructor
          · rintro ⟨a', ⟨h1, _, _⟩, h3⟩
            cases a' with
            | false => exact ⟨by simpa using h1, h3⟩
            | true => exact h3.elim
          · rintro ⟨h1, h2⟩
            exact ⟨false, ⟨by simpa using h1, by simp, fun _ _ => rfl⟩, h2⟩
        | true =>
          simp only [RowRel, tileOK, sw_cons_cons]
          constructor
          · rintro ⟨a', ⟨h1, _, h3⟩, h4⟩
            have hy : y = x := by simpa using h1
            cases a' with
            | false => exact Or.inr ⟨hy, h4⟩
            | true =>
              have hx : x = false := by
                cases x with
                | false => rfl
                | true => exact absurd (h3 trivial rfl) (by simp)
              exact Or.inl ⟨hx, by rw [hy, hx], h4⟩
          · rintro (⟨rfl, rfl, h⟩ | ⟨rfl, h⟩)
            · exact ⟨true, ⟨by simp, by simp, by simp⟩, h⟩
            · exact ⟨false, ⟨by simp, by simp, fun _ _ => rfl⟩, h⟩

/-! ## Edge bits -/

/-- The word of the bits `h X Y` for `lo ≤ Y < hi`. -/
def rd (h : Nat → Nat → Bool) (X lo hi : Nat) : List Bool :=
  (List.range (hi - lo)).map (fun i => h X (lo + i))

theorem rd_length (h : Nat → Nat → Bool) (X lo hi : Nat) : (rd h X lo hi).length = hi - lo := by
  simp [rd]

theorem rd_nil (h : Nat → Nat → Bool) (X lo hi : Nat) (hle : hi ≤ lo) : rd h X lo hi = [] := by
  simp [rd, Nat.sub_eq_zero_of_le hle]

theorem rd_cons (h : Nat → Nat → Bool) (X lo hi : Nat) (hlt : lo < hi) :
    rd h X lo hi = h X lo :: rd h X (lo + 1) hi := by
  unfold rd
  obtain ⟨k, hk⟩ : ∃ k, hi - lo = k + 1 := ⟨hi - lo - 1, by omega⟩
  rw [hk, show hi - (lo + 1) = k by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.add_zero, List.cons.injEq, true_and]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  rw [show lo + (i + 1) = lo + 1 + i by omega]

theorem rd_append (h : Nat → Nat → Bool) (X lo mid hi : Nat) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    rd h X lo hi = rd h X lo mid ++ rd h X mid hi := by
  obtain ⟨k, rfl⟩ : ∃ k, mid = lo + k := ⟨mid - lo, by omega⟩
  induction k generalizing lo with
  | zero => simp [rd_nil]
  | succ k ih =>
    rw [rd_cons h X lo hi (by omega), rd_cons h X lo (lo + (k + 1)) (by omega),
      ih (lo + 1) (by omega) (by omega), show lo + 1 + k = lo + (k + 1) by omega]
    rfl

theorem rd_getElem? (h : Nat → Nat → Bool) (X lo hi i : Nat) (hi' : lo + i < hi) :
    (rd h X lo hi)[i]? = some (h X (lo + i)) := by
  simp [rd, List.getElem?_map, List.getElem?_range (show i < hi - lo by omega)]

theorem rd_congr (h h' : Nat → Nat → Bool) (X lo hi : Nat)
    (hh : ∀ Y, lo ≤ Y → Y < hi → h X Y = h' X Y) : rd h X lo hi = rd h' X lo hi := by
  unfold rd
  apply List.map_congr_left
  intro i hi'
  rw [List.mem_range] at hi'
  exact hh _ (by omega) (by omega)

/-- Whether the bit of the wire `Y` changes in the column `X`. -/
def flipAt (h : Nat → Nat → Bool) (X Y : Nat) : Bool := h X Y != h (X + 1) Y

/-- The signal that the tile of the wire `Y` passes to the south, in a column that ends with
the wire `hi - 1` and the signal `β`. -/
def outAt (h : Nat → Nat → Bool) (X hi : Nat) (β : Bool) (Y : Nat) : Bool :=
  if Y + 1 < hi then flipAt h X (Y + 1) else β

/-- The condition on the edge bits of the column `X` with the wires `lo, …, hi - 1`, the
signal `α` in the north and `β` in the south. -/
def RowK (h : Nat → Nat → Bool) (X lo hi : Nat) (α β : Bool) : Prop :=
  flipAt h X lo = α ∧ ∀ Y, lo ≤ Y → Y < hi →
    (flipAt h X Y = true → outAt h X hi β Y = true) ∧
    (flipAt h X Y = false → h X Y = true → outAt h X hi β Y = false)

theorem rowK_iff_rowOK (h : Nat → Nat → Bool) (X hi : Nat) (β : Bool) : ∀ (k lo : Nat) (α : Bool),
    hi = lo + k + 1 →
    (RowK h X lo hi α β ↔ rowOK α β (rd h X lo hi) (rd h (X + 1) lo hi)) := by
  intro k
  induction k with
  | zero =>
    intro lo α hhi
    rw [rd_cons h X lo hi (by omega), rd_cons h (X + 1) lo hi (by omega),
      rd_nil h X (lo + 1) hi (by omega), rd_nil h (X + 1) (lo + 1) hi (by omega)]
    simp only [rowOK, RowK, tileOK]
    have hout : outAt h X hi β lo = β := by simp [outAt]; omega
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨h3, h4⟩ := h2 lo (Nat.le_refl _) (by omega)
      rw [hout, h1] at h3 h4
      refine ⟨β, ⟨?_, h3, h4⟩, rfl⟩
      rw [← h1]
      simp only [flipAt]
      cases h X lo <;> cases h (X + 1) lo <;> rfl
    · rintro ⟨a', ⟨h1, h2, h3⟩, rfl⟩
      have hf : flipAt h X lo = α := by
        simp only [flipAt]
        rw [h1]
        cases h X lo <;> cases α <;> rfl
      refine ⟨hf, fun Y hY1 hY2 => ?_⟩
      have : Y = lo := by omega
      subst this
      rw [hout, hf]
      exact ⟨h2, h3⟩
  | succ k ih =>
    intro lo α hhi
    rw [rd_cons h X lo hi (by omega), rd_cons h (X + 1) lo hi (by omega)]
    simp only [rowOK]
    have hout : outAt h X hi β lo = flipAt h X (lo + 1) := by simp [outAt]; omega
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨h3, h4⟩ := h2 lo (Nat.le_refl _) (by omega)
      rw [hout, h1] at h3 h4
      refine ⟨flipAt h X (lo + 1), ⟨?_, h3, h4⟩, ?_⟩
      · rw [← h1]
        simp only [flipAt]
        cases h X lo <;> cases h (X + 1) lo <;> rfl
      · rw [← ih (lo + 1) _ (by omega)]
        exact ⟨rfl, fun Y hY1 hY2 => h2 Y (by omega) hY2⟩
    · rintro ⟨a', ⟨h1, h2, h3⟩, hrest⟩
      rw [← ih (lo + 1) _ (by omega)] at hrest
      obtain ⟨h4, h5⟩ := hrest
      have hf : flipAt h X lo = α := by
        simp only [flipAt]
        rw [h1]
        cases h X lo <;> cases α <;> rfl
      refine ⟨hf, fun Y hY1 hY2 => ?_⟩
      by_cases hY : Y = lo
      · subst hY
        rw [hout, hf, h4]
        exact ⟨h2, h3⟩
      · exact h5 Y (by omega) hY2

/-- **A column in terms of edge bits.** The edge bits satisfy the condition of a column
exactly if the words on its west and east side are related as the signals prescribe. -/
theorem rowK_iff (h : Nat → Nat → Bool) (X lo hi : Nat) (α β : Bool) (hlt : lo < hi) :
    RowK h X lo hi α β ↔ RowRel α β (rd h X lo hi) (rd h (X + 1) lo hi) := by
  rw [rowK_iff_rowOK h X hi β (hi - lo - 1) lo α (by omega), rowOK_iff]

/-- The condition of a column reads the edge bits only on its wires, at its own time and at
the next time. -/
theorem rowK_congr (h h' : Nat → Nat → Bool) (X lo hi : Nat) (α β : Bool)
    (h1 : ∀ Y, lo ≤ Y → Y < hi → h X Y = h' X Y)
    (h2 : ∀ Y, lo ≤ Y → Y < hi → h (X + 1) Y = h' (X + 1) Y) (hlt : lo < hi) :
    RowK h X lo hi α β ↔ RowK h' X lo hi α β := by
  rw [rowK_iff h X lo hi α β hlt, rowK_iff h' X lo hi α β hlt, rd_congr h h' X lo hi h1,
    rd_congr h h' (X + 1) lo hi h2]

end Tiling
