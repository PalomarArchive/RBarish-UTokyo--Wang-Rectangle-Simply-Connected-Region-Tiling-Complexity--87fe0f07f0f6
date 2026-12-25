module

public import Tiling.Wang.Edges
public import Tiling.Grid.Box
import Lean.Elab.Tactic.Omega

/-!
# The cells of a board form a region

The cells of a board form a region if consecutive columns fit together: the main parts of
consecutive columns share a wire; a side part to the south shares a wire with the side part or
the main part of the next column, and a side part to the north with the side part or the main
part of the previous column; the main part does not move while a side part is beside it.

Under these conditions every cell of the board is joined to the first cell along its column
and then through the columns, and every other cell is joined to the outside: above the column
to the north, below it to the south, between the main part and a side part to the north of it
toward later times, and between the main part and a side part to the south of it toward
earlier times.
-/

@[expose] public section

namespace Tiling

/-- The column has a side part to the north of its main part. -/
abbrev Col.north (c : Col) : Prop := c.slo < c.shi ∧ c.shi < c.lo

/-- The column has a side part to the south of its main part. -/
abbrev Col.south (c : Col) : Prop := c.slo < c.shi ∧ c.hi < c.slo

/-- A column with a main part and, possibly, a side part at a distance from it. -/
def ColGood (c : Col) : Prop :=
  1 ≤ c.lo ∧ c.lo < c.hi ∧ (c.slo < c.shi → 1 ≤ c.slo ∧ (c.shi < c.lo ∨ c.hi < c.slo))

/-- Two consecutive columns fit together. -/
def RegLink (c c' : Col) : Prop :=
  max c.lo c'.lo < min c.hi c'.hi ∧
  (c.south → (c'.south → max c.slo c'.slo < min c.shi c'.shi) ∧
    (¬ c'.south → max c.slo c'.lo < min c.shi c'.hi)) ∧
  (c'.north → (c.north → max c'.slo c.slo < min c'.shi c.shi) ∧
    (¬ c.north → max c'.slo c.lo < min c'.shi c.hi)) ∧
  (c.north → (c'.north → c'.lo = c.lo) ∧ c.lo ≤ c'.lo) ∧
  (c'.south → c.hi = c'.hi)

/-- The distance of two numbers. -/
def adist (a b : Nat) : Nat := (a - b) + (b - a)

section abstract

variable (X₀ X₁ N : Nat) (cT : Nat → Col)

/-- The cells of the columns `cT X₀, …, cT (X₁ - 1)`. -/
def SN (X Y : Nat) : Prop := X₀ ≤ X ∧ X < X₁ ∧ (cT X).In Y

/-- The wire of the main part through which a column is joined to the previous column. -/
def spine (X : Nat) : Nat := if X = X₀ then (cT X).lo else max (cT X).lo (cT (X - 1)).lo

/-- The wire through which a side part to the north is joined to the previous column. -/
def zN (X : Nat) : Nat :=
  if (cT (X - 1)).north then max (cT X).slo (cT (X - 1)).slo else max (cT X).slo (cT (X - 1)).lo

/-- The wire through which a side part to the south is joined to the next column. -/
def zS (X : Nat) : Nat :=
  if (cT (X + 1)).south then max (cT X).slo (cT (X + 1)).slo else max (cT X).slo (cT (X + 1)).lo

/-- The rank of a cell of the board. -/
def rS (X Y : Nat) : Nat :=
  if (cT X).lo ≤ Y ∧ Y < (cT X).hi then X * (N + 1) + adist Y (spine X₀ cT X)
  else if (cT X).shi < (cT X).lo then X * (N + 1) + adist Y (zN cT X)
  else (2 * N + 2 - X) * (N + 1) + adist Y (zS cT X)

/-- The rank of a cell outside the board. -/
def rC (X Y : Nat) : Nat :=
  if ¬ (X₀ ≤ X ∧ X < X₁) then X + Y
  else if Y < (cT X).lo ∧ ((cT X).slo < (cT X).shi → Y < (cT X).slo) then X + Y
  else if (cT X).hi ≤ Y ∧ ((cT X).slo < (cT X).shi → (cT X).shi ≤ Y) then 3 * N + 1 + X + (N - Y)
  else if (cT X).shi < (cT X).lo then 6 * N + 2 + (N - X) + ((cT X).lo - 1 - Y)
  else 6 * N + 2 + X + (Y - (cT X).hi)

/-- Two cells with natural coordinates are adjacent. -/
def AdjN (X' Y' X Y : Nat) : Prop :=
  (X' = X ∧ (Y' + 1 = Y ∨ Y + 1 = Y')) ∨ (Y' = Y ∧ (X' + 1 = X ∨ X + 1 = X'))

/-- The columns `cT X₀, …, cT (X₁ - 1)` fit together and lie inside the box of side `N`. -/
structure Fits : Prop where
  h0 : 1 ≤ X₀
  h1 : X₀ < X₁
  h2 : X₁ < N
  G1 : ∀ X, X₀ ≤ X → X < X₁ → ColGood (cT X) ∧ (cT X).hi < N ∧ (cT X).shi < N
  G2 : ∀ X, X₀ ≤ X → X + 1 < X₁ → RegLink (cT X) (cT (X + 1))
  G3 : (cT X₀).shi ≤ (cT X₀).slo
  G4 : (cT (X₁ - 1)).shi ≤ (cT (X₁ - 1)).slo

variable {X₀ X₁ N cT}

theorem spine_lt (F : Fits X₀ X₁ N cT) (X : Nat) (hX : X₀ ≤ X) (hX' : X < X₁) :
    spine X₀ cT X < N := by
  have ⟨h0, h1, h2, G1, G2, G3, G4⟩ := F
  unfold spine
  have g := G1 X hX hX'
  unfold ColGood at g
  by_cases hx : X = X₀
  · rw [ite_eq_left hx]; omega
  · rw [ite_eq_right hx]
    have g' := G1 (X - 1) (by omega) (by omega)
    unfold ColGood at g'
    omega

theorem zN_lt (F : Fits X₀ X₁ N cT) (X : Nat) (hX : X₀ < X) (hX' : X < X₁)
    (hs : (cT X).slo < (cT X).shi) : zN cT X < N := by
  have ⟨h0, h1, h2, G1, G2, G3, G4⟩ := F
  unfold zN
  have g := G1 X (by omega) hX'
  have g' := G1 (X - 1) (by omega) (by omega)
  unfold ColGood at g g'
  split <;> omega

theorem zS_lt (F : Fits X₀ X₁ N cT) (X : Nat) (hX : X₀ ≤ X) (hX' : X + 1 < X₁)
    (hs : (cT X).slo < (cT X).shi) : zS cT X < N := by
  have ⟨h0, h1, h2, G1, G2, G3, G4⟩ := F
  unfold zS
  have g := G1 X hX (by omega)
  have g' := G1 (X + 1) (by omega) hX'
  unfold ColGood at g g'
  split <;> omega

/-- **Every cell of the board other than the first has a neighbor of smaller rank.** -/
theorem rS_parent (F : Fits X₀ X₁ N cT) (X Y : Nat) (hS : SN X₀ X₁ cT X Y)
    (hroot : ¬ (X = X₀ ∧ Y = (cT X₀).lo)) :
    ∃ X' Y', SN X₀ X₁ cT X' Y' ∧ AdjN X' Y' X Y ∧ rS X₀ N cT X' Y' < rS X₀ N cT X Y := by
  have ⟨h0, h1, h2, G1, G2, G3, G4⟩ := F
  obtain ⟨hX, hX', hin⟩ := hS
  have g := G1 X hX hX'
  unfold ColGood at g
  obtain ⟨⟨glo, gne, gside⟩, ghi, gshi⟩ := g
  have hK : ∀ T, 1 ≤ T → T * (N + 1) = (T - 1) * (N + 1) + (N + 1) := by
    intro T hT
    obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.succ_mul]
  by_cases hm : (cT X).lo ≤ Y ∧ Y < (cT X).hi
  · -- a cell of the main part
    have hr : ∀ Y', (cT X).lo ≤ Y' ∧ Y' < (cT X).hi →
        rS X₀ N cT X Y' = X * (N + 1) + adist Y' (spine X₀ cT X) := by
      intro Y' hY'
      unfold rS
      rw [ite_eq_left hY']
    have hsp : (cT X).lo ≤ spine X₀ cT X ∧ spine X₀ cT X < (cT X).hi ∧
        (X₀ < X → (cT (X - 1)).lo ≤ spine X₀ cT X ∧ spine X₀ cT X < (cT (X - 1)).hi) := by
      unfold spine
      by_cases hx : X = X₀
      · rw [ite_eq_left hx]; omega
      · rw [ite_eq_right hx]
        have l := (G2 (X - 1) (by omega) (by omega)).1
        rw [show X - 1 + 1 = X by omega] at l
        omega
    by_cases hY : Y = spine X₀ cT X
    · -- the cell on the spine: go to the previous column
      have hXgt : X₀ < X := by
        rcases Nat.lt_or_ge X₀ X with h | h
        · exact h
        · exfalso
          have hx : X = X₀ := by omega
          apply hroot
          refine ⟨hx, ?_⟩
          rw [hY]
          unfold spine
          rw [ite_eq_left hx, hx]
      have hprev := hsp.2.2 hXgt
      refine ⟨X - 1, Y, ⟨by omega, by omega, Or.inl (by rw [hY]; exact hprev)⟩,
        Or.inr ⟨rfl, Or.inl (by omega)⟩, ?_⟩
      rw [hr Y hm]
      have hsl := spine_lt F (X - 1) (by omega) (by omega)
      unfold rS
      rw [ite_eq_left (by rw [hY]; exact hprev)]
      have := hK X (by omega)
      unfold adist
      omega
    · -- move along the column toward the spine
      rcases Nat.lt_or_ge Y (spine X₀ cT X) with hlt | hge
      · refine ⟨X, Y + 1, ⟨hX, hX', Or.inl (by omega)⟩, Or.inl ⟨rfl, Or.inr rfl⟩, ?_⟩
        rw [hr Y hm, hr (Y + 1) (by omega)]
        unfold adist
        omega
      · refine ⟨X, Y - 1, ⟨hX, hX', Or.inl (by omega)⟩, Or.inl ⟨rfl, Or.inl (by omega)⟩, ?_⟩
        rw [hr Y hm, hr (Y - 1) (by omega)]
        unfold adist
        omega
  · -- a cell of the side part
    have hs : (cT X).slo ≤ Y ∧ Y < (cT X).shi := by
      rcases hin with h | h
      · exact absurd h hm
      · exact h
    have gs := gside (by omega)
    by_cases hn : (cT X).shi < (cT X).lo
    · -- the side part lies to the north
      have hXgt : X₀ < X := by
        rcases Nat.lt_or_ge X₀ X with h | h
        · exact h
        · exfalso
          have hx : X = X₀ := by omega
          rw [hx] at hs
          omega
      have hr : ∀ Y', (cT X).slo ≤ Y' ∧ Y' < (cT X).shi →
          rS X₀ N cT X Y' = X * (N + 1) + adist Y' (zN cT X) := by
        intro Y' hY'
        unfold rS
        rw [ite_eq_right (by omega : ¬ ((cT X).lo ≤ Y' ∧ Y' < (cT X).hi)), ite_eq_left hn]
      have l := (G2 (X - 1) (by omega) (by omega)).2.2.1
      rw [show X - 1 + 1 = X by omega] at l
      have l' := l ⟨by omega, hn⟩
      have gp := G1 (X - 1) (by omega) (by omega)
      unfold ColGood at gp
      have hz : (cT X).slo ≤ zN cT X ∧ zN cT X < (cT X).shi ∧ (cT (X - 1)).In (zN cT X) ∧
          ((cT (X - 1)).north → X₀ < X - 1) := by
        unfold zN
        by_cases hpn : (cT (X - 1)).north
        · have l'' := l'.1 hpn
          rw [ite_eq_left hpn]
          refine ⟨by omega, by omega, Or.inr (by omega), fun _ => ?_⟩
          rcases Nat.lt_or_ge X₀ (X - 1) with h | h
          · exact h
          · exfalso
            have hx : X - 1 = X₀ := by omega
            rw [hx] at hpn
            omega
        · have l'' := l'.2 hpn
          rw [ite_eq_right hpn]
          exact ⟨by omega, by omega, Or.inl (by omega), fun h => absurd h hpn⟩
      by_cases hY : Y = zN cT X
      · refine ⟨X - 1, Y, ⟨by omega, by omega, by rw [hY]; exact hz.2.2.1⟩,
          Or.inr ⟨rfl, Or.inl (by omega)⟩, ?_⟩
        rw [hr Y hs]
        have := hK X (by omega)
        unfold rS
        by_cases hpm : (cT (X - 1)).lo ≤ Y ∧ Y < (cT (X - 1)).hi
        · rw [ite_eq_left hpm]
          have hsl := spine_lt F (X - 1) (by omega) (by omega)
          unfold adist
          omega
        · rw [ite_eq_right hpm]
          have hps : (cT (X - 1)).slo ≤ Y ∧ Y < (cT (X - 1)).shi := by
            rcases hz.2.2.1 with h | h
            · rw [← hY] at h; exact absurd h hpm
            · rw [← hY] at h; exact h
          have hpn : (cT (X - 1)).north := by
            unfold zN at hY
            by_cases hpn : (cT (X - 1)).north
            · exact hpn
            · exfalso
              have l'' := l'.2 hpn
              rw [ite_eq_right hpn] at hY
              omega
          rw [ite_eq_left hpn.2]
          have hzl := zN_lt F (X - 1) (hz.2.2.2 hpn) (by omega)
            (by omega)
          unfold adist
          omega
      · rcases Nat.lt_or_ge Y (zN cT X) with hlt | hge
        · refine ⟨X, Y + 1, ⟨hX, hX', Or.inr (by omega)⟩, Or.inl ⟨rfl, Or.inr rfl⟩, ?_⟩
          rw [hr Y hs, hr (Y + 1) (by omega)]
          unfold adist
          omega
        · refine ⟨X, Y - 1, ⟨hX, hX', Or.inr (by omega)⟩, Or.inl ⟨rfl, Or.inl (by omega)⟩, ?_⟩
          rw [hr Y hs, hr (Y - 1) (by omega)]
          unfold adist
          omega
    · -- the side part lies to the south
      have hsouth : (cT X).south := ⟨by omega, by omega⟩
      have hXlt : X + 1 < X₁ := by
        rcases Nat.lt_or_ge (X + 1) X₁ with h | h
        · exact h
        · exfalso
          have hx : X = X₁ - 1 := by omega
          rw [hx] at hs
          omega
      have hr : ∀ Y', (cT X).slo ≤ Y' ∧ Y' < (cT X).shi →
          rS X₀ N cT X Y' = (2 * N + 2 - X) * (N + 1) + adist Y' (zS cT X) := by
        intro Y' hY'
        unfold rS
        rw [ite_eq_right (by omega : ¬ ((cT X).lo ≤ Y' ∧ Y' < (cT X).hi)), ite_eq_right hn]
      have l := (G2 X hX hXlt).2.1 hsouth
      have gn := G1 (X + 1) (by omega) hXlt
      unfold ColGood at gn
      have hz : (cT X).slo ≤ zS cT X ∧ zS cT X < (cT X).shi ∧ (cT (X + 1)).In (zS cT X) := by
        unfold zS
        by_cases hns : (cT (X + 1)).south
        · have l'' := l.1 hns
          rw [ite_eq_left hns]
          exact ⟨by omega, by omega, Or.inr (by omega)⟩
        · have l'' := l.2 hns
          rw [ite_eq_right hns]
          exact ⟨by omega, by omega, Or.inl (by omega)⟩
      by_cases hY : Y = zS cT X
      · refine ⟨X + 1, Y, ⟨by omega, hXlt, by rw [hY]; exact hz.2.2⟩,
          Or.inr ⟨rfl, Or.inr rfl⟩, ?_⟩
        rw [hr Y hs]
        have e1 : (2 * N + 2 - X) * (N + 1) = (2 * N + 2 - (X + 1)) * (N + 1) + (N + 1) := by
          have := hK (2 * N + 2 - X) (by omega)
          rw [this, show 2 * N + 2 - X - 1 = 2 * N + 2 - (X + 1) by omega]
        have e2 : (X + 1) * (N + 1) + (N + 1) ≤ (2 * N + 2 - X) * (N + 1) := by
          have := Nat.mul_le_mul_right (N + 1) (show X + 2 ≤ 2 * N + 2 - X by omega)
          have e3 : (X + 2) * (N + 1) = (X + 1) * (N + 1) + (N + 1) := Nat.succ_mul _ _
          omega
        unfold rS
        by_cases hnm : (cT (X + 1)).lo ≤ Y ∧ Y < (cT (X + 1)).hi
        · rw [ite_eq_left hnm]
          have hsl := spine_lt F (X + 1) (by omega) hXlt
          unfold adist
          omega
        · rw [ite_eq_right hnm]
          have hns : (cT (X + 1)).slo ≤ Y ∧ Y < (cT (X + 1)).shi := by
            rcases hz.2.2 with h | h
            · rw [← hY] at h; exact absurd h hnm
            · rw [← hY] at h; exact h
          have hns' : (cT (X + 1)).south := by
            unfold zS at hY
            by_cases hns' : (cT (X + 1)).south
            · exact hns'
            · exfalso
              have l'' := l.2 hns'
              rw [ite_eq_right hns'] at hY
              omega
          rw [ite_eq_right (by omega : ¬ (cT (X + 1)).shi < (cT (X + 1)).lo)]
          have hX2 : X + 1 + 1 < X₁ := by
            rcases Nat.lt_or_ge (X + 1 + 1) X₁ with h | h
            · exact h
            · exfalso
              have hx : X + 1 = X₁ - 1 := by omega
              rw [hx] at hns
              omega
          have hzl := zS_lt F (X + 1) (by omega) hX2 (by omega)
          unfold adist
          omega
      · rcases Nat.lt_or_ge Y (zS cT X) with hlt | hge
        · refine ⟨X, Y + 1, ⟨hX, hX', Or.inr (by omega)⟩, Or.inl ⟨rfl, Or.inr rfl⟩, ?_⟩
          rw [hr Y hs, hr (Y + 1) (by omega)]
          unfold adist
          omega
        · refine ⟨X, Y - 1, ⟨hX, hX', Or.inr (by omega)⟩, Or.inl ⟨rfl, Or.inl (by omega)⟩, ?_⟩
          rw [hr Y hs, hr (Y - 1) (by omega)]
          unfold adist
          omega

/-! ## The cells outside the board -/

theorem rC_out (X Y : Nat) (h : ¬ (X₀ ≤ X ∧ X < X₁)) : rC X₀ X₁ N cT X Y = X + Y := by
  unfold rC
  rw [ite_eq_left h]

theorem rC_above (X Y : Nat) (h : X₀ ≤ X ∧ X < X₁)
    (hA : Y < (cT X).lo ∧ ((cT X).slo < (cT X).shi → Y < (cT X).slo)) :
    rC X₀ X₁ N cT X Y = X + Y := by
  unfold rC
  rw [ite_eq_right (fun h' => h' h), ite_eq_left hA]

theorem rC_below (X Y : Nat) (h : X₀ ≤ X ∧ X < X₁)
    (hA : ¬ (Y < (cT X).lo ∧ ((cT X).slo < (cT X).shi → Y < (cT X).slo)))
    (hB : (cT X).hi ≤ Y ∧ ((cT X).slo < (cT X).shi → (cT X).shi ≤ Y)) :
    rC X₀ X₁ N cT X Y = 3 * N + 1 + X + (N - Y) := by
  unfold rC
  rw [ite_eq_right (fun h' => h' h), ite_eq_right hA, ite_eq_left hB]

theorem rC_north (X Y : Nat) (h : X₀ ≤ X ∧ X < X₁)
    (hA : ¬ (Y < (cT X).lo ∧ ((cT X).slo < (cT X).shi → Y < (cT X).slo)))
    (hB : ¬ ((cT X).hi ≤ Y ∧ ((cT X).slo < (cT X).shi → (cT X).shi ≤ Y)))
    (hn : (cT X).shi < (cT X).lo) :
    rC X₀ X₁ N cT X Y = 6 * N + 2 + (N - X) + ((cT X).lo - 1 - Y) := by
  unfold rC
  rw [ite_eq_right (fun h' => h' h), ite_eq_right hA, ite_eq_right hB, ite_eq_left hn]

theorem rC_south (X Y : Nat) (h : X₀ ≤ X ∧ X < X₁)
    (hA : ¬ (Y < (cT X).lo ∧ ((cT X).slo < (cT X).shi → Y < (cT X).slo)))
    (hB : ¬ ((cT X).hi ≤ Y ∧ ((cT X).slo < (cT X).shi → (cT X).shi ≤ Y)))
    (hn : ¬ (cT X).shi < (cT X).lo) :
    rC X₀ X₁ N cT X Y = 6 * N + 2 + X + (Y - (cT X).hi) := by
  unfold rC
  rw [ite_eq_right (fun h' => h' h), ite_eq_right hA, ite_eq_right hB, ite_eq_right hn]

/-- A cell of the row `0` lies outside the board, and its rank is its time. -/
theorem row_zero (F : Fits X₀ X₁ N cT) (T : Nat) :
    ¬ SN X₀ X₁ cT T 0 ∧ rC X₀ X₁ N cT T 0 = T := by
  have ⟨h0, h1, h2, G1, G2, G3, G4⟩ := F
  by_cases hT : X₀ ≤ T ∧ T < X₁
  · have g := G1 T hT.1 hT.2
    unfold ColGood at g
    refine ⟨?_, ?_⟩
    · rintro ⟨_, _, hin⟩
      unfold Col.In at hin
      omega
    · rw [rC_above T 0 hT (by omega)]
      rfl
  · refine ⟨fun h => hT ⟨h.1, h.2.1⟩, ?_⟩
    rw [rC_out T 0 hT]
    rfl

/-- A cell of the row `N` lies outside the board, and its rank is bounded. -/
theorem row_last (F : Fits X₀ X₁ N cT) (T : Nat) (hT' : T ≤ N) :
    ¬ SN X₀ X₁ cT T N ∧ rC X₀ X₁ N cT T N ≤ 3 * N + 1 + T := by
  have ⟨h0, h1, h2, G1, G2, G3, G4⟩ := F
  by_cases hT : X₀ ≤ T ∧ T < X₁
  · have g := G1 T hT.1 hT.2
    unfold ColGood at g
    refine ⟨?_, ?_⟩
    · rintro ⟨_, _, hin⟩
      unfold Col.In at hin
      omega
    · rw [rC_below T N hT (by omega) (by omega)]
      omega
  · refine ⟨fun h => hT ⟨h.1, h.2.1⟩, ?_⟩
    rw [rC_out T N hT]
    omega

/-- **Every cell of the box outside the board, other than the corner, has a neighbor of
smaller rank outside the board.** -/
theorem rC_parent (F : Fits X₀ X₁ N cT) (X Y : Nat) (hX : X ≤ N) (hY : Y ≤ N)
    (hS : ¬ SN X₀ X₁ cT X Y) (h00 : ¬ (X = 0 ∧ Y = 0)) :
    ∃ X' Y', X' ≤ N ∧ Y' ≤ N ∧ ¬ SN X₀ X₁ cT X' Y' ∧ AdjN X' Y' X Y ∧
      rC X₀ X₁ N cT X' Y' < rC X₀ X₁ N cT X Y := by
  have ⟨h0, h1, h2, G1, G2, G3, G4⟩ := F
  by_cases hT : X₀ ≤ X ∧ X < X₁
  · have g := G1 X hT.1 hT.2
    unfold ColGood at g
    have hnin : ¬ (cT X).In Y := fun h => hS ⟨hT.1, hT.2, h⟩
    unfold Col.In at hnin
    have hSX : ∀ Y', ¬ (((cT X).lo ≤ Y' ∧ Y' < (cT X).hi) ∨ ((cT X).slo ≤ Y' ∧ Y' < (cT X).shi)) →
        ¬ SN X₀ X₁ cT X Y' := fun Y' h h' => h h'.2.2
    by_cases hA : Y < (cT X).lo ∧ ((cT X).slo < (cT X).shi → Y < (cT X).slo)
    · -- above the column
      rw [rC_above X Y hT hA]
      by_cases hY0 : Y = 0
      · have r := row_zero F (X - 1)
        refine ⟨X - 1, 0, by omega, by omega, r.1, Or.inr ⟨by omega, Or.inl (by omega)⟩, ?_⟩
        rw [r.2]
        omega
      · refine ⟨X, Y - 1, hX, by omega, hSX _ (by omega), Or.inl ⟨rfl, Or.inl (by omega)⟩, ?_⟩
        rw [rC_above X (Y - 1) hT (by omega)]
        omega
    · by_cases hB : (cT X).hi ≤ Y ∧ ((cT X).slo < (cT X).shi → (cT X).shi ≤ Y)
      · -- below the column
        rw [rC_below X Y hT hA hB]
        by_cases hYN : Y = N
        · have r := row_last F (X - 1) (by omega)
          refine ⟨X - 1, N, by omega, Nat.le_refl _, r.1,
            Or.inr ⟨by omega, Or.inl (by omega)⟩, ?_⟩
          omega
        · refine ⟨X, Y + 1, hX, by omega, hSX _ (by omega), Or.inl ⟨rfl, Or.inr rfl⟩, ?_⟩
          rw [rC_below X (Y + 1) hT (by omega) (by omega)]
          omega
      · have hside : (cT X).slo < (cT X).shi := by omega
        by_cases hn : (cT X).shi < (cT X).lo
        · -- between a side part to the north and the main part
          rw [rC_north X Y hT hA hB hn]
          by_cases hY1 : Y + 1 = (cT X).lo
          · by_cases hXl : X + 1 < X₁
            · have g' := G1 (X + 1) (by omega) hXl
              unfold ColGood at g'
              have l := (G2 X hT.1 hXl).2.2.2.1 ⟨hside, hn⟩
              have hSX' : ¬ SN X₀ X₁ cT (X + 1) Y := by
                rintro ⟨_, _, hin⟩
                unfold Col.In at hin
                omega
              refine ⟨X + 1, Y, by omega, hY, hSX', Or.inr ⟨rfl, Or.inr rfl⟩, ?_⟩
              by_cases hn' : (cT (X + 1)).north
              · have e := l.1 hn'
                rw [rC_north (X + 1) Y ⟨by omega, hXl⟩ (by omega) (by omega) hn'.2]
                omega
              · rw [rC_above (X + 1) Y ⟨by omega, hXl⟩ (by omega)]
                omega
            · refine ⟨X + 1, Y, by omega, hY, fun h => by have := h.2.1; omega,
                Or.inr ⟨rfl, Or.inr rfl⟩, ?_⟩
              rw [rC_out (X + 1) Y (by omega)]
              omega
          · refine ⟨X, Y + 1, hX, by omega, hSX _ (by omega), Or.inl ⟨rfl, Or.inr rfl⟩, ?_⟩
            rw [rC_north X (Y + 1) hT (by omega) (by omega) hn]
            omega
        · -- between the main part and a side part to the south
          rw [rC_south X Y hT hA hB hn]
          by_cases hY1 : Y = (cT X).hi
          · by_cases hXl : X₀ ≤ X - 1
            · have g' := G1 (X - 1) hXl (by omega)
              unfold ColGood at g'
              have l := (G2 (X - 1) hXl (by omega)).2.2.2.2
              rw [show X - 1 + 1 = X by omega] at l
              have e := l ⟨hside, by omega⟩
              have hSX' : ¬ SN X₀ X₁ cT (X - 1) Y := by
                rintro ⟨_, _, hin⟩
                unfold Col.In at hin
                omega
              refine ⟨X - 1, Y, by omega, hY, hSX', Or.inr ⟨rfl, Or.inl (by omega)⟩, ?_⟩
              by_cases hB' : (cT (X - 1)).hi ≤ Y ∧
                  ((cT (X - 1)).slo < (cT (X - 1)).shi → (cT (X - 1)).shi ≤ Y)
              · rw [rC_below (X - 1) Y ⟨hXl, by omega⟩ (by omega) hB']
                omega
              · rw [rC_south (X - 1) Y ⟨hXl, by omega⟩ (by omega) hB' (by omega)]
                omega
            · refine ⟨X - 1, Y, by omega, hY, fun h => by have := h.1; omega,
                Or.inr ⟨rfl, Or.inl (by omega)⟩, ?_⟩
              rw [rC_out (X - 1) Y (by omega)]
              omega
          · refine ⟨X, Y - 1, hX, by omega, hSX _ (by omega), Or.inl ⟨rfl, Or.inl (by omega)⟩, ?_⟩
            rw [rC_south X (Y - 1) hT (by omega) (by omega) hn]
            omega
  · -- outside the times of the board
    rw [rC_out X Y hT]
    by_cases hY0 : Y = 0
    · have r := row_zero F (X - 1)
      refine ⟨X - 1, 0, by omega, by omega, r.1, Or.inr ⟨by omega, Or.inl (by omega)⟩, ?_⟩
      rw [r.2]
      omega
    · refine ⟨X, Y - 1, hX, by omega, fun h => hT ⟨h.1, h.2.1⟩,
        Or.inl ⟨rfl, Or.inl (by omega)⟩, ?_⟩
      rw [rC_out X (Y - 1) hT]
      omega

/-- **Columns that fit together form a region.** -/
theorem isRegion_of_fits (F : Fits X₀ X₁ N cT) :
    IsRegion (fun p : Cell => 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ SN X₀ X₁ cT p.1.toNat p.2.toNat) := by
  have ⟨h0, h1, h2, G1, G2, G3, G4⟩ := F
  have adj : ∀ (X' Y' : Nat) (c : Cell), 0 ≤ c.1 → 0 ≤ c.2 → AdjN X' Y' c.1.toNat c.2.toNat →
      Adjacent ((X' : Int), (Y' : Int)) c := by
    intro X' Y' c h1 h2 h
    unfold AdjN at h
    unfold Adjacent
    dsimp only
    omega
  apply isRegion_of_ranks _ N _ (((X₀ : Nat) : Int), (((cT X₀).lo : Nat) : Int)) _
    (fun c => rS X₀ N cT c.1.toNat c.2.toNat) (fun c => rC X₀ X₁ N cT c.1.toNat c.2.toNat)
  · -- the cells of the board have smaller neighbors
    rintro ⟨cx, cy⟩ ⟨hx, hy, hS⟩ hne
    dsimp only at hx hy hS
    obtain ⟨X', Y', hS', hadj, hlt⟩ := rS_parent F cx.toNat cy.toNat hS (by
      rintro ⟨e1, e2⟩
      apply hne
      rw [Prod.mk.injEq]
      omega)
    refine ⟨((X' : Int), (Y' : Int)), ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩,
      adj X' Y' (cx, cy) hx hy hadj, ?_⟩
    · simpa using hS'
    · simpa using hlt
  · -- the other cells of the box have smaller neighbors
    rintro ⟨cx, cy⟩ hbox hnS hne
    unfold InBox at hbox
    dsimp only at hbox
    obtain ⟨X', Y', hX', hY', hS', hadj, hlt⟩ := rC_parent F cx.toNat cy.toNat (by omega)
      (by omega) (fun h => hnS ⟨hbox.1, hbox.2.2.1, h⟩) (by
      rintro ⟨e1, e2⟩
      apply hne
      rw [Prod.mk.injEq]
      omega)
    refine ⟨((X' : Int), (Y' : Int)), ?_, ?_, adj X' Y' (cx, cy) hbox.1 hbox.2.2.1 hadj, ?_⟩
    · unfold InBox
      dsimp only
      omega
    · rintro ⟨_, _, h⟩
      apply hS'
      simpa using h
    · simpa using hlt
  · -- the cells of the board lie inside the box
    rintro ⟨cx, cy⟩ ⟨hx, hy, hS⟩
    dsimp only at hx hy hS ⊢
    obtain ⟨hX, hX', hin⟩ := hS
    have g := G1 _ hX hX'
    unfold ColGood at g
    unfold Col.In at hin
    omega
  · -- the root
    have g := G1 X₀ (Nat.le_refl _) h1
    unfold ColGood at g
    refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
    simp only [Int.toNat_natCast]
    exact ⟨Nat.le_refl _, h1, Or.inl ⟨Nat.le_refl _, g.1.2.1⟩⟩

end abstract

end Tiling
