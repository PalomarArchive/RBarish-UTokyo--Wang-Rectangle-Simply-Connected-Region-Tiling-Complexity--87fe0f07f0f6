module

public import Tiling.Wang4.HtStep0
public import Tiling.Wang4.HtSolve
import Lean.Elab.Tactic.Omega

/-!
# The palette `{1, 2, 4, 9}`: the system of the heights in natural coordinates

The conditions on the heights at the free cells (`RowCellOK`) form a system of constraints
closed under maxima on the cuts `(X, Y)` in natural coordinates (`rowCons`): a step constraint
for the two cuts of every free cell, parity constraints at the boundary edges, differences at
the south boundary and with the cell below, and `b ≤ max a c` with the cell below. A natural
assignment satisfies the system exactly if its integer version satisfies the conditions at
every free cell (`rowCons_holds_iff`).

The rules of the propagation of upper bounds for this system are listed explicitly in
`RowRule` (`ruleStep_rowCons_iff`), as the conditions that a formula on the word tests.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo

section

variable (S : Cell → Prop) (frame : Cell → Side → Nat)

/-- A free cell in natural coordinates. -/
def FreeN (X Y : Nat) : Prop := Free S frame ((X : Int), (Y : Int))

/-- The frame of the free cells in natural coordinates. -/
noncomputable def frN (X Y : Nat) (d : Side) : Nat := freeFrame S frame ((X : Int), (Y : Int)) d

/-- The constraints on the heights of the cuts of the free cells. -/
def rowCons : Con (Nat × Nat) → Prop
  | .step a b q => ∃ X Y, FreeN S frame X Y ∧ a = (X - 1, Y) ∧ b = (X, Y) ∧ q = oddB (X - 1)
  | .par v p => ∃ X Y, FreeN S frame X Y ∧
      ((¬ FreeN S frame (X - 1) Y ∧ v = (X - 1, Y) ∧ p = oddB (X - 1 + frN S frame X Y .west)) ∨
        (¬ FreeN S frame (X + 1) Y ∧ v = (X, Y) ∧ p = oddB (X + frN S frame X Y .east)) ∨
        (¬ FreeN S frame X (Y - 1) ∧ frN S frame X Y .north = 1 ∧ v = (X - 1, Y) ∧
          p = oddB X))
  | .diff v w k => ∃ X Y, FreeN S frame X Y ∧
      ((¬ FreeN S frame X (Y + 1) ∧ v = (X, Y) ∧ w = (X - 1, Y) ∧ k = 0) ∨
        (FreeN S frame X (Y + 1) ∧ v = (X, Y + 1) ∧ w = (X - 1, Y) ∧ k = 1))
  | .maxle v w z => ∃ X Y, FreeN S frame X Y ∧ FreeN S frame X (Y + 1) ∧ v = (X, Y) ∧
      w = (X - 1, Y) ∧ z = (X - 1, Y + 1)

/-- The variables of the system: the two cuts of every free cell. -/
def rowVar (p : Nat × Nat) : Prop :=
  ∃ X Y, FreeN S frame X Y ∧ (p = (X - 1, Y) ∨ p = (X, Y))

/-- The rules of the propagation of upper bounds for the system, one by one. -/
def RowRule (A : Nat × Nat → Nat → Prop) (x y w : Nat) : Prop :=
  (FreeN S frame x y ∧ ¬ FreeN S frame x (y + 1) ∧ ∃ w₀, w₀ ≤ w ∧ A (x - 1, y) w₀) ∨
  (1 ≤ y ∧ FreeN S frame x (y - 1) ∧ FreeN S frame x y ∧
    ∃ w₀, w₀ + 1 ≤ w ∧ A (x - 1, y - 1) w₀) ∨
  (FreeN S frame (x + 1) y ∧ ¬ FreeN S frame x y ∧ A (x, y) (w + 1) ∧
    oddB w ≠ oddB (x + frN S frame (x + 1) y .west)) ∨
  (FreeN S frame x y ∧ ¬ FreeN S frame (x + 1) y ∧ A (x, y) (w + 1) ∧
    oddB w ≠ oddB (x + frN S frame x y .east)) ∨
  (FreeN S frame (x + 1) y ∧ ¬ FreeN S frame (x + 1) (y - 1) ∧
    frN S frame (x + 1) y .north = 1 ∧ A (x, y) (w + 1) ∧ oddB w ≠ oddB (x + 1)) ∨
  (FreeN S frame x y ∧ FreeN S frame x (y + 1) ∧ A (x - 1, y) w ∧ A (x - 1, y + 1) w) ∨
  (FreeN S frame (x + 1) y ∧ A (x + 1, y) w) ∨
  (FreeN S frame x y ∧ ∃ w₀, w₀ + 1 ≤ w ∧ A (x - 1, y) w₀) ∨
  (FreeN S frame x y ∧ A (x - 1, y) w ∧ oddB (w - 1) ≠ oddB (x - 1))

end

theorem oddB_eq_iff (m k : Nat) : oddB m = oddB k ↔ ((k : Int) - m) % 2 = 0 := by
  unfold oddB
  by_cases hm : m % 2 = 1 <;> by_cases hk : k % 2 = 1 <;> simp [hm, hk] <;> omega

section

variable {S : Cell → Prop} {frame : Cell → Side → Nat}

/-- **The rules of the system.** -/
theorem ruleStep_rowCons_iff (hpos : ∀ c, S c → 1 ≤ c.1 ∧ 1 ≤ c.2) (A : Nat × Nat → Nat → Prop)
    (x y w : Nat) : RuleStep (rowCons S frame) A (x, y) w ↔ RowRule S frame A x y w := by
  have hX : ∀ X Y, FreeN S frame X Y → 1 ≤ X ∧ 1 ≤ Y := by
    intro X Y h
    have := hpos _ h.1
    simp only at this
    omega
  unfold RuleStep RowRule
  constructor
  · rintro (⟨v, k, w₀, ⟨X, Y, hf, ⟨hn, h1, h2, rfl⟩ | ⟨hn, h1, h2, rfl⟩⟩, hA, hk⟩ |
      ⟨b, ⟨X, Y, hf, ⟨hn, h1, rfl⟩ | ⟨hn, h1, rfl⟩ | ⟨hn, hfr, h1, rfl⟩⟩, hA, hb⟩ |
      ⟨v, z, ⟨X, Y, hf, hf', h1, h2, h3⟩, hA, hA'⟩ |
      ⟨b, q, ⟨X, Y, hf, h1, h2, h3⟩, hA⟩ |
      ⟨a, q, w₀, ⟨X, Y, hf, h1, h2, rfl⟩, hA, hw⟩ |
      ⟨a, q, ⟨X, Y, hf, h1, h2, rfl⟩, hA, hq⟩)
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      subst h2
      exact Or.inl ⟨hf, hn, w₀, by omega, hA⟩
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      subst h2
      have := hX _ _ hf
      refine Or.inr (Or.inl ⟨by omega, ?_, ?_, w₀, by omega, ?_⟩)
      · rw [show Y + 1 - 1 = Y by omega]; exact hf
      · exact hn
      · rw [show Y + 1 - 1 = Y by omega]; exact hA
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨h1, rfl⟩ := h1
      have := hX _ _ hf
      have hX1 : X = x + 1 := by omega
      subst hX1
      rw [show x + 1 - 1 = x by omega] at hn hb
      exact Or.inr (Or.inr (Or.inl ⟨hf, hn, hA, hb⟩))
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, hn, hA, hb⟩)))
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨h1, rfl⟩ := h1
      have := hX _ _ hf
      have hX1 : X = x + 1 := by omega
      subst hX1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, hn, hfr, hA, hb⟩))))
    · simp only [Prod.mk.injEq] at h1 h2 h3
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨rfl, rfl⟩ := h3
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, hf', hA, hA'⟩)))))
    · simp only [Prod.mk.injEq] at h1 h2
      obtain ⟨h1, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      have := hX _ _ hf
      have hX1 : X = x + 1 := by omega
      subst hX1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, hA⟩))))))
    · simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      subst h1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hf, w₀, hw, hA⟩)))))))
    · simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      subst h1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf, hA, hq⟩)))))))
  · rintro (⟨hf, hn, w₀, hw, hA⟩ | ⟨hy, hf, hf', w₀, hw, hA⟩ | ⟨hf, hn, hA, hb⟩ |
      ⟨hf, hn, hA, hb⟩ | ⟨hf, hn, hfr, hA, hb⟩ | ⟨hf, hf', hA, hA'⟩ | ⟨hf, hA⟩ |
      ⟨hf, w₀, hw, hA⟩ | ⟨hf, hA, hq⟩)
    · exact Or.inl ⟨(x - 1, y), 0, w₀, ⟨x, y, hf, Or.inl ⟨hn, rfl, rfl, rfl⟩⟩, hA, by omega⟩
    · refine Or.inl ⟨(x - 1, y - 1), 1, w₀, ⟨x, y - 1, hf, Or.inr ⟨?_, ?_, rfl, rfl⟩⟩, hA,
        by omega⟩
      · rw [show y - 1 + 1 = y by omega]; exact hf'
      · rw [show y - 1 + 1 = y by omega]
    · refine Or.inr (Or.inl ⟨_, ⟨x + 1, y, hf, Or.inl ⟨?_, ?_, ?_⟩⟩, hA, hb⟩)
      · rw [show x + 1 - 1 = x by omega]; exact hn
      · rw [show x + 1 - 1 = x by omega]
      · rw [show x + 1 - 1 = x by omega]
    · exact Or.inr (Or.inl ⟨_, ⟨x, y, hf, Or.inr (Or.inl ⟨hn, rfl, rfl⟩)⟩, hA, hb⟩)
    · refine Or.inr (Or.inl ⟨_, ⟨x + 1, y, hf, Or.inr (Or.inr ⟨hn, hfr, ?_, rfl⟩)⟩, hA, hb⟩)
      rw [show x + 1 - 1 = x by omega]
    · exact Or.inr (Or.inr (Or.inl ⟨_, _, ⟨x, y, hf, hf', rfl, rfl, rfl⟩, hA, hA'⟩))
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, ⟨x + 1, y, hf, ?_, rfl, rfl⟩, hA⟩)))
      rw [show x + 1 - 1 = x by omega]
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, w₀, ⟨x, y, hf, rfl, rfl, rfl⟩, hA,
        hw⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, ⟨x, y, hf, rfl, rfl, rfl⟩, hA, hq⟩))))

/-- The integer heights of a natural assignment. -/
def liftG (G : Nat × Nat → Nat) (v : Cell) : Int := (G (v.1.toNat, v.2.toNat) : Int)

theorem freeN_iff {X Y : Nat} : FreeN S frame X Y ↔ Free S frame ((X : Int), (Y : Int)) :=
  Iff.rfl

/-- **The system and the conditions at the free cells.** A natural assignment satisfies the
system exactly if its integer version satisfies the conditions at every free cell. -/
theorem rowCons_holds_iff (hpos : ∀ c, S c → 1 ≤ c.1 ∧ 1 ≤ c.2) (G : Nat × Nat → Nat) :
    (∀ con, rowCons S frame con → con.Holds G) ↔
      ∀ c, Free S frame c → RowCellOK (Free S frame) (freeFrame S frame) (liftG G) c := by
  -- the conditions at a free cell in natural coordinates
  have key : ∀ X Y : Nat, 1 ≤ X → 1 ≤ Y →
      (RowCellOK (Free S frame) (freeFrame S frame) (liftG G) ((X : Int), (Y : Int)) ↔
        (G (X - 1, Y) ≤ G (X, Y) ∧ G (X, Y) ≤ G (X - 1, Y) + 1 ∧
          (G (X, Y) = G (X - 1, Y) + 1 → oddB (G (X - 1, Y)) = oddB (X - 1))) ∧
        (¬ FreeN S frame (X - 1) Y →
          oddB (G (X - 1, Y)) = oddB (X - 1 + frN S frame X Y .west)) ∧
        (¬ FreeN S frame (X + 1) Y → oddB (G (X, Y)) = oddB (X + frN S frame X Y .east)) ∧
        (¬ FreeN S frame X (Y - 1) → frN S frame X Y .north = 1 →
          oddB (G (X - 1, Y)) = oddB X) ∧
        (¬ FreeN S frame X (Y + 1) → G (X, Y) = G (X - 1, Y)) ∧
        (FreeN S frame X (Y + 1) → G (X, Y + 1) ≤ G (X - 1, Y) + 1 ∧
          (G (X, Y) ≤ G (X - 1, Y) ∨ G (X, Y) ≤ G (X - 1, Y + 1)))) := by
    intro X Y hX hY
    have c1 : ((X : Int) - 1, (Y : Int)) = (((X - 1 : Nat) : Int), (Y : Int)) := by
      simp only [Prod.mk.injEq, and_true] <;> omega
    have c2 : ((X : Int) + 1, (Y : Int)) = (((X + 1 : Nat) : Int), (Y : Int)) := by
      simp only [Prod.mk.injEq, and_true] <;> omega
    have c3 : ((X : Int), (Y : Int) - 1) = ((X : Int), ((Y - 1 : Nat) : Int)) := by
      simp only [Prod.mk.injEq, true_and] <;> omega
    have c4 : ((X : Int), (Y : Int) + 1) = ((X : Int), ((Y + 1 : Nat) : Int)) := by
      simp only [Prod.mk.injEq, true_and] <;> omega
    have c5 : ((X : Int) - 1, (Y : Int) + 1) = (((X - 1 : Nat) : Int), ((Y + 1 : Nat) : Int)) := by
      simp only [Prod.mk.injEq] <;> omega
    unfold RowCellOK
    simp only []
    rw [c1, c2, c3, c4, c5]
    simp only [liftG, Int.toNat_natCast, ← freeN_iff]
    have o1 := oddB_eq_iff (G (X - 1, Y)) (X - 1)
    have o2 := oddB_eq_iff (G (X - 1, Y)) (X - 1 + frN S frame X Y .west)
    have o3 := oddB_eq_iff (G (X, Y)) (X + frN S frame X Y .east)
    have o4 := oddB_eq_iff (G (X - 1, Y)) X
    simp only [frN] at o2 o3 ⊢
    rw [o1, o2, o3, o4]
    constructor
    · rintro ⟨⟨a1, a2, a3⟩, a4, a5, a6, a7, a8⟩
      refine ⟨⟨by omega, by omega, fun h => by have := a3 (by omega); omega⟩, fun h => ?_,
        fun h => ?_, fun h hf => ?_, fun h => ?_, fun h => ?_⟩
      · have := a4 h; push_cast at this ⊢; omega
      · have := a5 h; push_cast at this ⊢; omega
      · have := a6 h hf; omega
      · have := a7 h; omega
      · have := a8 h; omega
    · rintro ⟨⟨a1, a2, a3⟩, a4, a5, a6, a7, a8⟩
      refine ⟨⟨by omega, by omega, fun h => by have := a3 (by omega); omega⟩, fun h => ?_,
        fun h => ?_, fun h hf => ?_, fun h => ?_, fun h => ?_⟩
      · have := a4 h; push_cast at this ⊢; omega
      · have := a5 h; push_cast at this ⊢; omega
      · have := a6 h hf; omega
      · have := a7 h; omega
      · have := a8 h; omega
  constructor
  · intro h c hc
    have hp := hpos c hc.1
    obtain ⟨cx, cy⟩ := c
    simp only at hp
    obtain ⟨X, rfl⟩ : ∃ X : Nat, cx = X := ⟨cx.toNat, by omega⟩
    obtain ⟨Y, rfl⟩ : ∃ Y : Nat, cy = Y := ⟨cy.toNat, by omega⟩
    have hf : FreeN S frame X Y := hc
    rw [key X Y (by omega) (by omega)]
    have s := h (.step (X - 1, Y) (X, Y) (oddB (X - 1))) ⟨X, Y, hf, rfl, rfl, rfl⟩
    simp only [Con.Holds] at s
    refine ⟨s, fun hn => ?_, fun hn => ?_, fun hn hfr => ?_, fun hn => ?_, fun hn => ?_⟩
    · exact h (.par _ _) ⟨X, Y, hf, Or.inl ⟨hn, rfl, rfl⟩⟩
    · exact h (.par _ _) ⟨X, Y, hf, Or.inr (Or.inl ⟨hn, rfl, rfl⟩)⟩
    · exact h (.par _ _) ⟨X, Y, hf, Or.inr (Or.inr ⟨hn, hfr, rfl, rfl⟩)⟩
    · have := h (.diff (X, Y) (X - 1, Y) 0) ⟨X, Y, hf, Or.inl ⟨hn, rfl, rfl, rfl⟩⟩
      simp only [Con.Holds] at this
      omega
    · have d := h (.diff (X, Y + 1) (X - 1, Y) 1) ⟨X, Y, hf, Or.inr ⟨hn, rfl, rfl, rfl⟩⟩
      have m := h (.maxle (X, Y) (X - 1, Y) (X - 1, Y + 1)) ⟨X, Y, hf, hn, rfl, rfl, rfl⟩
      simp only [Con.Holds] at d m
      exact ⟨by omega, m⟩
  · intro h con hcon
    have hX : ∀ X Y, FreeN S frame X Y → 1 ≤ X ∧ 1 ≤ Y := by
      intro X Y hf
      have := hpos _ hf.1
      simp only at this
      omega
    have hok : ∀ X Y, FreeN S frame X Y → _ := fun X Y hf =>
      (key X Y (hX X Y hf).1 (hX X Y hf).2).mp (h _ hf)
    cases con with
    | step a b q =>
      obtain ⟨X, Y, hf, rfl, rfl, rfl⟩ := hcon
      exact (hok X Y hf).1
    | par v p =>
      obtain ⟨X, Y, hf, ⟨hn, rfl, rfl⟩ | ⟨hn, rfl, rfl⟩ | ⟨hn, hfr, rfl, rfl⟩⟩ := hcon
      · exact (hok X Y hf).2.1 hn
      · exact (hok X Y hf).2.2.1 hn
      · exact (hok X Y hf).2.2.2.1 hn hfr
    | diff v w k =>
      obtain ⟨X, Y, hf, ⟨hn, rfl, rfl, rfl⟩ | ⟨hn, rfl, rfl, rfl⟩⟩ := hcon
      · have := (hok X Y hf).2.2.2.2.1 hn
        simp only [Con.Holds]
        omega
      · have := ((hok X Y hf).2.2.2.2.2 hn).1
        simp only [Con.Holds]
        omega
    | maxle v w z =>
      obtain ⟨X, Y, hf, hn, rfl, rfl, rfl⟩ := hcon
      exact ((hok X Y hf).2.2.2.2.2 hn).2

end

end Tiling.Wang4
