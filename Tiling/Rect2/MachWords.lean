module

public import Tiling.Rect2.MachPromise
public import Tiling.Rect2.TwoRect
import Lean.Elab.Tactic.Omega

/-!
# Words that describe sets of cells: reading, translating and transposing

A word describes the set of cells `(x, y)`, `x, y ≥ 1`, whose bit at the position
`2 pair x y` is `1`. This file collects the facts on such words that the polynomial-time
procedures for tilings by rectangles share:

* the pairing is injective and monotone (`pair_inj`, `pair_le_pair`);
* a formula evaluated on a word that starts with the input padded by zeros reads the cells of
  the input (`inSW_of_extends_pad`), also at neighbors with coordinates `x - 1` in natural
  numbers (`inSW_iff_wordCells`);
* tilings and connected complements do not change under translations (`tileable_translate`,
  `connected_translate`);
* the transposed word `transW u`, computed by one round, describes the transposed set
  (`wordCells_transW`); hence a decision under the promise `ComplConn` for the transposed sizes
  gives one for the sizes (`PromiseP.of_transpose`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## The pairing -/

theorem pair_lt_of_sum_lt {a b a' b' : Nat} (h : a + b < a' + b') : pair a b < pair a' b' := by
  unfold pair
  have h1 : (a + b + 1) * (a + b + 1) ≤ (a' + b') * (a' + b') :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (a + b + 1) * (a + b + 1) = (a + b) * (a + b) + 2 * (a + b) + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  omega

/-- **The pairing is injective.** -/
theorem pair_inj {a b a' b' : Nat} (h : pair a b = pair a' b') : a = a' ∧ b = b' := by
  rcases Nat.lt_trichotomy (a + b) (a' + b') with hs | hs | hs
  · exact absurd h (Nat.ne_of_lt (pair_lt_of_sum_lt hs))
  · unfold pair at h
    rw [hs] at h
    omega
  · exact absurd h (Nat.ne_of_gt (pair_lt_of_sum_lt hs))

/-- The pairing is monotone. -/
theorem pair_le_pair {a b a' b' : Nat} (ha : a ≤ a') (hb : b ≤ b') : pair a b ≤ pair a' b' := by
  unfold pair
  have : (a + b) * (a + b) ≤ (a' + b') * (a' + b') := Nat.mul_le_mul (by omega) (by omega)
  omega

/-! ## Reading the cells of the input -/

/-- On a word that starts with the input padded by zeros, the formula `inSF` with the guard
`|pad M u|` reads the cells of the input. -/
theorem inSW_of_extends_pad (M : NumExpr 1) {u w : Word} (h : Extends (pad M u) w) (x y : Nat) :
    InSW w (pad M u).length x y ↔ wordCells u ((x : Int), (y : Int)) := by
  rw [h.inSW, wordCells_natCast]
  simp only [cellBit, pad_eq_true]

/-- The same, for the input itself. -/
theorem inSW_self (u : Word) (x y : Nat) :
    InSW u u.length x y ↔ wordCells u ((x : Int), (y : Int)) := by
  rw [(Extends.refl u).inSW, wordCells_natCast]

/-- A cell with a coordinate `0` or less does not belong to the set of a word. -/
theorem not_wordCells_of_le_zero (u : Word) {c : Cell} (h : c.1 ≤ 0 ∨ c.2 ≤ 0) :
    ¬ wordCells u c := by
  intro hc
  have := wordCells_bound u c hc
  omega

/-- A cell of a word has natural coordinates below the length of the word. -/
theorem exists_natCast_of_wordCells {u : Word} {c : Cell} (h : wordCells u c) :
    ∃ x y : Nat, c = ((x : Int), (y : Int)) ∧ 1 ≤ x ∧ 1 ≤ y ∧ x < u.length ∧ y < u.length := by
  have hb := wordCells_bound u c h
  refine ⟨c.1.toNat, c.2.toNat, ?_, by omega, by omega, by omega, by omega⟩
  obtain ⟨a, b⟩ := c
  dsimp only at hb ⊢
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]

/-- The readings of a set of cells: `R x y` holds for natural coordinates exactly if the cell
belongs to `S`, where `S` has no cell with a coordinate `0` or less. Then the reading at the
truncated coordinates `x - 1`, `y - 1` is the membership of the integer neighbors. -/
theorem read_sub_one {S : Cell → Prop} {R : Nat → Nat → Prop}
    (hR : ∀ x y : Nat, R x y ↔ S ((x : Int), (y : Int))) (hS : ∀ c, S c → 1 ≤ c.1 ∧ 1 ≤ c.2)
    (x y : Nat) :
    (R (x - 1) y ↔ S ((x : Int) - 1, (y : Int))) ∧ (R x (y - 1) ↔ S ((x : Int), (y : Int) - 1)) := by
  constructor
  · rw [hR]
    by_cases hx : 1 ≤ x
    · rw [show ((x - 1 : Nat) : Int) = (x : Int) - 1 by omega]
    · constructor
      · intro h; have := hS _ h; dsimp only at this; omega
      · intro h; have := hS _ h; dsimp only at this; omega
  · rw [hR]
    by_cases hy : 1 ≤ y
    · rw [show ((y - 1 : Nat) : Int) = (y : Int) - 1 by omega]
    · constructor
      · intro h; have := hS _ h; dsimp only at this; omega
      · intro h; have := hS _ h; dsimp only at this; omega

/-! ## Translations -/

/-- The set `S` translated by `(dx, dy)`. -/
def translate (S : Cell → Prop) (dx dy : Int) : Cell → Prop := fun c => S (c.1 - dx, c.2 - dy)

theorem tileable_translate_of {sizes : List (Nat × Nat)} {S : Cell → Prop} (dx dy : Int)
    (h : Tileable sizes S) : Tileable sizes (translate S dx dy) := by
  obtain ⟨placed, hp⟩ := h
  refine ⟨placed.map (fun t => (t.1, t.2.1, (t.2.2.1 + dx, t.2.2.2 + dy))), fun t ht => ?_, ?_,
    fun c => ?_⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    have := tiling_size hp ht'
    exact this
  · refine List.pairwise_map.mpr (hp.2.1.imp (fun {t t'} hdis c hc => hdis (c.1 - dx, c.2 - dy)
      ⟨?_, ?_⟩))
    · have := hc.1; unfold InRect at this ⊢; dsimp only at this ⊢; omega
    · have := hc.2; unfold InRect at this ⊢; dsimp only at this ⊢; omega
  · unfold translate
    rw [hp.2.2]
    constructor
    · rintro ⟨t, ht, hc⟩
      refine ⟨_, List.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
      unfold InRect at hc ⊢; dsimp only at hc ⊢; omega
    · rintro ⟨t', ht', hc⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
      refine ⟨t, ht, ?_⟩
      unfold InRect at hc ⊢; dsimp only at hc ⊢; omega

theorem translate_translate (S : Cell → Prop) (dx dy : Int) :
    translate (translate S dx dy) (-dx) (-dy) = S := by
  funext c
  unfold translate
  congr 1
  ext <;> dsimp only <;> omega

/-- **Tilings do not change under translations.** -/
theorem tileable_translate {sizes : List (Nat × Nat)} {S : Cell → Prop} (dx dy : Int) :
    Tileable sizes (translate S dx dy) ↔ Tileable sizes S := by
  constructor
  · intro h
    have := tileable_translate_of (-dx) (-dy) h
    rwa [translate_translate] at this
  · exact tileable_translate_of dx dy

theorem joined_translate {S : Cell → Prop} (dx dy : Int) {a b : Cell} (h : Joined S a b) :
    Joined (translate S dx dy) (a.1 + dx, a.2 + dy) (b.1 + dx, b.2 + dy) := by
  induction h with
  | refl => exact .refl _
  | @step d e _ adj mem ih =>
    refine .step ih ?_ ?_
    · unfold Adjacent at adj ⊢; dsimp only; omega
    · unfold translate; dsimp only
      have he : ((e.1 + dx - dx, e.2 + dy - dy) : Cell) = e := Prod.ext (by omega) (by omega)
      rw [he]
      exact mem

/-- **Connected sets stay connected under translations.** -/
theorem connected_translate {S : Cell → Prop} (dx dy : Int) (h : Connected S) :
    Connected (translate S dx dy) := by
  intro c d hc hd
  have := joined_translate dx dy (h _ _ hc hd)
  rwa [show ((c.1 - dx + dx, c.2 - dy + dy) : Cell) = c from Prod.ext (by omega) (by omega),
    show ((d.1 - dx + dx, d.2 - dy + dy) : Cell) = d from Prod.ext (by omega) (by omega)] at this

/-! ## Transposition of words -/

/-- The length of the transposed word: `2 pair n n + 1` for an input of length `n`. -/
def transLen : NumExpr 1 := .add (.mul (.const 2) (pairE (.var 0) (.var 0))) (.const 1)

/-- The bit at the position `j` of the transposed word: `j = 2 pair y x` for a cell `(x, y)` of
the input. -/
def transF : Fm 2 :=
  Fm.ex2 (.add (.var 1) (.const 1))
    (.and (Fm.eq (.var 2) (.mul (.const 2) (pairE (.var 0) (.var 1))))
      (inSF (.var 3) (.var 1) (.var 0)))

/-- **The transposed word**: the cell `(x, y)` of the input becomes the cell `(y, x)`. -/
def transW (u : Word) : Word := parStep transLen transF u

theorem polyTime_transW : PolyTime transW := polyTime_parStep transLen transF

theorem transW_bit (u : Word) (j : Nat) :
    (transW u)[j]? = some true ↔ j < 2 * pair u.length u.length + 1 ∧
      ∃ x, x < u.length + 1 ∧ ∃ y, y < u.length + 1 ∧ j = 2 * pair y x ∧
        InSW u u.length x y := by
  unfold transW
  rw [parStep_eq_true]
  simp only [transLen, transF, Fm.eval_ex2, Fm.eval_and, Fm.eval_eq, eval_inSF, NumExpr.eval,
    eval_pairE, extend_zero, extend_at_one, extend_at_two, extend_at_three]

/-- **The transposed word describes the transposed set.** -/
theorem wordCells_transW (u : Word) : wordCells (transW u) = Topo.transpose (wordCells u) := by
  funext c
  apply propext
  unfold Topo.transpose
  constructor
  · intro hc
    obtain ⟨h1, h2, h3⟩ := hc
    obtain ⟨_, x, _, y, _, he, hin⟩ := (transW_bit u _).mp h3
    have hxy := pair_inj (Nat.eq_of_mul_eq_mul_left (by omega) he)
    have hc' := (inSW_self u x y).mp hin
    rwa [show ((x : Int), (y : Int)) = (c.2, c.1) from Prod.ext (by omega) (by omega)] at hc'
  · intro hc
    obtain ⟨x, y, hxy, hx1, hy1, hx, hy⟩ := exists_natCast_of_wordCells hc
    have e1 : c.2 = (x : Int) := congrArg Prod.fst hxy
    have e2 : c.1 = (y : Int) := congrArg Prod.snd hxy
    refine ⟨by omega, by omega, (transW_bit u _).mpr ⟨?_, x, by omega, y, by omega, ?_, ?_⟩⟩
    · have := pair_le_pair (show c.1.toNat ≤ u.length by omega)
        (show c.2.toNat ≤ u.length by omega)
      omega
    · rw [show c.1.toNat = y by omega, show c.2.toNat = x by omega]
    · rw [inSW_self, ← hxy]
      exact hc

theorem connected_transpose {S : Cell → Prop} (h : Connected S) : Connected (Topo.transpose S) := by
  intro c d hc hd
  have := joined_transpose (h _ _ hc hd)
  exact this

/-- Transposition keeps the promise. -/
theorem complConn_transW {u : Word} (h : ComplConn u) : ComplConn (transW u) := by
  unfold ComplConn
  rw [wordCells_transW]
  exact connected_transpose h

/-- Transposition keeps the regions. -/
theorem isRegion_transW {u : Word} (h : IsRegion (wordCells u)) : IsRegion (wordCells (transW u)) := by
  rw [wordCells_transW]
  exact Topo.isRegion_transpose h

/-- The tiling language of the transposed word is the tiling language of the transposed sizes. -/
theorem tileLang_transW (sizes : List (Nat × Nat)) (u : Word) :
    TileLang sizes u ↔ TileLang (trSizes sizes) (transW u) := by
  unfold TileLang
  rw [wordCells_transW]
  exact tileable_transpose_iff

/-- **Decisions for the transposed sizes give decisions for the sizes.** -/
theorem PromiseP.of_transpose {sizes : List (Nat × Nat)}
    (h : PromiseP ComplConn (TileLang (trSizes sizes))) : PromiseP ComplConn (TileLang sizes) :=
  PromiseP.comp polyTime_transW h (fun _ hu => complConn_transW hu)
    (fun u _ => tileLang_transW sizes u)

end Tiling.Rect2
