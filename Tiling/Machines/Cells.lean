module

public import Tiling.Machines.Checks
public import Tiling.Grid.Cert
import Lean.Elab.Tactic.Omega

/-!
# Certificates that attach numbers to the cells of a box

The verifiers for tilings use one format of certificates. For a word of length `L`, a
certificate attaches seven numeric fields to every cell `(a, b)` of the box `[0, L]²`; all
fields have the same width. This file fixes the layout, the checks that read a field and
that test whether a cell belongs to the set of the word, and the encoding of a table of
values as a certificate.
-/

@[expose] public section

namespace Tiling

open Complexity Complexity.Planar Complexity.Planar.Chk Complexity.StackTableauEmitter

namespace CellV

/-- Expressions and checks over sixteen slots. -/
abbrev X := Ex 16
abbrev C := Chk 16

/-- The slots: the length of the word, a counter, the two coordinates of the current cell, and
twelve slots for the values that the checks read. -/
def sL : Fin 16 := 0
def st : Fin 16 := 1
def sx : Fin 16 := 2
def sy : Fin 16 := 3
def s4 : Fin 16 := 4
def s5 : Fin 16 := 5
def s6 : Fin 16 := 6
def s7 : Fin 16 := 7
def s8 : Fin 16 := 8
def s9 : Fin 16 := 9
def s10 : Fin 16 := 10
def s11 : Fin 16 := 11
def s12 : Fin 16 := 12
def s13 : Fin 16 := 13
def s14 : Fin 16 := 14
def s15 : Fin 16 := 15

def E (s : Fin 16) : X := .slot s
def k (c : Nat) : X := .const c

/-! ## The layout -/

/-- The width of a field, for a word of length `L` and `K` kinds of tiles. -/
def width (K L : Nat) : Nat := (L + 1) * (L + 1) + K + 4

/-- The offset of the field `f` of the cell `(a, b)` in the paired word. -/
def fieldOff (K L a b f : Nat) : Nat := 2 * L + 1 + ((a * (L + 1) + b) * 7 + f) * width K L

/-- The length of a certificate. -/
def certLen (K L : Nat) : Nat := (L + 1) * (L + 1) * 7 * width K L

/-- The value of the field `f` of the cell `(a, b)`. -/
def fieldU (K : Nat) (u : List Bool) (L a b f : Nat) : Nat :=
  tval u (fieldOff K L a b f) (width K L)

/-- All fields of all cells of the box are well formed. -/
def AllWF (K : Nat) (u : List Bool) (L : Nat) : Prop :=
  ∀ a b f, a ≤ L → b ≤ L → f < 7 → FieldWF u (fieldOff K L a b f) (width K L)

/-- The side of the box plus one. -/
def n1 : X := .add (E sL) (k 1)

def widthE (K : Nat) : X := .add (.add (.mul n1 n1) (k K)) (k 4)

def fieldE (K : Nat) (a b : X) (f : Nat) : X :=
  .add (.add (.mul (k 2) (E sL)) (k 1))
    (.mul (.add (.mul (.add (.mul a n1) b) (k 7)) (k f)) (widthE K))

theorem widthE_eval (K : Nat) (ρ : Fin 16 → Nat) : (widthE K).eval ρ = width K (ρ sL) := rfl

theorem fieldE_eval (K : Nat) (a b : X) (f : Nat) (ρ : Fin 16 → Nat) :
    (fieldE K a b f).eval ρ = fieldOff K (ρ sL) (a.eval ρ) (b.eval ρ) f := rfl

theorem fieldE_fresh (K : Nat) (a b : X) (f : Nat) (s : Fin 16) (hs : s ≠ sL)
    (hfa : a.fresh s = true) (hfb : b.fresh s = true) : (fieldE K a b f).fresh s = true := by
  have h : (sL != s) = true := by
    rw [bne_iff_ne]; exact fun h => hs h.symm
  simp [fieldE, widthE, n1, E, k, Ex.fresh, hfa, hfb, h]

/-! ## Reading a field -/

/-- Read the field `f` of the cell `(a, b)` into the slot `s`, after testing that the cell
lies in the box. -/
def readG (K : Nat) (a b : X) (f : Nat) (s : Fin 16) (body : C) : C :=
  .both (reqLe a (E sL)) (.both (reqLe b (E sL)) (readField (fieldE K a b f) (widthE K) s body))

theorem holds_readG (K : Nat) (u : List Bool) (a b : X) (f : Nat) (s : Fin 16) (body : C)
    (ρ : Fin 16 → Nat) (L a' b' : Nat) (hL : ρ sL = L) (ha : a.eval ρ = a')
    (hb : b.eval ρ = b') (hfa : a.fresh s = true) (hfb : b.fresh s = true) (hs : s ≠ sL)
    (hf : f < 7) (hwf : AllWF K u L) :
    Holds u (readG K a b f s body) ρ ↔
      a' ≤ L ∧ b' ≤ L ∧ Holds u body (setSlot ρ s (fieldU K u L a' b' f)) := by
  subst hL ha hb
  have hpos : 0 < (widthE K).eval ρ := by
    show 0 < width K (ρ sL)
    unfold width; omega
  unfold readG
  rw [holds_both, holds_both, holds_reqLe, holds_reqLe]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (holds_readField u (fieldE K a b f) (widthE K) s body ρ
      (fieldE_fresh K a b f s hs hfa hfb) (hwf _ _ _ h1 h2 hf) hpos).mp h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (holds_readField u (fieldE K a b f) (widthE K) s body ρ
      (fieldE_fresh K a b f s hs hfa hfb) (hwf _ _ _ h1 h2 hf) hpos).mpr h3⟩

/-- All fields are well formed. -/
def wfAllC (K : Nat) : C :=
  .all sx n1 (.all sy n1 (allOf ((List.range 7).map
    (fun f => wfFieldC (fieldE K (E sx) (E sy) f) (widthE K) st))))

theorem holds_wfAllC (K : Nat) (u : List Bool) (ρ : Fin 16 → Nat) :
    Holds u (wfAllC K) ρ ↔ AllWF K u (ρ sL) := by
  have key : ∀ a b f,
      Holds u (wfFieldC (fieldE K (E sx) (E sy) f) (widthE K) st)
          (setSlot (setSlot ρ sx a) sy b) ↔
        FieldWF u (fieldOff K (ρ sL) a b f) (width K (ρ sL)) := by
    intro a b f
    rw [holds_wfFieldC u _ _ st _ (fieldE_fresh K _ _ f st (by decide) rfl rfl), fieldE_eval,
      widthE_eval]
    have e1 : (setSlot (setSlot ρ sx a) sy b) sL = ρ sL := by simp [setSlot, sL, sx, sy]
    have e2 : (E sx).eval (setSlot (setSlot ρ sx a) sy b) = a := by
      simp [E, setSlot, sx, sy]
    have e3 : (E sy).eval (setSlot (setSlot ρ sx a) sy b) = b := by
      simp [E, setSlot]
    rw [e1, e2, e3]
  unfold wfAllC AllWF
  simp only [holds_all, holds_allOf, List.mem_map, List.mem_range]
  constructor
  · intro h a b f ha hb hf
    have h1 : a < n1.eval ρ := by show a < ρ sL + 1; omega
    have h2 : b < n1.eval (setSlot ρ sx a) := by
      show b < (setSlot ρ sx a) sL + 1
      rw [setSlot_other ρ (by decide) a]; omega
    exact (key a b f).mp (h a h1 b h2 _ ⟨f, hf, rfl⟩)
  · rintro h a ha b hb c ⟨f, hf, rfl⟩
    have h1 : a < ρ sL + 1 := ha
    have h2 : b < ρ sL + 1 := by
      have : b < (setSlot ρ sx a) sL + 1 := hb
      rwa [setSlot_other ρ (by decide) a] at this
    exact (key a b f).mpr (h a b f (by omega) (by omega) hf)

/-! ## The bit of a cell -/

/-- The pairing, as an expression. -/
def pairE (a b : X) : X := .add (.mul (.add a b) (.add a b)) a

/-- The bit of the cell `(a, b)` in a paired word whose first component has the length `L`. -/
def cellBitV (u : List Bool) (L a b : Nat) : Bool :=
  decide (1 ≤ a ∧ 1 ≤ b ∧ 2 * pair a b < L ∧ u[L + 1 + 2 * pair a b]? = some true)

/-- A case distinction on the bit of the cell `(a, b)`. -/
def caseCell (a b : X) (f : Bool → C) : C :=
  .le (k 1) a
    (.le (k 1) b
      (.le (.add (.mul (k 2) (pairE a b)) (k 1)) (E sL)
        (.bit (.add (.add (E sL) (k 1)) (.mul (k 2) (pairE a b))) (f false) (f false) (f true))
        (f false))
      (f false))
    (f false)

theorem holds_caseCell (u : List Bool) (a b : X) (f : Bool → C) (ρ : Fin 16 → Nat) :
    Holds u (caseCell a b f) ρ ↔ Holds u (f (cellBitV u (ρ sL) (a.eval ρ) (b.eval ρ))) ρ := by
  have e1 : (k 1 : X).eval ρ = 1 := rfl
  have e2 : (Ex.add (.mul (k 2) (pairE a b)) (k 1)).eval ρ =
      2 * pair (a.eval ρ) (b.eval ρ) + 1 := rfl
  have e3 : (Ex.add (.add (E sL) (k 1)) (.mul (k 2) (pairE a b))).eval ρ =
      ρ sL + 1 + 2 * pair (a.eval ρ) (b.eval ρ) := rfl
  have e4 : (E sL).eval ρ = ρ sL := rfl
  simp only [caseCell, Holds, e1, e2, e3, e4]
  unfold cellBitV
  by_cases h1 : 1 ≤ a.eval ρ
  · by_cases h2 : 1 ≤ b.eval ρ
    · by_cases h3 : 2 * pair (a.eval ρ) (b.eval ρ) + 1 ≤ ρ sL
      · have h3' : 2 * pair (a.eval ρ) (b.eval ρ) < ρ sL := by omega
        rcases hb : u[ρ sL + 1 + 2 * pair (a.eval ρ) (b.eval ρ)]? with _ | _ | _ <;>
          simp [h1, h2, h3, h3']
      · have h3' : ¬ 2 * pair (a.eval ρ) (b.eval ρ) < ρ sL := by omega
        simp [h1, h2, h3, h3']
    · simp [h1, h2]
  · simp [h1]

/-- In a paired word the bit of a cell is the bit of the cell in the first component. -/
theorem cellBitV_pair (x w : List Bool) (a b : Nat) :
    cellBitV (pairWords x w) x.length a b = cellBit x a b := by
  unfold cellBitV cellBit
  by_cases h : 2 * pair a b < x.length
  · rw [Vf.pw_x x w h]
    simp [h]
  · simp [h]

/-- The cells `(a, b)` and `(a', b')` are of the same kind. -/
def sameCellC (a b a' b' : X) : C :=
  caseCell a b (fun c => caseCell a' b' (fun c' => if c = c' then .ok else .fail))

theorem holds_sameCellC (u : List Bool) (a b a' b' : X) (ρ : Fin 16 → Nat) :
    Holds u (sameCellC a b a' b') ρ ↔
      cellBitV u (ρ sL) (a.eval ρ) (b.eval ρ) = cellBitV u (ρ sL) (a'.eval ρ) (b'.eval ρ) := by
  simp only [sameCellC, holds_caseCell]
  by_cases h : cellBitV u (ρ sL) (a.eval ρ) (b.eval ρ) =
      cellBitV u (ρ sL) (a'.eval ρ) (b'.eval ρ)
  · simp [h]
  · simp [h]

/-- The cell `(a, b)` belongs to the set of the word. -/
def reqCell (a b : X) : C := caseCell a b (fun c => if c then .ok else .fail)

theorem holds_reqCell (u : List Bool) (a b : X) (ρ : Fin 16 → Nat) :
    Holds u (reqCell a b) ρ ↔ cellBitV u (ρ sL) (a.eval ρ) (b.eval ρ) = true := by
  simp only [reqCell, holds_caseCell]
  cases cellBitV u (ρ sL) (a.eval ρ) (b.eval ρ) <;> simp

theorem holds_reqCell' (u : List Bool) (a b : X) (ρ : Fin 16 → Nat) (L a' b' : Nat)
    (hL : ρ sL = L) (ha : a.eval ρ = a') (hb : b.eval ρ = b') :
    Holds u (reqCell a b) ρ ↔ cellBitV u L a' b' = true := by
  subst hL ha hb
  exact holds_reqCell u a b ρ

/-- A check at every cell of the box. -/
def allCells (c : C) : C := .all sx n1 (.all sy n1 c)

theorem cellEnv_x (ρ : Fin 16 → Nat) (a b : Nat) : (setSlot (setSlot ρ sx a) sy b) sx = a := by
  simp [setSlot, sx, sy]

theorem cellEnv_y (ρ : Fin 16 → Nat) (a b : Nat) : (setSlot (setSlot ρ sx a) sy b) sy = b := by
  simp [setSlot]

theorem cellEnv_other (ρ : Fin 16 → Nat) (a b : Nat) (s : Fin 16) (h1 : s ≠ sx) (h2 : s ≠ sy) :
    (setSlot (setSlot ρ sx a) sy b) s = ρ s := by
  simp [setSlot, h1, h2]

theorem holds_allCells (u : List Bool) (c : C) (ρ : Fin 16 → Nat) :
    Holds u (allCells c) ρ ↔
      ∀ a b, a ≤ ρ sL → b ≤ ρ sL → Holds u c (setSlot (setSlot ρ sx a) sy b) := by
  unfold allCells
  simp only [holds_all]
  constructor
  · intro h a b ha hb
    refine h a ?_ b ?_
    · show a < ρ sL + 1; omega
    · show b < (setSlot ρ sx a) sL + 1
      rw [setSlot_other ρ (by decide) a]; omega
  · intro h a ha b hb
    have h1 : a < ρ sL + 1 := ha
    have h2 : b < (setSlot ρ sx a) sL + 1 := hb
    rw [setSlot_other ρ (by decide) a] at h2
    exact h a b (by omega) (by omega)

/-- The check `c`, unless `a = a'` and `b = b'`. -/
def unlessBoth (a a' b b' : X) (c : C) : C := Chk.eq a a' (Chk.eq b b' .ok c) c

theorem holds_unlessBoth (u : List Bool) (a a' b b' : X) (c : C) (ρ : Fin 16 → Nat) :
    Holds u (unlessBoth a a' b b' c) ρ ↔
      (¬ (a.eval ρ = a'.eval ρ ∧ b.eval ρ = b'.eval ρ) → Holds u c ρ) := by
  simp only [unlessBoth, holds_eq]
  by_cases h1 : a.eval ρ = a'.eval ρ <;> by_cases h2 : b.eval ρ = b'.eval ρ <;> simp [h1, h2]

/-- A case distinction on the value of the slot `s`, with one case for each entry of a list;
the entries are numbered from `i`. -/
def listCases {α : Type} (s : Fin 16) : List α → Nat → (α → C) → C
  | [], _, _ => .ok
  | a :: rest, i, f => .both (whenEq (E s) (k i) (f a)) (listCases s rest (i + 1) f)

theorem holds_listCases {α : Type} (u : List Bool) (s : Fin 16) (l : List α) (i0 : Nat)
    (f : α → C) (ρ : Fin 16 → Nat) :
    Holds u (listCases s l i0 f) ρ ↔
      ∀ i (hi : i < l.length), ρ s = i0 + i → Holds u (f l[i]) ρ := by
  induction l generalizing i0 with
  | nil => simp [listCases]
  | cons a rest ih =>
    simp only [listCases, holds_both, holds_whenEq, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi heq
      cases i with
      | zero => exact h1 heq
      | succ j => exact h2 j (Nat.lt_of_succ_lt_succ hi) (by omega)
    · intro h
      exact ⟨fun heq => h 0 (Nat.succ_pos _) heq,
        fun j hj heq => h (j + 1) (Nat.succ_lt_succ hj) (by omega)⟩

/-! ## Certificates from tables of values -/

theorem mul_add_lt {q i A B : Nat} (hq : q < A) (hi : i < B) : q * B + i < A * B := by
  have := Nat.mul_le_mul_right B (show q + 1 ≤ A by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- A table of `count` numeric fields of width `W`; the field `q` holds `val q`. -/
def tableEnc (count W : Nat) (val : Nat → Nat) : List Bool :=
  (List.range (count * W)).map (fun p => decide (p % W < val (p / W)))

theorem tableEnc_length (count W : Nat) (val : Nat → Nat) :
    (tableEnc count W val).length = count * W := by
  simp [tableEnc]

theorem tableEnc_getElem? (count W : Nat) (val : Nat → Nat) {q i : Nat} (hq : q < count)
    (hi : i < W) : (tableEnc count W val)[q * W + i]? = some (decide (i < val q)) := by
  have hlt : q * W + i < count * W := mul_add_lt hq hi
  obtain ⟨d1, d2⟩ := Vf.divmod_aux (q := q) hi
  unfold tableEnc
  simp [hlt, d1, d2]

/-- The certificate in which the field `f` of the cell `(a, b)` holds `val a b f`. -/
def certOf (K L : Nat) (val : Nat → Nat → Nat → Nat) : List Bool :=
  tableEnc ((L + 1) * (L + 1) * 7) (width K L)
    (fun p => val (p / 7 / (L + 1)) (p / 7 % (L + 1)) (p % 7))

theorem certOf_length (K L : Nat) (val : Nat → Nat → Nat → Nat) :
    (certOf K L val).length = certLen K L := by
  simp [certOf, tableEnc_length, certLen]

/-- The fields of the certificate of a table hold the values of the table. -/
theorem certOf_field (K : Nat) (x : List Bool) (val : Nat → Nat → Nat → Nat) {a b f : Nat}
    (ha : a ≤ x.length) (hb : b ≤ x.length) (hf : f < 7)
    (hv : val a b f < width K x.length) :
    fieldU K (pairWords x (certOf K x.length val)) x.length a b f = val a b f ∧
      FieldWF (pairWords x (certOf K x.length val)) (fieldOff K x.length a b f)
        (width K x.length) := by
  unfold fieldU
  apply Vf.field_of_bits hv
  intro i hi
  have hq : (a * (x.length + 1) + b) * 7 + f < (x.length + 1) * (x.length + 1) * 7 := by
    have h1 : a * (x.length + 1) + b < (x.length + 1) * (x.length + 1) :=
      mul_add_lt (by omega) (by omega)
    exact mul_add_lt h1 hf
  obtain ⟨d1, d2⟩ := Vf.divmod_aux (q := a * (x.length + 1) + b) hf
  obtain ⟨d3, d4⟩ := Vf.divmod_aux (q := a) (show b < x.length + 1 by omega)
  rw [show fieldOff K x.length a b f + i = 2 * x.length + 1 +
      (((a * (x.length + 1) + b) * 7 + f) * width K x.length + i) by unfold fieldOff; omega,
    Vf.pw_w]
  unfold certOf
  rw [tableEnc_getElem? _ _ _ hq hi]
  simp only [d1, d2, d3, d4]

/-! ## The length of a certificate -/

/-- The length of a certificate, as an expression in the guessed length. -/
def certE (K : Nat) : NumExpr 2 :=
  .mul (.mul (.mul (.add (.var 0) (.const 1)) (.add (.var 0) (.const 1))) (.const 7))
    (.add (.add (.mul (.add (.var 0) (.const 1)) (.add (.var 0) (.const 1))) (.const K))
      (.const 4))

theorem certE_eval (K : Nat) (env : Env 2) : (certE K).eval env = certLen K (env 0) := rfl

theorem certLen_mono (K a b : Nat) (h : a ≤ b) : certLen K a ≤ certLen K b := by
  unfold certLen width
  have h1 : (a + 1) * (a + 1) ≤ (b + 1) * (b + 1) := Nat.mul_le_mul (by omega) (by omega)
  exact Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.le_refl 7)) (by omega)

theorem certLen_le (K n : Nat) : certLen K n ≤ powerBound (7 * (K + 5)) 4 n := by
  rw [powerBound_eq]
  have hpow : (n + 1) ^ 4 = (n + 1) * (n + 1) * ((n + 1) * (n + 1)) := by
    simp [Nat.pow_succ, Nat.mul_assoc]
  rw [hpow]
  unfold certLen width
  generalize hA : (n + 1) * (n + 1) = A
  have hApos : 1 ≤ A := by
    rw [← hA]; exact Nat.mul_pos (by omega) (by omega)
  have h1 : A + K + 4 ≤ (K + 5) * A := by
    have hKA : K ≤ K * A := Nat.le_mul_of_pos_right K hApos
    rw [Nat.add_mul]
    omega
  calc A * 7 * (A + K + 4) ≤ A * 7 * ((K + 5) * A) := Nat.mul_le_mul_left _ h1
    _ = 7 * (K + 5) * (A * A) := by ac_rfl

end CellV

end Tiling
