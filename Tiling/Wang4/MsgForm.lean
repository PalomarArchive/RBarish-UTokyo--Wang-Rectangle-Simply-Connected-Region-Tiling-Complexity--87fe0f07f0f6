module

public import Tiling.Wang4.MsgCorrect
public import Tiling.Wang4.WordCheck
import Lean.Elab.Tactic.Omega

/-!
# Messages of special-column words: the steps of a scan as formulas

The facts of the algorithm are stored as quadruples `(x, y, a, kind)` of a relation computed
by one stage: a fact `pre` or `suf` at the cell `(x, y)` with the horizontal color `a` and the
flags `fN`, `fS` has the kind `kPre fN fS` or `kSuf fN fS` (the numbers `0` to `7`), and the
messages `key` and `zero` of the side `v` have the kinds `kKey v` and `kZero v` (the numbers
`8` to `11`) and the color `0`. The bit of a fact in a word is `descBit`.

This file writes one step of a scan on a vertical side as a formula (`stepF`), reads it as a
condition on words (`StepW`, `eval_stepF`), and shows that on a word that reads the input this
condition is the step of the scan with a requirement whose bit is set (`stepW_iff`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## The kinds of facts -/

/-- The number of a flag. -/
def bitOf (b : Bool) : Nat := if b then 1 else 0

/-- The kind of a fact `pre`. -/
def kPre (fN fS : Bool) : Nat := 2 * bitOf fN + bitOf fS

/-- The kind of a fact `suf`. -/
def kSuf (fN fS : Bool) : Nat := 4 + 2 * bitOf fN + bitOf fS

/-- The kind of a message `key`. -/
def kKey : Side → Nat
  | .north => 8
  | _ => 9

/-- The kind of a message `zero`. -/
def kZero : Side → Nat
  | .north => 10
  | _ => 11

theorem kPre_lt (fN fS : Bool) : kPre fN fS < 4 := by
  cases fN <;> cases fS <;> decide

theorem kSuf_ge (fN fS : Bool) : 4 ≤ kSuf fN fS ∧ kSuf fN fS < 8 := by
  cases fN <;> cases fS <;> decide

theorem kPre_inj {fN fS fN' fS' : Bool} (h : kPre fN fS = kPre fN' fS') : fN = fN' ∧ fS = fS' := by
  revert h
  cases fN <;> cases fS <;> cases fN' <;> cases fS' <;> decide

theorem kSuf_inj {fN fS fN' fS' : Bool} (h : kSuf fN fS = kSuf fN' fS') : fN = fN' ∧ fS = fS' := by
  revert h
  cases fN <;> cases fS <;> cases fN' <;> cases fS' <;> decide

theorem kKey_vert {v : Side} (hv : IsVert v) : 8 ≤ kKey v ∧ kKey v < 10 := by
  rcases hv with rfl | rfl <;> decide

theorem kZero_vert {v : Side} (hv : IsVert v) : 10 ≤ kZero v ∧ kZero v < 12 := by
  rcases hv with rfl | rfl <;> decide

theorem kKey_inj {v w : Side} (hv : IsVert v) (hw : IsVert w) (h : kKey v = kKey w) : v = w := by
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> first | rfl | (revert h; decide)

theorem kZero_inj {v w : Side} (hv : IsVert v) (hw : IsVert w) (h : kZero v = kZero w) :
    v = w := by
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> first | rfl | (revert h; decide)

/-- The bit of a fact in the word `w`, read with the guard `n`. -/
def descBit (w : Word) (n : Nat) : MDesc → Prop
  | .pre c a fN fS => CBit w n c.1.toNat c.2.toNat a (kPre fN fS)
  | .suf c a fN fS => CBit w n c.1.toNat c.2.toNat a (kSuf fN fS)
  | .key v c => CBit w n c.1.toNat c.2.toNat 0 (kKey v)
  | .zero v c => CBit w n c.1.toNat c.2.toNat 0 (kZero v)

/-! ## Formulas -/

section Formulas

variable {p : Nat}

/-- The formula of the bit of a quadruple. -/
def cbitF (n x y a k : NumExpr p) : Fm p := Fm.one (cposE n x y a k)

@[simp] theorem eval_cbitF (w : Word) (n x y a k : NumExpr p) (env : Env p) :
    (cbitF n x y a k).eval w env ↔
      CBit w (n.eval env) (x.eval env) (y.eval env) (a.eval env) (k.eval env) := by
  simp only [cbitF, Fm.eval_one, eval_cposE]
  rfl

/-- The common edges on the side `v` end at the cell `(x, y)`, read in a word. -/
def EndW (w : Word) (n : Nat) (v : Side) (x y : Nat) : Prop :=
  OutSW w n (x + 1) y ∨ OutSW w n (x + 1) (nbY v y)

/-- The common edges on the side `v` continue after the cell `(x, y)`, read in a word. -/
def NotEndW (w : Word) (n : Nat) (v : Side) (x y : Nat) : Prop :=
  InSW w n (x + 1) y ∧ InSW w n (x + 1) (nbY v y)

/-- The common edges on the side `v` do not start at the cell `(x, y)`, read in a word. -/
def NotStartW (w : Word) (n : Nat) (v : Side) (x y : Nat) : Prop :=
  InSW w n (x - 1) y ∧ InSW w n (x - 1) (nbY v y)

/-- The condition on the next flag: `true` exactly if the common edges continue. -/
def IfEndW (w : Word) (n : Nat) (v : Side) (x y : Nat) (f' : Bool) : Prop :=
  if f' then NotEndW w n v x y else EndW w n v x y

/-- **One step of a scan on the vertical side `v` of the cell `(x, y)`**, read in a word: the
five cases of `StepCore`, with the bit of the required message. -/
def StepW (γ : Nat) (w : Word) (n : Nat) (v : Side) (x y : Nat) (f : Bool) (b : Nat)
    (f' : Bool) : Prop :=
  (OutSW w n x (nbY v y) ∧ f = false ∧ f' = false ∧ MarkW w n x y v b) ∨
  (InSW w n x (nbY v y) ∧ (f = false ∧ b = 0 ∧ f' = false) ∧ NotEndW w n v x y) ∨
  (InSW w n x (nbY v y) ∧ (f = false ∧ b = 0 ∧ f' = false) ∧ EndW w n v x y ∧
    CBit w n x (nbY v y) 0 (kZero v.opposite)) ∨
  (InSW w n x (nbY v y) ∧ (f = false ∧ b = 1) ∧ IfEndW w n v x y f' ∧
    CBit w n x (nbY v y) 0 (kKey v.opposite)) ∨
  (InSW w n x (nbY v y) ∧ (f = true ∧ b = γ) ∧ NotStartW w n v x y ∧ IfEndW w n v x y f')

/-- The formula of `EndW`. -/
def endF (v : Side) (n x y : NumExpr p) : Fm p :=
  .or (outSF n (.add x (.const 1)) y) (outSF n (.add x (.const 1)) (nbYE v y))

/-- The formula of `NotEndW`. -/
def notEndF (v : Side) (n x y : NumExpr p) : Fm p :=
  .and (inSF n (.add x (.const 1)) y) (inSF n (.add x (.const 1)) (nbYE v y))

/-- The formula of `NotStartW`. -/
def notStartF (v : Side) (n x y : NumExpr p) : Fm p :=
  .and (inSF n (.sub x (.const 1)) y) (inSF n (.sub x (.const 1)) (nbYE v y))

/-- The formula of `IfEndW`. -/
def ifEndF (v : Side) (n x y : NumExpr p) (f' : Bool) : Fm p :=
  if f' then notEndF v n x y else endF v n x y

/-- The formula of `StepW`. -/
def stepF (γ : Nat) (v : Side) (n x y : NumExpr p) (f : Bool) (b : Nat) (f' : Bool) : Fm p :=
  .or (.and (outSF n x (nbYE v y))
      (.and (Fm.ofBool (f == false && f' == false)) (markF n x y v (.const b))))
    (.or (.and (inSF n x (nbYE v y))
        (.and (Fm.ofBool (f == false && b == 0 && f' == false)) (notEndF v n x y)))
      (.or (.and (inSF n x (nbYE v y))
          (.and (Fm.ofBool (f == false && b == 0 && f' == false))
            (.and (endF v n x y) (cbitF n x (nbYE v y) (.const 0) (.const (kZero v.opposite))))))
        (.or (.and (inSF n x (nbYE v y))
            (.and (Fm.ofBool (f == false && b == 1))
              (.and (ifEndF v n x y f')
                (cbitF n x (nbYE v y) (.const 0) (.const (kKey v.opposite))))))
          (.and (inSF n x (nbYE v y))
            (.and (Fm.ofBool (f == true && b == γ))
              (.and (notStartF v n x y) (ifEndF v n x y f')))))))

theorem eval_ifEndF (w : Word) (v : Side) (n x y : NumExpr p) (f' : Bool) (env : Env p) :
    (ifEndF v n x y f').eval w env ↔ IfEndW w (n.eval env) v (x.eval env) (y.eval env) f' := by
  cases f' <;>
    simp only [ifEndF, IfEndW, notEndF, endF, Fm.eval_and, Fm.eval_or, eval_inSF, eval_outSF,
      eval_nbYE, NumExpr.eval, Bool.false_eq_true, ite_false, ite_true, EndW, NotEndW]

theorem eval_stepF (γ : Nat) (w : Word) (v : Side) (n x y : NumExpr p) (f : Bool) (b : Nat)
    (f' : Bool) (env : Env p) :
    (stepF γ v n x y f b f').eval w env ↔
      StepW γ w (n.eval env) v (x.eval env) (y.eval env) f b f' := by
  simp only [stepF, StepW, Fm.eval_and, Fm.eval_or, eval_inSF, eval_outSF, eval_nbYE,
    Fm.eval_ofBool, Bool.and_eq_true, beq_iff_eq, eval_markF, NumExpr.eval, eval_cbitF,
    eval_ifEndF, notEndF, endF, notStartF, EndW, NotEndW, NotStartW, and_assoc]

end Formulas

/-! ## The steps read in a word that reads the input -/

/-- The neighbor of a cell on a vertical side, in coordinates that are natural numbers. -/
theorem neighbor_vert {v : Side} (hv : IsVert v) (x : Nat) {y : Nat} (hy : 1 ≤ y) :
    neighbor ((x : Int), (y : Int)) v = ((x : Int), ((nbY v y : Nat) : Int)) := by
  rcases hv with rfl | rfl
  · show ((x : Int), (y : Int) - 1) = ((x : Int), ((y - 1 : Nat) : Int))
    congr 1
    omega
  · show ((x : Int), (y : Int) + 1) = ((x : Int), ((y + 1 : Nat) : Int))
    congr 1

section Bridge

variable {u w : Word} {n : Nat} (hR : Reads u w n)
include hR

theorem endW_iff {v : Side} (hv : IsVert v) {x y : Nat} (hy : 1 ≤ y) :
    EndW w n v x y ↔ IEnd (wordCells u) v ((x : Int), (y : Int)) := by
  have e1 : neighbor ((x : Int), (y : Int)) .east = (((x + 1 : Nat) : Int), (y : Int)) := by
    show ((x : Int) + 1, (y : Int)) = _
    congr 1
  unfold EndW IEnd
  rw [e1, neighbor_vert hv (x + 1) hy, outSW_iff_not, outSW_iff_not, hR.cell, hR.cell]

theorem notEndW_iff {v : Side} (hv : IsVert v) {x y : Nat} (hy : 1 ≤ y) :
    NotEndW w n v x y ↔ ¬ IEnd (wordCells u) v ((x : Int), (y : Int)) := by
  rw [← endW_iff hR hv hy]
  unfold NotEndW EndW
  rw [outSW_iff_not, outSW_iff_not]
  constructor
  · rintro ⟨h1, h2⟩ (h | h)
    · exact h h1
    · exact h h2
  · intro h
    refine ⟨Classical.byContradiction fun h1 => h (Or.inl h1),
      Classical.byContradiction fun h2 => h (Or.inr h2)⟩

theorem ifEndW_iff {v : Side} (hv : IsVert v) {x y : Nat} (hy : 1 ≤ y) (f' : Bool) :
    IfEndW w n v x y f' ↔ (f' = true ↔ ¬ IEnd (wordCells u) v ((x : Int), (y : Int))) := by
  cases f'
  · show EndW w n v x y ↔ _
    rw [endW_iff hR hv hy]
    constructor
    · intro h
      exact ⟨fun h' => (by cases h'), fun h' => absurd h h'⟩
    · intro h
      exact Classical.byContradiction fun h' => absurd (h.mpr h') (by simp)
  · show NotEndW w n v x y ↔ _
    rw [notEndW_iff hR hv hy]
    simp

theorem notStartW_iff {v : Side} (hv : IsVert v) {x y : Nat} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    NotStartW w n v x y ↔ ¬ IStart (wordCells u) v ((x : Int), (y : Int)) := by
  have e1 : neighbor ((x : Int), (y : Int)) .west = (((x - 1 : Nat) : Int), (y : Int)) := by
    show ((x : Int) - 1, (y : Int)) = _
    congr 1
    omega
  unfold NotStartW IStart
  rw [e1, neighbor_vert hv (x - 1) hy, hR.cell, hR.cell]
  constructor
  · rintro ⟨h1, h2⟩ (h | h)
    · exact h h1
    · exact h h2
  · intro h
    refine ⟨Classical.byContradiction fun h1 => h (Or.inl h1),
      Classical.byContradiction fun h2 => h (Or.inr h2)⟩

/-- **The steps read in a word.** On a word that reads the input, the step formula holds
exactly if one step of the scan holds with a requirement whose bit is set. -/
theorem stepW_iff (hF : FrameOK u) (γ : Nat) {x y : Nat} (hc : wordCells u ((x : Int), (y : Int)))
    {v : Side}
    (hv : IsVert v) {f : Bool} {b : Nat} {f' : Bool} :
    StepW γ w n v x y f b f' ↔ ∃ req, StepCore γ (wordCells u) (frameOfWord u) v
      ((x : Int), (y : Int)) f b f' req ∧ ∀ d, req = some d → descBit w n d := by
  obtain ⟨hx, hy⟩ := one_le_of_wordCells hc
  have hnb := neighbor_vert hv x hy
  have hin : InSW w n x (nbY v y) ↔ wordCells u (neighbor ((x : Int), (y : Int)) v) := by
    rw [hnb, hR.cell]
  have hout : OutSW w n x (nbY v y) ↔ ¬ wordCells u (neighbor ((x : Int), (y : Int)) v) := by
    rw [outSW_iff_not, hin]
  have hkey : ∀ v', descBit w n (.key v' (neighbor ((x : Int), (y : Int)) v)) ↔
      CBit w n x (nbY v y) 0 (kKey v') := by
    intro v'
    rw [hnb]
    simp only [descBit, Int.toNat_natCast]
  have hzero : ∀ v', descBit w n (.zero v' (neighbor ((x : Int), (y : Int)) v)) ↔
      CBit w n x (nbY v y) 0 (kZero v') := by
    intro v'
    rw [hnb]
    simp only [descBit, Int.toNat_natCast]
  constructor
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, ⟨h2, h3, h4⟩, h5⟩ | ⟨h1, ⟨h2, h3, h4⟩, h5, h6⟩ |
      ⟨h1, ⟨h2, h3⟩, h4, h5⟩ | ⟨h1, ⟨h2, h3⟩, h4, h5⟩)
    · have hn := hout.mp h1
      refine ⟨none, Or.inl ⟨hn, h2, ?_, h3, rfl⟩, fun d hd => by cases hd⟩
      rw [hR.mark] at h4
      exact (wordMarks_iff_frameOfWord hF hc hn b).mp h4
    · exact ⟨none, Or.inr (Or.inl ⟨hin.mp h1, h2, h3, (notEndW_iff hR hv hy).mp h5, h4, rfl⟩),
        fun d hd => by cases hd⟩
    · refine ⟨_, Or.inr (Or.inr (Or.inl ⟨hin.mp h1, h2, h3, (endW_iff hR hv hy).mp h5, h4,
        rfl⟩)), fun d hd => ?_⟩
      cases hd
      exact (hzero _).mpr h6
    · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inl ⟨hin.mp h1, h2, h3,
        (ifEndW_iff hR hv hy f').mp h4, rfl⟩))), fun d hd => ?_⟩
      cases hd
      exact (hkey _).mpr h5
    · exact ⟨none, Or.inr (Or.inr (Or.inr (Or.inr ⟨hin.mp h1, h2,
        (notStartW_iff hR hv hx hy).mp h4, h3, (ifEndW_iff hR hv hy f').mp h5, rfl⟩))),
        fun d hd => by cases hd⟩
  · rintro ⟨req, (⟨h1, h2, h3, h4, rfl⟩ | ⟨h1, h2, h3, h4, h5, rfl⟩ | ⟨h1, h2, h3, h4, h5, rfl⟩ |
      ⟨h1, h2, h3, h4, rfl⟩ | ⟨h1, h2, h3, h4, h5, rfl⟩), hq⟩
    · refine Or.inl ⟨hout.mpr h1, h2, h4, ?_⟩
      rw [hR.mark]
      exact (wordMarks_iff_frameOfWord hF hc h1 b).mpr h3
    · exact Or.inr (Or.inl ⟨hin.mpr h1, ⟨h2, h3, h5⟩, (notEndW_iff hR hv hy).mpr h4⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hin.mpr h1, ⟨h2, h3, h5⟩, (endW_iff hR hv hy).mpr h4,
        (hzero _).mp (hq _ rfl)⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hin.mpr h1, ⟨h2, h3⟩,
        (ifEndW_iff hR hv hy f').mpr h4, (hkey _).mp (hq _ rfl)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hin.mpr h1, ⟨h2, h4⟩,
        (notStartW_iff hR hv hx hy).mpr h3, (ifEndW_iff hR hv hy f').mpr h5⟩)))

end Bridge

end Tiling.Wang4
