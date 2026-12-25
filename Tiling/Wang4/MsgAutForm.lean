module

public import Tiling.Wang4.MsgAutBound
public import Tiling.Wang4.MsgRules
import Lean.Elab.Tactic.Omega

/-!
# Messages as layered automata: facts as quadruples, and steps of scans as formulas

The facts of the algorithm of message automata are stored as quadruples `(x, y, C, D)` of a
relation computed by one stage. The first two numbers are the cell of the fact. For the
checked prefixes and suffixes, `C` is the state of the north side and `D = 16 qS + k`, where
`qS` is the state of the south side and `k` the kind; for the free prefixes and suffixes, `C`
is the state of the other side and `D = k`; for the transitions, `C` is the first state and
`D = 16 j' + k`, where `j'` is the second state. The kinds (`0` to `15`) record the sort of the
fact, the side and the horizontal color or the label (`0` or `1`). The facts of a quadruple
are `ASem`; a quadruple determines its fact (`asem_gpre`, `asem_gsuf`, `asem_fpre`,
`asem_fsuf`, `asem_tr`).

This file also writes one checked step of a scan on a vertical side as a formula
(`sideStepF`, `SideStepW`) and relates it to the steps of scans on words that read the input
(`sideStep_of_W`, `sideStepW_of`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Kinds and quadruples -/

/-- The number of a vertical side: `1` for the south side, `0` otherwise. -/
def sideBit : Side → Nat
  | .south => 1
  | _ => 0

theorem sideBit_le (v : Side) : sideBit v ≤ 1 := by
  cases v <;> decide

theorem sideBit_inj {v w : Side} (hv : IsVert v) (hw : IsVert w) (h : sideBit v = sideBit w) :
    v = w := by
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

/-- The kind of a checked suffix with the horizontal color `a`. -/
def kGsuf (a : Nat) : Nat := 2 + a

/-- The kind of a free prefix of the side `v` with the horizontal color `a`. -/
def kFpre (v : Side) (a : Nat) : Nat := 4 + 2 * sideBit v + a

/-- The kind of a free suffix of the side `v` with the horizontal color `a`. -/
def kFsuf (v : Side) (a : Nat) : Nat := 8 + 2 * sideBit v + a

/-- The kind of a transition toward the side `v` with the label `b`. -/
def kTr (v : Side) (b : Nat) : Nat := 12 + 2 * sideBit v + b

/-- **The facts of the algorithm for the quadruple `(x, y, C, D)`.** -/
def ASem (T : List WangTile) (u : Word) (x y C D : Nat) : Prop :=
  (∃ qS a, a ≤ 1 ∧ D = qS * 16 + a ∧
    AHolds T (wordCells u) (frameOfWord u) (.gpre ((x : Int), (y : Int)) C qS a)) ∨
  (∃ qS a, a ≤ 1 ∧ D = qS * 16 + kGsuf a ∧
    AHolds T (wordCells u) (frameOfWord u) (.gsuf ((x : Int), (y : Int)) C qS a)) ∨
  (∃ v a, IsVert v ∧ a ≤ 1 ∧ D = kFpre v a ∧
    AHolds T (wordCells u) (frameOfWord u) (.fpre v ((x : Int), (y : Int)) C a)) ∨
  (∃ v a, IsVert v ∧ a ≤ 1 ∧ D = kFsuf v a ∧
    AHolds T (wordCells u) (frameOfWord u) (.fsuf v ((x : Int), (y : Int)) C a)) ∨
  (∃ v j' b, IsVert v ∧ b ≤ 1 ∧ D = j' * 16 + kTr v b ∧
    AHolds T (wordCells u) (frameOfWord u) (.tr v ((x : Int), (y : Int)) C j' b))

section Sem

variable {T : List WangTile} {u : Word} {x y C : Nat}

theorem asem_gpre {qS a : Nat} (ha : a ≤ 1) (h : ASem T u x y C (qS * 16 + a)) :
    AHolds T (wordCells u) (frameOfWord u) (.gpre ((x : Int), (y : Int)) C qS a) := by
  rcases h with ⟨qS', a', ha', hD, h⟩ | ⟨qS', a', ha', hD, -⟩ | ⟨v, a', -, ha', hD, -⟩ |
    ⟨v, a', -, ha', hD, -⟩ | ⟨v, j', b, -, hb, hD, -⟩
  · obtain ⟨rfl, rfl⟩ : qS' = qS ∧ a' = a := ⟨by omega, by omega⟩
    exact h
  · unfold kGsuf at hD; omega
  · have := sideBit_le v; unfold kFpre at hD; omega
  · have := sideBit_le v; unfold kFsuf at hD; omega
  · have := sideBit_le v; unfold kTr at hD; omega

theorem asem_gsuf {qS a : Nat} (ha : a ≤ 1) (h : ASem T u x y C (qS * 16 + kGsuf a)) :
    AHolds T (wordCells u) (frameOfWord u) (.gsuf ((x : Int), (y : Int)) C qS a) := by
  unfold kGsuf at h
  rcases h with ⟨qS', a', ha', hD, -⟩ | ⟨qS', a', ha', hD, h⟩ | ⟨v, a', -, ha', hD, -⟩ |
    ⟨v, a', -, ha', hD, -⟩ | ⟨v, j', b, -, hb, hD, -⟩
  · omega
  · unfold kGsuf at hD
    obtain ⟨rfl, rfl⟩ : qS' = qS ∧ a' = a := ⟨by omega, by omega⟩
    exact h
  · have := sideBit_le v; unfold kFpre at hD; omega
  · have := sideBit_le v; unfold kFsuf at hD; omega
  · have := sideBit_le v; unfold kTr at hD; omega

theorem asem_fpre {v : Side} {a : Nat} (hv : IsVert v) (ha : a ≤ 1)
    (h : ASem T u x y C (kFpre v a)) :
    AHolds T (wordCells u) (frameOfWord u) (.fpre v ((x : Int), (y : Int)) C a) := by
  have hsb := sideBit_le v
  unfold kFpre at h
  rcases h with ⟨qS', a', ha', hD, -⟩ | ⟨qS', a', ha', hD, -⟩ | ⟨v', a', hv', ha', hD, h⟩ |
    ⟨v', a', -, ha', hD, -⟩ | ⟨v', j', b, -, hb, hD, -⟩
  · omega
  · unfold kGsuf at hD; omega
  · unfold kFpre at hD
    have := sideBit_le v'
    obtain rfl : v' = v := sideBit_inj hv' hv (by omega)
    obtain rfl : a' = a := by omega
    exact h
  · have := sideBit_le v'; unfold kFsuf at hD; omega
  · have := sideBit_le v'; unfold kTr at hD; omega

theorem asem_fsuf {v : Side} {a : Nat} (hv : IsVert v) (ha : a ≤ 1)
    (h : ASem T u x y C (kFsuf v a)) :
    AHolds T (wordCells u) (frameOfWord u) (.fsuf v ((x : Int), (y : Int)) C a) := by
  have hsb := sideBit_le v
  unfold kFsuf at h
  rcases h with ⟨qS', a', ha', hD, -⟩ | ⟨qS', a', ha', hD, -⟩ | ⟨v', a', -, ha', hD, -⟩ |
    ⟨v', a', hv', ha', hD, h⟩ | ⟨v', j', b, -, hb, hD, -⟩
  · omega
  · unfold kGsuf at hD; omega
  · have := sideBit_le v'; unfold kFpre at hD; omega
  · unfold kFsuf at hD
    have := sideBit_le v'
    obtain rfl : v' = v := sideBit_inj hv' hv (by omega)
    obtain rfl : a' = a := by omega
    exact h
  · have := sideBit_le v'; unfold kTr at hD; omega

theorem asem_tr {v : Side} {j' b : Nat} (hv : IsVert v) (hb : b ≤ 1)
    (h : ASem T u x y C (j' * 16 + kTr v b)) :
    AHolds T (wordCells u) (frameOfWord u) (.tr v ((x : Int), (y : Int)) C j' b) := by
  have hsb := sideBit_le v
  unfold kTr at h
  rcases h with ⟨qS', a', ha', hD, -⟩ | ⟨qS', a', ha', hD, -⟩ | ⟨v', a', -, ha', hD, -⟩ |
    ⟨v', a', -, ha', hD, -⟩ | ⟨v', j'', b', hv', hb', hD, h⟩
  · omega
  · unfold kGsuf at hD; omega
  · have := sideBit_le v'; unfold kFpre at hD; omega
  · have := sideBit_le v'; unfold kFsuf at hD; omega
  · unfold kTr at hD
    have := sideBit_le v'
    obtain rfl : v' = v := sideBit_inj hv' hv (by omega)
    obtain ⟨rfl, rfl⟩ : j'' = j' ∧ b' = b := ⟨by omega, by omega⟩
    exact h

end Sem

/-! ## The bits of facts -/

/-- The bit of a quadruple whose numbers are at most `n`. -/
def RBit (w : Word) (n a b c d : Nat) : Prop :=
  a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ d ≤ n ∧ CBit w n a b c d

/-- The third number of the quadruple of a fact. -/
def encC : ADesc → Nat
  | .gpre _ qN _ _ => qN
  | .gsuf _ qN _ _ => qN
  | .fpre _ _ q _ => q
  | .fsuf _ _ q _ => q
  | .tr _ _ j _ _ => j

/-- The fourth number of the quadruple of a fact. -/
def encD : ADesc → Nat
  | .gpre _ _ qS a => qS * 16 + a
  | .gsuf _ _ qS a => qS * 16 + kGsuf a
  | .fpre v _ _ a => kFpre v a
  | .fsuf v _ _ a => kFsuf v a
  | .tr v _ _ j' b => j' * 16 + kTr v b

/-- The cell of a fact. -/
def cellA : ADesc → Cell
  | .gpre c _ _ _ => c
  | .gsuf c _ _ _ => c
  | .fpre _ c _ _ => c
  | .fsuf _ c _ _ => c
  | .tr _ c _ _ _ => c

/-- The bit of a fact in the word `w`, read with the guard `n`. -/
def ABit (w : Word) (n : Nat) (d : ADesc) : Prop :=
  RBit w n (cellA d).1.toNat (cellA d).2.toNat (encC d) (encD d)

/-! ## Formulas -/

section Formulas

variable {p : Nat}

/-- The formula of `RBit`. -/
def rbitF (n a b c d : NumExpr p) : Fm p :=
  .and (.le a n) (.and (.le b n) (.and (.le c n) (.and (.le d n) (cbitF n a b c d))))

@[simp] theorem eval_rbitF (w : Word) (n a b c d : NumExpr p) (env : Env p) :
    (rbitF n a b c d).eval w env ↔
      RBit w (n.eval env) (a.eval env) (b.eval env) (c.eval env) (d.eval env) := by
  simp only [rbitF, RBit, Fm.eval_and, Fm.eval_le, eval_cbitF]

/-- The numeric expression of the state of the side `v` in a pair of states. -/
def qOnE (v : Side) (eN eS : NumExpr p) : NumExpr p :=
  match v with
  | .north => eN
  | _ => eS

@[simp] theorem eval_qOnE (v : Side) (eN eS : NumExpr p) (env : Env p) :
    (qOnE v eN eS).eval env = qOn v (eN.eval env) (eS.eval env) := by
  cases v <;> rfl

/-- The numeric expression of the number of a state after the horizontal color `a`. -/
def numE (a : Nat) (e : NumExpr p) : NumExpr p :=
  if a = 0 then .const 0 else .add e (.const 1)

@[simp] theorem eval_numE (a : Nat) (e : NumExpr p) (env : Env p) :
    (numE a e).eval env = num a (e.eval env) := by
  unfold numE num
  split <;> rfl

/-- A disjunction over the colors `0` and `1`. -/
def anyBit (f : Nat → Fm p) : Fm p := .or (f 0) (f 1)

theorem eval_anyBit (f : Nat → Fm p) (w : Word) (env : Env p) :
    (anyBit f).eval w env ↔ ∃ a, a ≤ 1 ∧ (f a).eval w env := by
  simp only [anyBit, Fm.eval_or]
  constructor
  · rintro (h | h)
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
  · rintro ⟨a, ha, h⟩
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h

end Formulas

/-- The common edges on the side `v` start at the cell `(x, y)`, read in a word. -/
def StartW (w : Word) (n : Nat) (v : Side) (x y : Nat) : Prop :=
  OutSW w n (x - 1) y ∨ OutSW w n (x - 1) (nbY v y)

/-- The formula of `StartW`. -/
def startF {p : Nat} (v : Side) (n x y : NumExpr p) : Fm p :=
  .or (outSF n (.sub x (.const 1)) y) (outSF n (.sub x (.const 1)) (nbYE v y))

@[simp] theorem eval_startF {p : Nat} (w : Word) (v : Side) (n x y : NumExpr p) (env : Env p) :
    (startF v n x y).eval w env ↔ StartW w (n.eval env) v (x.eval env) (y.eval env) := by
  simp only [startF, StartW, Fm.eval_or, eval_outSF, eval_nbYE, NumExpr.eval]

@[simp] theorem eval_notStartF {p : Nat} (w : Word) (v : Side) (n x y : NumExpr p)
    (env : Env p) :
    (notStartF v n x y).eval w env ↔ NotStartW w (n.eval env) v (x.eval env) (y.eval env) := by
  simp only [notStartF, NotStartW, Fm.eval_and, eval_inSF, eval_nbYE, NumExpr.eval]

@[simp] theorem eval_notEndF {p : Nat} (w : Word) (v : Side) (n x y : NumExpr p)
    (env : Env p) :
    (notEndF v n x y).eval w env ↔ NotEndW w (n.eval env) v (x.eval env) (y.eval env) := by
  simp only [notEndF, NotEndW, Fm.eval_and, eval_inSF, eval_nbYE, NumExpr.eval]

/-- **One checked step of a scan on the vertical side `u` of the cell `(x, y)`**, read in a
word, from the state `q` to the state `q'` with the color `b`: a boundary edge with the marked
color `b` and the states `0`, or a common edge with the bit of the transition of the
neighboring row. -/
def SideStepW (w : Word) (n : Nat) (u : Side) (x y q b q' : Nat) : Prop :=
  (OutSW w n x (nbY u y) ∧ q = 0 ∧ q' = 0 ∧ MarkW w n x y u b) ∨
  (InSW w n x (nbY u y) ∧ RBit w n x (nbY u y) q (q' * 16 + kTr u.opposite b))

/-- The formula of `SideStepW`. -/
def sideStepF {p : Nat} (u : Side) (n x y q : NumExpr p) (b : Nat) (q' : NumExpr p) : Fm p :=
  .or (.and (outSF n x (nbYE u y))
      (.and (Fm.eq q (.const 0)) (.and (Fm.eq q' (.const 0)) (markF n x y u (.const b)))))
    (.and (inSF n x (nbYE u y))
      (rbitF n x (nbYE u y) q (.add (.mul q' (.const 16)) (.const (kTr u.opposite b)))))

@[simp] theorem eval_sideStepF {p : Nat} (w : Word) (u : Side) (n x y q : NumExpr p) (b : Nat)
    (q' : NumExpr p) (env : Env p) :
    (sideStepF u n x y q b q').eval w env ↔
      SideStepW w (n.eval env) u (x.eval env) (y.eval env) (q.eval env) b (q'.eval env) := by
  simp only [sideStepF, SideStepW, Fm.eval_or, Fm.eval_and, eval_outSF, eval_inSF, eval_nbYE,
    Fm.eval_eq, eval_markF, eval_rbitF, NumExpr.eval]

/-! ## Steps read in a word -/

section Bridge

variable {T : List WangTile} {u w : Word} {n : Nat}

theorem startW_iff (hR : Reads u w n) {v : Side} (hv : IsVert v) {x y : Nat} (hx : 1 ≤ x)
    (hy : 1 ≤ y) : StartW w n v x y ↔ IStart (wordCells u) v ((x : Int), (y : Int)) := by
  have e1 : neighbor ((x : Int), (y : Int)) .west = (((x - 1 : Nat) : Int), (y : Int)) := by
    show ((x : Int) - 1, (y : Int)) = _
    congr 1
    omega
  unfold StartW IStart
  rw [e1, neighbor_vert hv (x - 1) hy, outSW_iff_not, outSW_iff_not, hR.cell, hR.cell]

/-- A checked step read in a word is a step of a scan whose requirement holds, if the bits of
the word are facts. -/
theorem sideStep_of_W (hR : Reads u w n) (hF : FrameOK u) {uu : Side} (hu : IsVert uu)
    {x y q b q' : Nat} (hc : wordCells u ((x : Int), (y : Int))) (hb : b ≤ 1)
    (hs : ∀ a1 a2 a3 a4, a1 ≤ n → a2 ≤ n → a3 ≤ n → a4 ≤ n → CBit w n a1 a2 a3 a4 →
      ASem T u a1 a2 a3 a4)
    (h : SideStepW w n uu x y q b q') :
    ∃ r, SideStep (wordCells u) (frameOfWord u) uu ((x : Int), (y : Int)) false q b q' r ∧
      ∀ d, r = some d → AHolds T (wordCells u) (frameOfWord u) d := by
  obtain ⟨hx, hy⟩ := one_le_of_wordCells hc
  have hnb := neighbor_vert hu x hy
  rcases h with ⟨hout, rfl, rfl, hmark⟩ | ⟨hin, h1, h2, h3, h4, hbit⟩
  · have hn : ¬ wordCells u (neighbor ((x : Int), (y : Int)) uu) := by
      rw [hnb, ← hR.cell]
      exact (outSW_iff_not _ _ _ _).mp hout
    refine ⟨none, Or.inl ⟨hn, rfl, rfl, ?_, rfl⟩, fun d hd => by cases hd⟩
    exact (wordMarks_iff_frameOfWord hF hc hn b).mp ((hR.mark x y uu b).mp hmark)
  · have hn : wordCells u (neighbor ((x : Int), (y : Int)) uu) := by
      rw [hnb, ← hR.cell]
      exact hin
    have htr := asem_tr (isVert_opposite hu) hb (hs _ _ _ _ h1 h2 h3 h4 hbit)
    refine ⟨some (.tr uu.opposite (neighbor ((x : Int), (y : Int)) uu) q q' b),
      Or.inr (Or.inl ⟨hn, rfl, rfl⟩), fun d hd => ?_⟩
    cases hd
    rw [hnb]
    exact htr

/-- A step of a scan whose requirement has its bit is read in the word. -/
theorem sideStepW_of (hR : Reads u w n) (hF : FrameOK u) {uu : Side} (hu : IsVert uu)
    {x y q b q' : Nat} (hc : wordCells u ((x : Int), (y : Int))) {r : Option ADesc}
    (h : SideStep (wordCells u) (frameOfWord u) uu ((x : Int), (y : Int)) false q b q' r)
    (hq : ∀ d, r = some d → ABit w n d) : SideStepW w n uu x y q b q' := by
  obtain ⟨hx, hy⟩ := one_le_of_wordCells hc
  have hnb := neighbor_vert hu x hy
  rcases h with ⟨hn, rfl, rfl, hb, -⟩ | ⟨hn, -, rfl⟩ | ⟨-, hf, -⟩
  · refine Or.inl ⟨?_, rfl, rfl, ?_⟩
    · rw [outSW_iff_not, hR.cell, ← hnb]
      exact hn
    · rw [hR.mark, hb]
      exact wordMarks_frameOfWord (hF _ _ hc hn).1
  · refine Or.inr ⟨?_, ?_⟩
    · rw [hR.cell, ← hnb]
      exact hn
    · have := hq _ rfl
      simp only [ABit, cellA, encC, encD] at this
      rw [hnb] at this
      simp only [Int.toNat_natCast] at this
      exact this
  · cases hf

end Bridge

end Tiling.Wang4
