module

public import Tiling.Wang.Bound
public import Complexity.Planar.Reduction
import Lean.Elab.Tactic.Omega

/-!
# Scanning the board of a list of operations

A formula emitter can go through the parts and caps of the board of a fixed list of
operations whose first main bundle is given by numeric expressions, and write one clause for
every hit. The emitter follows the definitions of the columns and caps of the operations
literally; the expressions for the wires are built with the same additions and subtractions.

This file defines the emitters for the hits of a cell and of a mark, and the scanning emitter
of a list of operations, and shows that they write as many clauses as there are hits.
-/

@[expose] public section

namespace Tiling

open Complexity Complexity.SAT Complexity.StackTableauEmitter Complexity.Planar.Emit

/-- The clause that stands for a hit. -/
def hitC : Clause := [⟨0, true⟩]

/-- The clause that ends a group of hits. -/
def endC : Clause := [⟨0, false⟩]

theorem rep_add {α : Type} (x : α) (n m : Nat) :
    List.replicate n x ++ List.replicate m x = List.replicate (n + m) x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

theorem flatMap_replicate_eqN {α : Type} (x : α) (f : Nat → Nat) (q : Nat) : ∀ l : List Nat,
    l.flatMap (fun i => List.replicate (eqN (f i) q) x) =
      List.replicate (l.countP (fun i => decide (f i = q))) x := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih, rep_add, List.countP_cons]
    congr 1
    unfold eqN
    by_cases h : f a = q
    · simp [h]; omega
    · simp [h]

section programs

variable {k : Nat}

/-- Write the clause of a hit. -/
def hitP : ClauseProgram k := .clause [⟨.const 0, true⟩]

/-- Write the clause that ends a group. -/
def endP : ClauseProgram k := .clause [⟨.const 0, false⟩]

theorem hitP_emit (w : List Bool) (env : Env k) :
    (hitP : ClauseProgram k).emit w env = [hitC] := rfl

theorem endP_emit (w : List Bool) (env : Env k) :
    (endP : ClauseProgram k).emit w env = [endC] := rfl

/-- The pairing, as an expression. -/
def pairX (a b : NumExpr k) : NumExpr k := .add (.mul (.add a b) (.add a b)) a

theorem pairX_eval (a b : NumExpr k) (env : Env k) :
    (pairX a b).eval env = pair (a.eval env) (b.eval env) := rfl

/-- Write a hit if the two numbers are equal. -/
def eqP (a b : NumExpr k) : ClauseProgram k := .ifLe a b (.ifLe b a hitP .skip) .skip

theorem eqP_emit (a b : NumExpr k) (w : List Bool) (env : Env k) :
    (eqP a b).emit w env = List.replicate (eqN (a.eval env) (b.eval env)) hitC := by
  show (if a.eval env ≤ b.eval env then
      (if b.eval env ≤ a.eval env then (hitP : ClauseProgram k).emit w env
        else (ClauseProgram.skip : ClauseProgram k).emit w env)
      else (ClauseProgram.skip : ClauseProgram k).emit w env) = _
  unfold eqN
  by_cases h : a.eval env = b.eval env
  · rw [ite_eq_left (by omega : a.eval env ≤ b.eval env),
      ite_eq_left (by omega : b.eval env ≤ a.eval env), ite_eq_left h]
    rfl
  · rw [ite_eq_right h]
    by_cases h1 : a.eval env ≤ b.eval env
    · rw [ite_eq_left h1, ite_eq_right (by omega : ¬ b.eval env ≤ a.eval env)]
      rfl
    · rw [ite_eq_right h1]
      rfl

/-! ## The hits of a cell and of a mark -/

/-- Write the hits of a part for the cell with the code `q`. -/
def cellPartP (q T lo hi : NumExpr k) : ClauseProgram k :=
  .forDown (.sub hi lo) (eqP (pairX T.lift (.add lo.lift (.var 0))) q.lift)

theorem cellPartP_emit (q T lo hi : NumExpr k) (α β : Bool) (w : List Bool) (env : Env k) :
    (cellPartP q T lo hi).emit w env =
      List.replicate (cph (q.eval env) (T.eval env) (lo.eval env) (hi.eval env) α β) hitC := by
  simp only [cellPartP, ClauseProgram.emit_forDown, eqP_emit, pairX_eval, NumExpr.eval_lift]
  have e : ∀ i : Nat, (NumExpr.add lo.lift (.var 0) : NumExpr (k + 1)).eval (extend i env) =
      lo.eval env + i := by
    intro i
    show lo.lift.eval (extend i env) + i = _
    rw [NumExpr.eval_lift]
  simp only [e]
  rw [flatMap_replicate_eqN hitC (fun i => pair (T.eval env) (lo.eval env + i)) (q.eval env),
    List.countP_reverse]
  rfl

/-- Write the hits of a part for the mark with the code `q`. -/
def markPartP (q T lo hi : NumExpr k) (α β : Bool) : ClauseProgram k :=
  .ifLe (.add lo (.const 1)) hi
    (.seq (eqP (pairX (pairX T lo) (.const (pair 0 α.toNat))) q)
      (eqP (pairX (pairX T (.pred hi)) (.const (pair 2 β.toNat))) q))
    .skip

theorem markPartP_emit (q T lo hi : NumExpr k) (α β : Bool) (w : List Bool) (env : Env k) :
    (markPartP q T lo hi α β).emit w env =
      List.replicate (mph (q.eval env) (T.eval env) (lo.eval env) (hi.eval env) α β) hitC := by
  show (if lo.eval env + 1 ≤ hi.eval env then
      (eqP (pairX (pairX T lo) (.const (pair 0 α.toNat))) q).emit w env ++
        (eqP (pairX (pairX T (.pred hi)) (.const (pair 2 β.toNat))) q).emit w env
      else (ClauseProgram.skip : ClauseProgram k).emit w env) = _
  unfold mph
  by_cases h : lo.eval env + 1 ≤ hi.eval env
  · rw [ite_eq_left h, ite_eq_left h, eqP_emit, eqP_emit, rep_add]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

/-- Write the hits of a cap for the mark with the code `q`. -/
def markCapP (q T Y : NumExpr k) (b : Bool) : ClauseProgram k :=
  .seq (eqP (pairX (pairX T Y) (.const (pair 3 b.toNat))) q)
    (.ifLe (.const 1) T (eqP (pairX (pairX (.pred T) Y) (.const (pair 1 b.toNat))) q) .skip)

theorem markCapP_emit (q T Y : NumExpr k) (b : Bool) (w : List Bool) (env : Env k) :
    (markCapP q T Y b).emit w env =
      List.replicate (mch (q.eval env) (T.eval env) (Y.eval env) b) hitC := by
  show (eqP (pairX (pairX T Y) (.const (pair 3 b.toNat))) q).emit w env ++
      (if 1 ≤ T.eval env then
        (eqP (pairX (pairX (.pred T) Y) (.const (pair 1 b.toNat))) q).emit w env
        else (ClauseProgram.skip : ClauseProgram k).emit w env) = _
  unfold mch
  by_cases h : 1 ≤ T.eval env
  · rw [ite_eq_left h, ite_eq_left h, eqP_emit, eqP_emit, rep_add]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, eqP_emit]
    show _ ++ [] = _
    rw [List.append_nil, Nat.add_zero]
    rfl

/-- What is looked for: a cell or a mark. -/
inductive Mode where
  | cell
  | mark

/-- The hits of a part. -/
def Mode.ph : Mode → Nat → Nat → Nat → Nat → Bool → Bool → Nat
  | .cell => cph
  | .mark => mph

/-- The hits of a cap. -/
def Mode.ch : Mode → Nat → Nat → Nat → Bool → Nat
  | .cell => cch
  | .mark => mch

theorem Mode.ph_empty (m : Mode) (q T a : Nat) (α β : Bool) : m.ph q T a a α β = 0 := by
  cases m
  · exact cph_empty q T a α β
  · exact mph_empty q T a α β

/-- Write the hits of a part. -/
def partP (m : Mode) (q T lo hi : NumExpr k) (α β : Bool) : ClauseProgram k :=
  match m with
  | .cell => cellPartP q T lo hi
  | .mark => markPartP q T lo hi α β

/-- Write the hits of a cap. -/
def capP (m : Mode) (q T Y : NumExpr k) (b : Bool) : ClauseProgram k :=
  match m with
  | .cell => .skip
  | .mark => markCapP q T Y b

theorem partP_emit (m : Mode) (q T lo hi : NumExpr k) (α β : Bool) (w : List Bool)
    (env : Env k) : (partP m q T lo hi α β).emit w env =
      List.replicate (m.ph (q.eval env) (T.eval env) (lo.eval env) (hi.eval env) α β) hitC := by
  cases m
  · exact cellPartP_emit q T lo hi α β w env
  · exact markPartP_emit q T lo hi α β w env

theorem capP_emit (m : Mode) (q T Y : NumExpr k) (b : Bool) (w : List Bool) (env : Env k) :
    (capP m q T Y b).emit w env =
      List.replicate (m.ch (q.eval env) (T.eval env) (Y.eval env) b) hitC := by
  cases m
  · rfl
  · exact markCapP_emit q T Y b w env

end programs

/-! ## The hits of the columns and caps of operations -/

/-- The signals of the columns of an elementary operation. -/
def Op.sigs : Op → List (Bool × Bool)
  | .sw false => [(false, true)]
  | .sw true => [(true, true), (false, true), (true, true)]
  | .endL _ => [(false, false)]
  | .endR _ => [(false, false)]
  | .newR _ => [(false, false)]
  | .newL _ => [(false, false)]

theorem Op.tcols_eq (o : Op) (a b : Nat) :
    o.tcols a b = o.sigs.map (fun s => (a, b, s.1, s.2)) := by
  cases o with
  | sw c => cases c <;> rfl
  | endL p => rfl
  | endR q => rfl
  | newR p => rfl
  | newL p => rfl

theorem Op.sigs_length (o : Op) : o.sigs.length = o.width := by
  cases o with
  | sw c => cases c <;> rfl
  | endL p => rfl
  | endR q => rfl
  | newR p => rfl
  | newL p => rfl

section hits

variable (ph : Nat → Nat → Nat → Bool → Bool → Nat) (ch : Nat → Nat → Bool → Nat)

/-- The hits of columns with the same bundle and the signals `ss`. -/
def sigsHits (T a b : Nat) : List (Bool × Bool) → Nat
  | [] => 0
  | s :: ss => ph T a b s.1 s.2 + sigsHits (T + 1) a b ss

/-- The hits of an idle part in `n` columns. -/
def idleHits (T m₁ m₂ : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ph T m₁ m₂ false false + idleHits (T + 1) m₁ m₂ n

theorem idleHits_add (m₁ m₂ : Nat) : ∀ (n n' T : Nat),
    idleHits ph T m₁ m₂ (n + n') = idleHits ph T m₁ m₂ n + idleHits ph (T + n) m₁ m₂ n' := by
  intro n
  induction n with
  | zero => intro n' T; simp [idleHits]
  | succ n ih =>
    intro n' T
    rw [Nat.succ_add]
    simp only [idleHits, ih]
    rw [show T + 1 + n = T + (n + 1) by omega]
    omega

theorem colsHits_main (hph : ∀ T a α β, ph T a a α β = 0) (a b : Nat) :
    ∀ (ss : List (Bool × Bool)) (T : Nat),
      colsHits ph T ((ss.map (fun s => (a, b, s.1, s.2))).map mainCol) = sigsHits ph T a b ss := by
  intro ss
  induction ss with
  | nil => intro T; rfl
  | cons s ss ih =>
    intro T
    simp only [List.map_cons, colsHits, sigsHits, ih]
    show ph T a b s.1 s.2 + ph T 1 1 false false + _ = _
    rw [hph]
    omega

theorem colsHits_side (m₁ m₂ a b : Nat) : ∀ (ss : List (Bool × Bool)) (T : Nat),
    colsHits ph T ((ss.map (fun s => (a, b, s.1, s.2))).map (sideCol m₁ m₂)) =
      sigsHits ph T a b ss + idleHits ph T m₁ m₂ ss.length := by
  intro ss
  induction ss with
  | nil => intro T; rfl
  | cons s ss ih =>
    intro T
    simp only [List.map_cons, colsHits, sigsHits, ih, List.length_cons, idleHits]
    show ph T m₁ m₂ false false + ph T a b s.1 s.2 + _ = _
    omega

/-- The hits of the columns and caps of a list of elementary operations on a bundle. -/
def trackHits : List Op → Nat → Nat → Nat → Nat
  | [], _, _, _ => 0
  | o :: os, X, a, b =>
      sigsHits ph X a b o.sigs + capsHits ch (o.caps (X + o.width) a b) +
        trackHits os (X + o.width) (o.nlo a) (o.nhi b)

/-- The columns of a side bundle beside an idle part have the hits of the bundle and of the
idle part. -/
theorem trackHits_side (m₁ m₂ : Nat) : ∀ (os : List Op) (X a b : Nat),
    colsHits ph X ((tcolsL os a b).map (sideCol m₁ m₂)) + capsHits ch (tcapsL os X a b) =
      trackHits ph ch os X a b + idleHits ph X m₁ m₂ (owidth os) := by
  intro os
  induction os with
  | nil => intro X a b; rfl
  | cons o os ih =>
    intro X a b
    have h := ih (X + o.width) (o.nlo a) (o.nhi b)
    simp only [tcolsL, tcapsL, trackHits, owidth, List.map_append, colsHits_append,
      capsHits_append, List.length_map, Op.tcols_length]
    rw [o.tcols_eq, colsHits_side, o.sigs_length, idleHits_add]
    omega

/-- The hits of the columns and caps of an operation of a board. -/
def GOp.hits (g : GOp) (X ℓ r : Nat) : Nat :=
  colsHits ph X (g.cols ℓ r) + capsHits ch (g.caps X ℓ r)

theorem gHits_cons (g : GOp) (gs : List GOp) (X ℓ r : Nat) :
    gHits ph ch (g :: gs) X ℓ r =
      g.hits ph ch X ℓ r + gHits ph ch gs (X + g.width) (g.nlo ℓ) (g.nhi r) := by
  unfold gHits GOp.hits
  simp only [gcols, gcaps, colsHits_append, capsHits_append, GOp.cols_length]
  omega

/-- The caps with the colors `p` on the wires from `Y₀ + i` on. -/
def capListFrom (T Y₀ : Nat) : Nat → List Bool → List (Nat × Nat × Bool)
  | _, [] => []
  | i, c :: p => (T, Y₀ + i, c) :: capListFrom T Y₀ (i + 1) p

theorem capListFrom_eq (T Y₀ : Nat) : ∀ (p : List Bool) (i : Nat),
    capListFrom T Y₀ i p =
      (List.range p.length).map (fun j => (T, Y₀ + i + j, p.getD j false)) := by
  intro p
  induction p with
  | nil => intro i; rfl
  | cons c p ih =>
    intro i
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [capListFrom, ih]
    congr 1
    apply List.map_congr_left
    intro j _
    show (T, Y₀ + (i + 1) + j, p.getD j false) = (T, Y₀ + i + (j + 1), (c :: p).getD (j + 1) false)
    rw [show Y₀ + (i + 1) + j = Y₀ + i + (j + 1) by omega]
    rfl

theorem capList_eq_from (T Y₀ : Nat) (p : List Bool) : capList T Y₀ p = capListFrom T Y₀ 0 p := by
  rw [capListFrom_eq]
  rfl

end hits

/-! ## The scanning emitters -/

section scan

variable {k : Nat} (part : NumExpr k → NumExpr k → NumExpr k → Bool → Bool → ClauseProgram k)
  (cap : NumExpr k → NumExpr k → Bool → ClauseProgram k)

/-- Write the hits of columns with the same bundle and the signals `ss`. -/
def sigsP (T a b : NumExpr k) : List (Bool × Bool) → ClauseProgram k
  | [] => .skip
  | s :: ss => .seq (part T a b s.1 s.2) (sigsP (.add T (.const 1)) a b ss)

/-- Write the hits of an idle part in `n` columns. -/
def idleP (m₁ m₂ : NumExpr k) : Nat → NumExpr k → ClauseProgram k
  | 0, _ => .skip
  | n + 1, T => .seq (part T m₁ m₂ false false) (idleP m₁ m₂ n (.add T (.const 1)))

/-- Write the hits of the caps with the colors `p` on the wires from `Y₀ + i` on. -/
def capListP (T Y₀ : NumExpr k) : Nat → List Bool → ClauseProgram k
  | _, [] => .skip
  | i, c :: p => .seq (cap T (.add Y₀ (.const i)) c) (capListP T Y₀ (i + 1) p)

/-- Write the hits of the caps of an elementary operation. -/
def Op.capsP : Op → NumExpr k → NumExpr k → NumExpr k → ClauseProgram k
  | .sw _, _, _, _ => .skip
  | .endL p, T, a, _ => capListP cap T a 0 p
  | .endR q, T, _, b => cap T (.pred b) q
  | .newR p, T, _, b => capListP cap T b 0 p
  | .newL p, T, a, _ => capListP cap T (.sub a (.const p.length)) 0 p

/-- The first wire of the bundle behind an operation, as an expression. -/
def Op.nloE : Op → NumExpr k → NumExpr k
  | .endL p, a => .add a (.const p.length)
  | .newL p, a => .sub a (.const p.length)
  | .sw _, a => a
  | .endR _, a => a
  | .newR _, a => a

/-- The end of the bundle behind an operation, as an expression. -/
def Op.nhiE : Op → NumExpr k → NumExpr k
  | .endR _, b => .pred b
  | .newR p, b => .add b (.const p.length)
  | .sw _, b => b
  | .endL _, b => b
  | .newL _, b => b

theorem Op.nloE_eval (o : Op) (a : NumExpr k) (env : Env k) :
    (o.nloE a).eval env = o.nlo (a.eval env) := by
  cases o <;> rfl

theorem Op.nhiE_eval (o : Op) (b : NumExpr k) (env : Env k) :
    (o.nhiE b).eval env = o.nhi (b.eval env) := by
  cases o <;> rfl

/-- Write the hits of the columns and caps of a list of elementary operations on a bundle. -/
def trackP : List Op → NumExpr k → NumExpr k → NumExpr k → ClauseProgram k
  | [], _, _, _ => .skip
  | o :: os, X, a, b =>
      .seq (sigsP part X a b o.sigs)
        (.seq (o.capsP cap (.add X (.const o.width)) a b)
          (trackP os (.add X (.const o.width)) (o.nloE a) (o.nhiE b)))

/-- Write the hits of the columns and caps of an operation of a board. -/
def GOp.scanP : GOp → NumExpr k → NumExpr k → NumExpr k → ClauseProgram k
  | .elem o, X, ℓ, r => .seq (sigsP part X ℓ r o.sigs) (o.capsP cap (.add X (.const o.width)) ℓ r)
  | .join C, X, ℓ, r =>
      .seq (trackP part cap (ptrack C) X (.add (.add r (.const 2)) (.const (pbase C)))
          (.add (.add r (.const 2)) (.const (pbase C))))
        (.seq (idleP part ℓ r (owidth (ptrack C)) X)
          (capListP cap (.add X (.const (owidth (ptrack C)))) r 0 zero4))
  | .cut τ n, X, ℓ, r =>
      .seq (part X ℓ r false false)
        (.seq (capListP cap (.add X (.const 1)) (.add ℓ (.const n)) 0 zero4)
          (.seq (trackP part cap τ (.add X (.const 1)) ℓ (.add ℓ (.const n)))
            (idleP part (.add (.add ℓ (.const n)) (.const 4)) r (owidth τ) (.add X (.const 1)))))

/-- The first wire of the main bundle behind an operation, as an expression. -/
def GOp.nloE : GOp → NumExpr k → NumExpr k
  | .elem o, ℓ => o.nloE ℓ
  | .join _, ℓ => ℓ
  | .cut _ n, ℓ => .add (.add ℓ (.const n)) (.const 4)

/-- The end of the main bundle behind an operation, as an expression. -/
def GOp.nhiE : GOp → NumExpr k → NumExpr k
  | .elem o, r => o.nhiE r
  | .join C, r => .add (.add r (.const 4)) (.const (patchLen C))
  | .cut _ _, r => r

theorem GOp.nloE_eval (g : GOp) (ℓ : NumExpr k) (env : Env k) :
    (g.nloE ℓ).eval env = g.nlo (ℓ.eval env) := by
  cases g with
  | elem o => exact o.nloE_eval ℓ env
  | join C => rfl
  | cut τ n => rfl

theorem GOp.nhiE_eval (g : GOp) (r : NumExpr k) (env : Env k) :
    (g.nhiE r).eval env = g.nhi (r.eval env) := by
  cases g with
  | elem o => exact o.nhiE_eval r env
  | join C => rfl
  | cut τ n => rfl

/-- Write the hits of the columns and caps of a list of operations of a board. -/
def scanP : List GOp → NumExpr k → NumExpr k → NumExpr k → ClauseProgram k
  | [], _, _, _ => .skip
  | g :: gs, X, ℓ, r =>
      .seq (g.scanP part cap X ℓ r) (scanP gs (.add X (.const g.width)) (g.nloE ℓ) (g.nhiE r))

variable (ph : Nat → Nat → Nat → Bool → Bool → Nat) (ch : Nat → Nat → Bool → Nat)
  (w : List Bool) (env : Env k)
  (hpart : ∀ T lo hi α β, (part T lo hi α β).emit w env =
    List.replicate (ph (T.eval env) (lo.eval env) (hi.eval env) α β) hitC)
  (hcap : ∀ T Y b, (cap T Y b).emit w env = List.replicate (ch (T.eval env) (Y.eval env) b) hitC)

include hpart in
theorem sigsP_emit (a b : NumExpr k) : ∀ (ss : List (Bool × Bool)) (T : NumExpr k),
    (sigsP part T a b ss).emit w env =
      List.replicate (sigsHits ph (T.eval env) (a.eval env) (b.eval env) ss) hitC := by
  intro ss
  induction ss with
  | nil => intro T; rfl
  | cons s ss ih =>
    intro T
    simp only [sigsP, ClauseProgram.emit_seq, hpart, ih, rep_add]
    rfl

include hpart in
theorem idleP_emit (m₁ m₂ : NumExpr k) : ∀ (n : Nat) (T : NumExpr k),
    (idleP part m₁ m₂ n T).emit w env =
      List.replicate (idleHits ph (T.eval env) (m₁.eval env) (m₂.eval env) n) hitC := by
  intro n
  induction n with
  | zero => intro T; rfl
  | succ n ih =>
    intro T
    simp only [idleP, ClauseProgram.emit_seq, hpart, ih, rep_add]
    rfl

include hcap in
theorem capListP_emit (T Y₀ : NumExpr k) : ∀ (p : List Bool) (i : Nat),
    (capListP cap T Y₀ i p).emit w env =
      List.replicate (capsHits ch (capListFrom (T.eval env) (Y₀.eval env) i p)) hitC := by
  intro p
  induction p with
  | nil => intro i; rfl
  | cons c p ih =>
    intro i
    simp only [capListP, ClauseProgram.emit_seq, hcap, ih, rep_add]
    rfl

include hcap in
theorem Op.capsP_emit (o : Op) (T a b : NumExpr k) :
    (o.capsP cap T a b).emit w env =
      List.replicate (capsHits ch (o.caps (T.eval env) (a.eval env) (b.eval env))) hitC := by
  cases o with
  | sw c => rfl
  | endL p =>
    show (capListP cap T a 0 p).emit w env = _
    rw [capListP_emit cap ch w env hcap, ← capList_eq_from]
    rfl
  | endR q =>
    show (cap T (.pred b) q).emit w env = _
    rw [hcap]
    show _ = List.replicate (ch (T.eval env) (b.eval env - 1) q + 0) hitC
    rfl
  | newR p =>
    show (capListP cap T b 0 p).emit w env = _
    rw [capListP_emit cap ch w env hcap, ← capList_eq_from]
    rfl
  | newL p =>
    show (capListP cap T (.sub a (.const p.length)) 0 p).emit w env = _
    rw [capListP_emit cap ch w env hcap, ← capList_eq_from]
    rfl

include hpart hcap in
theorem trackP_emit : ∀ (os : List Op) (X a b : NumExpr k),
    (trackP part cap os X a b).emit w env =
      List.replicate (trackHits ph ch os (X.eval env) (a.eval env) (b.eval env)) hitC := by
  intro os
  induction os with
  | nil => intro X a b; rfl
  | cons o os ih =>
    intro X a b
    simp only [trackP, ClauseProgram.emit_seq, sigsP_emit part ph w env hpart,
      Op.capsP_emit cap ch w env hcap, ih, rep_add, Op.nloE_eval, Op.nhiE_eval]
    rw [← Nat.add_assoc]
    rfl

include hpart hcap in
/-- **The scanning emitter of an operation writes its hits.** -/
theorem GOp.scanP_emit (hph : ∀ T a α β, ph T a a α β = 0) (g : GOp) (X ℓ r : NumExpr k) :
    (g.scanP part cap X ℓ r).emit w env =
      List.replicate (g.hits ph ch (X.eval env) (ℓ.eval env) (r.eval env)) hitC := by
  cases g with
  | elem o =>
    simp only [GOp.scanP, ClauseProgram.emit_seq, sigsP_emit part ph w env hpart,
      Op.capsP_emit cap ch w env hcap, rep_add]
    congr 1
    show _ = colsHits ph (X.eval env) ((o.tcols (ℓ.eval env) (r.eval env)).map mainCol) +
      capsHits ch (o.caps (X.eval env + o.width) (ℓ.eval env) (r.eval env))
    rw [o.tcols_eq, colsHits_main ph hph]
    rfl
  | join C =>
    simp only [GOp.scanP, ClauseProgram.emit_seq, trackP_emit part cap ph ch w env hpart hcap,
      idleP_emit part ph w env hpart, capListP_emit cap ch w env hcap, rep_add]
    congr 1
    have hside := trackHits_side ph ch (ℓ.eval env) (r.eval env) (ptrack C) (X.eval env)
      (r.eval env + 2 + pbase C) (r.eval env + 2 + pbase C)
    show _ = colsHits ph (X.eval env)
        ((tcolsL (ptrack C) (r.eval env + 2 + pbase C) (r.eval env + 2 + pbase C)).map
          (sideCol (ℓ.eval env) (r.eval env))) +
      capsHits ch (tcapsL (ptrack C) (X.eval env) (r.eval env + 2 + pbase C)
          (r.eval env + 2 + pbase C) ++
        capList (X.eval env + owidth (ptrack C)) (r.eval env) zero4)
    rw [capsHits_append, capList_eq_from]
    have e1 : ((r.add (NumExpr.const 2)).add (NumExpr.const (pbase C))).eval env =
        r.eval env + 2 + pbase C := rfl
    have e2 : (X.add (NumExpr.const (owidth (ptrack C)))).eval env =
        X.eval env + owidth (ptrack C) := rfl
    rw [e1, e2]
    omega
  | cut τ n =>
    simp only [GOp.scanP, ClauseProgram.emit_seq, trackP_emit part cap ph ch w env hpart hcap,
      idleP_emit part ph w env hpart, capListP_emit cap ch w env hcap, hpart, rep_add]
    congr 1
    have hside := trackHits_side ph ch (ℓ.eval env + n + 4) (r.eval env) τ (X.eval env + 1)
      (ℓ.eval env) (ℓ.eval env + n)
    show _ = colsHits ph (X.eval env) (mainCol (ℓ.eval env, r.eval env, false, false) ::
        (tcolsL τ (ℓ.eval env) (ℓ.eval env + n)).map
          (sideCol (ℓ.eval env + n + 4) (r.eval env))) +
      capsHits ch (capList (X.eval env + 1) (ℓ.eval env + n) zero4 ++
        tcapsL τ (X.eval env + 1) (ℓ.eval env) (ℓ.eval env + n))
    rw [capsHits_append, capList_eq_from]
    simp only [colsHits]
    have h0 : ph (X.eval env) 1 1 false false = 0 := hph _ _ _ _
    show ph (X.eval env) (ℓ.eval env) (r.eval env) false false +
        (capsHits ch (capListFrom (X.eval env + 1) (ℓ.eval env + n) 0 zero4) +
          (trackHits ph ch τ (X.eval env + 1) (ℓ.eval env) (ℓ.eval env + n) +
            idleHits ph (X.eval env + 1) (ℓ.eval env + n + 4) (r.eval env) (owidth τ))) =
      ph (X.eval env) (ℓ.eval env) (r.eval env) false false +
        ph (X.eval env) 1 1 false false + _ + _
    omega

include hpart hcap in
/-- **The scanning emitter of a list of operations writes its hits.** -/
theorem scanP_emit (hph : ∀ T a α β, ph T a a α β = 0) : ∀ (gs : List GOp) (X ℓ r : NumExpr k),
    (scanP part cap gs X ℓ r).emit w env =
      List.replicate (gHits ph ch gs (X.eval env) (ℓ.eval env) (r.eval env)) hitC := by
  intro gs
  induction gs with
  | nil => intro X ℓ r; rfl
  | cons g gs ih =>
    intro X ℓ r
    simp only [scanP, ClauseProgram.emit_seq, GOp.scanP_emit part cap ph ch w env hpart hcap hph,
      ih, rep_add, GOp.nloE_eval, GOp.nhiE_eval, gHits_cons]
    rfl

end scan

end Tiling
