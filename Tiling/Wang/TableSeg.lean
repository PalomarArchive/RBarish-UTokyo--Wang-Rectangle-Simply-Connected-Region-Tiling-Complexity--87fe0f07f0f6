module

public import Tiling.Wang.Sweeps
import Lean.Elab.Tactic.Omega

/-!
# The segment of the swept program of an occurrence table

The swept program of an occurrence table consists of the sweeps of the assignment, of the
clauses with their blocks, and of the release of the variables. This file puts the segment of
the whole program together from the segments of the sweeps, with loops over the variables and
the clauses, and shows that it is correct for the operations of the board of the program.

The footprints of the clauses and of the blocks do not depend on the clause or the variable.
The footprints of the sweeps of the assignment and of the release grow with the length of the
string, and the anchors of these loops are sums that have closed forms.
-/

@[expose] public section

namespace Tiling

open Complexity Complexity.SAT Complexity.StackTableauEmitter Complexity.Planar.Emit
open AStep

/-! ## The program -/

/-- The sweeps of the program of a clause with the row `row` of the occurrence table. -/
def clauseSteps (W : Nat) (row : Nat → Bool × Bool) : List Step :=
  sweeps W headQ ++ ((List.range W).flatMap (fun v => sweeps (W + 1) (blockQ v (row v))) ++
    sweeps (W + 1) (ashift W tailQ))

/-- The swept program of a table without its first step. -/
def tableP (M W : Nat) (bits : Nat → Nat → Bool × Bool) : List Step :=
  (List.range W).flatMap (fun v => sweep v (ins 0)) ++
    ((List.range M).flatMap (fun j => clauseSteps W (bits j)) ++
      (List.range W).flatMap (fun v => sweeps (W - v) releaseQ))

theorem sweptTable_eq (M W : Nat) (bits : Nat → Nat → Bool × Bool) :
    sweptTable M W bits = .append :: tableP M W bits := rfl

theorem tableP_eq_sweeps (M W : Nat) (bits : Nat → Nat → Bool × Bool) :
    tableP M W bits = sweeps 0 (tableQ M W bits) := by
  have h := swept_tableQ M W bits
  rw [sweptTable_eq] at h
  unfold swept at h
  exact (List.cons.inj h).2.symm

/-- The swept program of a table can be carried out, never reaches the empty string, and
ends with one letter. -/
theorem tableP_facts (M W : Nat) (bits : Nat → Nat → Bool × Bool) :
    pfits 1 (tableP M W bits) = true ∧ ppos 1 (tableP M W bits) = true ∧
      plen 1 (tableP M W bits) = 1 := by
  rw [tableP_eq_sweeps]
  obtain ⟨hf, hl⟩ := afitting_tableQ M W bits
  have := sweeps_facts (tableQ M W bits) 0 hf
  rw [hl] at this
  exact this

theorem macroProg_flatMap_range (F : Nat → List Step) (Lf : Nat → Nat) : ∀ n,
    (∀ j, j < n → plen (Lf j) (F j) = Lf (j + 1)) →
    macroProg (Lf 0) ((List.range n).flatMap F) =
        (List.range n).flatMap (fun j => macroProg (Lf j) (F j)) ∧
      plen (Lf 0) ((List.range n).flatMap F) = Lf n := by
  intro n
  induction n with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih (fun j hj => h j (by omega))
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, macroProg_append, plen_append,
      h1, h2]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact ⟨trivial, h n (by omega)⟩

theorem mops_flatMap {α : Type} (l : List α) (G : α → List MStep) :
    mops (l.flatMap G) = l.flatMap (fun a => mops (G a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, mops_append, ih]

/-! ## The assignment -/

theorem tri (j : Nat) : (j + 1) * (j + 1 - 1) = j * (j - 1) + 2 * j := by
  cases j with
  | zero => rfl
  | succ u =>
    simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

/-- The anchor of the sweep of the variable `v` in the assignment, counted from the first
sweep. -/
def assignOff (v : Nat) : Fp :=
  ⟨150 * v + 55 * (v * (v - 1)), 24 * v + 12 * (v * (v - 1)), 36 * v + 12 * (v * (v - 1))⟩

section segs

variable {k : Nat} (m : Mode) (q : NumExpr k)

/-- The anchor of the sweep of the variable `v` in the assignment, as expressions. -/
def assignSum (v : NumExpr k) : Anc k :=
  ⟨.add (.mul (.const 150) v) (.mul (.const 55) (.mul v (.pred v))),
    .add (.mul (.const 24) v) (.mul (.const 12) (.mul v (.pred v))),
    .add (.mul (.const 36) v) (.mul (.const 12) (.mul v (.pred v)))⟩

theorem assignSum_ev (v : NumExpr k) (env : Env k) :
    (assignSum v).ev env = assignOff (v.eval env) := rfl

/-- The segment of the assignment: for every variable, the sweep of an insertion at the left
end. -/
def assignS (W : NumExpr k) : Seg k :=
  Seg.loop W
    (sweepS m q.lift (stepS m q.lift (.add (revE W.lift (.var 0)) (.const 1)) .append)
      (revE W.lift (.var 0)) (.const 0) 0)
    (assignSum (revE W.lift (.var 0))) (assignSum W)

theorem assignS_ok (W : NumExpr k) (w : List Bool) (env : Env k) :
    (assignS m q W).Ok (m.ph (q.eval env)) (m.ch (q.eval env)) w env
      ((List.range (W.eval env)).flatMap (fun v => mops (macroProg (v + 1) (sweep v (ins 0)))))
      12 (12 * (W.eval env + 1)) := by
  have hv : ∀ j, j < W.eval env → (revE W.lift (.var 0) : NumExpr (k + 1)).eval
      (extend (W.eval env - 1 - j) env) = j := by
    intro j hj
    rw [revE_eval, NumExpr.eval_lift]
    show W.eval env - 1 - (W.eval env - 1 - j) = j
    omega
  have h := Seg.Ok.loop (ph := m.ph (q.eval env)) (ch := m.ch (q.eval env)) (w := w) (env := env)
    W (sweepS m q.lift (stepS m q.lift (.add (revE W.lift (.var 0)) (.const 1)) .append)
      (revE W.lift (.var 0)) (.const 0) 0)
    (assignSum (revE W.lift (.var 0))) (assignSum W)
    (fun v => mops (macroProg (v + 1) (sweep v (ins 0)))) (fun v => 12 * (v + 1)) assignOff
    (fun j hj => by
      have hfront := stepS_ok m q.lift (.add (revE W.lift (.var 0)) (.const 1)) .append w
        (extend (W.eval env - 1 - j) env) (j + 1)
        (by show (revE W.lift (.var 0) : NumExpr (k + 1)).eval _ + 1 = _; rw [hv j hj])
        rfl (by omega) (by show 1 ≤ j + 1 + 1; omega)
      have := sweepS_ok m q.lift _ (ins 0) (revE W.lift (.var 0)) (.const 0) w
        (extend (W.eval env - 1 - j) env) j (hv j hj) rfl
        (by rw [AStep.fits_iff]; show 0 + 0 ≤ j; omega) hfront
      rw [NumExpr.eval_lift] at this
      exact this)
    rfl
    (fun j hj => by
      rw [sweepS_fp, stepS_fp, hv j hj]
      have := tri j
      rw [Nat.add_sub_cancel] at this
      ext
      · simp only [assignOff, Fp.add_X, Fp.smul, fpRot, stepFp, fpApp, Nat.add_sub_cancel]
        show 150 * (j + 1) + 55 * ((j + 1) * j) = _
        rw [this]
        show _ = 150 * j + 55 * (j * (j - 1)) + ((j + 1) * 55 + (0 * 55 + (40 + (j + 1 - 0 - 0) * 55)))
        omega
      · simp only [assignOff, Fp.add_ℓ, Fp.smul, fpRot, stepFp, fpApp, Nat.add_sub_cancel]
        show 24 * (j + 1) + 12 * ((j + 1) * j) = _
        rw [this]
        show _ = 24 * j + 12 * (j * (j - 1)) + ((j + 1) * 12 + (0 * 12 + (0 + (j + 1 - 0 - 0) * 12)))
        omega
      · simp only [assignOff, Fp.add_r, Fp.smul, fpRot, stepFp, fpApp, Nat.add_sub_cancel]
        show 36 * (j + 1) + 12 * ((j + 1) * j) = _
        rw [this]
        show _ = 36 * j + 12 * (j * (j - 1)) + ((j + 1) * 12 + (0 * 12 + (12 + (j + 1 - 0 - 0) * 12)))
        omega)
    (fun j hj => by rw [assignSum_ev, hv j hj])
    (assignSum_ev W env)
  exact h.cast rfl rfl rfl

end segs

/-! ## The release -/

theorem tri2 (W j : Nat) (h : j < W) :
    (j + 1) * (2 * W - 1 - (j + 1)) = j * (2 * W - 1 - j) + 2 * (W - 1 - j) := by
  obtain ⟨d, rfl⟩ : ∃ d, W = j + 1 + d := ⟨W - 1 - j, by omega⟩
  rw [show 2 * (j + 1 + d) - 1 - (j + 1) = j + 2 * d by omega,
    show 2 * (j + 1 + d) - 1 - j = j + 1 + 2 * d by omega, show j + 1 + d - 1 - j = d by omega]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-- The footprint of the sweeps of the release of one variable, with `O` further letters. -/
theorem tfpN_release (O : Nat) : tfpN O 1 (tofA releaseQ) =
    ⟨10939 + 2090 * O, 2351 + 456 * O, 2339 + 456 * O⟩ := by
  ext <;>
    simp [tfpN, tofA, releaseQ, gNot, gNand, TStep.ofA, TStep.need, TStep.next, TStep.inst,
      AStep.front, stepFp, fpRot, fpApp, fpDup, fpRot2, fpMat, Fp.smul, Fp.add_X, Fp.add_ℓ,
      Fp.add_r, blockLen] <;> omega

/-- The anchor of the sweeps of the release of the variable `v`, counted from the first
sweep. -/
def releaseOff (W v : Nat) : Fp :=
  ⟨10939 * v + 1045 * (v * (2 * W - 1 - v)), 2351 * v + 228 * (v * (2 * W - 1 - v)),
    2339 * v + 228 * (v * (2 * W - 1 - v))⟩

theorem releaseOff_succ (W j : Nat) (h : j < W) :
    releaseOff W (j + 1) = releaseOff W j + tfpN (W - 1 - j) 1 (tofA releaseQ) := by
  rw [tfpN_release]
  have := tri2 W j h
  ext
  · show 10939 * (j + 1) + 1045 * ((j + 1) * (2 * W - 1 - (j + 1))) =
      10939 * j + 1045 * (j * (2 * W - 1 - j)) + (10939 + 2090 * (W - 1 - j))
    rw [this]
    omega
  · show 2351 * (j + 1) + 228 * ((j + 1) * (2 * W - 1 - (j + 1))) =
      2351 * j + 228 * (j * (2 * W - 1 - j)) + (2351 + 456 * (W - 1 - j))
    rw [this]
    omega
  · show 2339 * (j + 1) + 228 * ((j + 1) * (2 * W - 1 - (j + 1))) =
      2339 * j + 228 * (j * (2 * W - 1 - j)) + (2339 + 456 * (W - 1 - j))
    rw [this]
    omega

section segs2

variable {k : Nat} (m : Mode) (q : NumExpr k)

/-- The anchor of the sweeps of the release of the variable `v`, as expressions. -/
def releaseSum (W v : NumExpr k) : Anc k :=
  ⟨.add (.mul (.const 10939) v)
      (.mul (.const 1045) (.mul v (.sub (.sub (.mul (.const 2) W) (.const 1)) v))),
    .add (.mul (.const 2351) v)
      (.mul (.const 228) (.mul v (.sub (.sub (.mul (.const 2) W) (.const 1)) v))),
    .add (.mul (.const 2339) v)
      (.mul (.const 228) (.mul v (.sub (.sub (.mul (.const 2) W) (.const 1)) v)))⟩

theorem releaseSum_ev (W v : NumExpr k) (env : Env k) :
    (releaseSum W v).ev env = releaseOff (W.eval env) (v.eval env) := rfl

/-- The segment of the release: for every variable, the sweeps that delete the letter at the
left end. -/
def releaseS (W : NumExpr k) : Seg k :=
  Seg.loop W (tsweepsS m q.lift (.var 0) (.const 0) (.const 0) (.const 0) 1 (tofA releaseQ))
    (releaseSum W.lift (revE W.lift (.var 0))) (releaseSum W W)

theorem releaseS_ok (W : NumExpr k) (w : List Bool) (env : Env k) :
    (releaseS m q W).Ok (m.ph (q.eval env)) (m.ch (q.eval env)) w env
      ((List.range (W.eval env)).flatMap
        (fun v => mops (macroProg (W.eval env - v + 1) (sweeps (W.eval env - v) releaseQ))))
      (12 * (W.eval env + 1)) 12 := by
  have hv : ∀ j, j < W.eval env → (revE W.lift (.var 0) : NumExpr (k + 1)).eval
      (extend (W.eval env - 1 - j) env) = j := by
    intro j hj
    rw [revE_eval, NumExpr.eval_lift]
    show W.eval env - 1 - (W.eval env - 1 - j) = j
    omega
  have ho : ∀ i : Nat, (NumExpr.var 0 : NumExpr (k + 1)).eval (extend i env) = i := fun _ => rfl
  have hfitR : ∀ bits : Bool × Bool, afits (tinst bits (tofA releaseQ)) 1 = true := by
    intro bits
    rw [tinst_tofA]
    exact releaseQ_fits
  have h := Seg.Ok.loop (ph := m.ph (q.eval env)) (ch := m.ch (q.eval env)) (w := w) (env := env)
    W (tsweepsS m q.lift (.var 0) (.const 0) (.const 0) (.const 0) 1 (tofA releaseQ))
    (releaseSum W.lift (revE W.lift (.var 0))) (releaseSum W W)
    (fun v => mops (macroProg (W.eval env - v + 1) (sweeps (W.eval env - v) releaseQ)))
    (fun v => 12 * (W.eval env - v + 1)) (releaseOff (W.eval env))
    (fun j hj => by
      have := tsweepsS_ok m q.lift (.var 0) (.const 0) (.const 0) (.const 0) w
        (extend (W.eval env - 1 - j) env) _ rfl (Nat.zero_le _) (tofA releaseQ) 1 (hfitR _)
      rw [NumExpr.eval_lift, ho, tinst_tofA, releaseQ_alen] at this
      refine this.cast ?_ ?_ ?_
      · show mops (macroProg (W.eval env - 1 - j + 1 + 1)
          (sweeps (W.eval env - 1 - j + 1) (ashift 0 releaseQ))) = _
        rw [ashift_zero, show W.eval env - 1 - j + 1 = W.eval env - j by omega]
      · omega
      · omega)
    (by show (⟨_, _, _⟩ : Fp) = _; simp)
    (fun j hj => by
      rw [tsweepsS_fp m q.lift (.var 0) (.const 0) (.const 0) (.const 0) _ (Nat.zero_le _)
        (tofA releaseQ) 1 (hfitR _), ho]
      exact releaseOff_succ _ j hj)
    (fun j hj => by rw [releaseSum_ev, NumExpr.eval_lift, hv j hj])
    (releaseSum_ev W W env)
  refine h.cast rfl ?_ ?_
  · omega
  · show 12 * (W.eval env - W.eval env + 1) = 12
    omega

/-! ## The clauses -/

/-- The segment of the block of the variable `v`; the two bits of the occurrence table are
read from the input at the positions `pb` and `nb`. -/
def blockS (W v pb nb : NumExpr k) : Seg k := tsweepsS m q (.sub W (.const 1)) v pb nb 2 blockT

theorem blockS_ok (W v pb nb : NumExpr k) (w : List Bool) (env : Env k) (bits : Bool × Bool)
    (hbits : bits = ((w[pb.eval env]?).getD false, (w[nb.eval env]?).getD false))
    (hv : v.eval env < W.eval env) :
    (blockS m q W v pb nb).Ok (m.ph (q.eval env)) (m.ch (q.eval env)) w env
      (mops (macroProg (W.eval env + 2) (sweeps (W.eval env + 1) (blockQ (v.eval env) bits))))
      (12 * (W.eval env + 2)) (12 * (W.eval env + 2)) := by
  have h := tsweepsS_ok m q (.sub W (.const 1)) v pb nb w env bits hbits
    (by show v.eval env ≤ W.eval env - 1; omega) blockT 2 (blockT_fits bits)
  rw [blockT_alen] at h
  have e : (NumExpr.sub W (.const 1)).eval env = W.eval env - 1 := rfl
  rw [e] at h
  refine h.cast ?_ ?_ ?_
  · rw [show W.eval env - 1 + 2 + 1 = W.eval env + 2 by omega,
      show W.eval env - 1 + 2 = W.eval env + 1 by omega]
    rfl
  · omega
  · omega

/-- The footprint of a block. -/
def blockFpN (W : Nat) : Fp := tfpN (W - 1) 2 blockT

theorem blockS_fp (W v pb nb : NumExpr k) (env : Env k) (hv : v.eval env < W.eval env) :
    (blockS m q W v pb nb).fp.ev env = blockFpN (W.eval env) :=
  tsweepsS_fp m q (.sub W (.const 1)) v pb nb env (by show v.eval env ≤ W.eval env - 1; omega)
    blockT 2 (blockT_fits (false, false))

/-- The segment of a clause: the head, the blocks of the variables, and the tail. -/
def clauseS (A Mx R W j : NumExpr k) : Seg k :=
  (tsweepsS m q W (.const 0) (.const 0) (.const 0) 0 (tofA headQ)).seq
    ((Seg.rep W (blockS m q.lift W.lift (revE W.lift (.var 0))
        (posE A.lift Mx.lift R.lift W.lift j.lift (revE W.lift (.var 0)) 1)
        (posE A.lift Mx.lift R.lift W.lift j.lift (revE W.lift (.var 0)) 0))
      (blockS m q W (.const 0) (.const 0) (.const 0)).fp).seq
      (tsweepsS m q W W (.const 0) (.const 0) 1 (tofA tailQ)))

/-- The footprint of a clause. -/
def clauseFpN (W : Nat) : Fp :=
  tfpN W 0 (tofA headQ) + (Fp.smul W (blockFpN W) + tfpN W 1 (tofA tailQ))

theorem clauseS_fp (A Mx R W j : NumExpr k) (env : Env k) (hW : 1 ≤ W.eval env) :
    (clauseS m q A Mx R W j).fp.ev env = clauseFpN (W.eval env) := by
  show (tsweepsS m q W (.const 0) (.const 0) (.const 0) 0 (tofA headQ)).fp.ev env +
    (Fp.smul (W.eval env) ((blockS m q W (.const 0) (.const 0) (.const 0)).fp.ev env) +
      (tsweepsS m q W W (.const 0) (.const 0) 1 (tofA tailQ)).fp.ev env) = _
  rw [tsweepsS_fp m q W (.const 0) (.const 0) (.const 0) env (Nat.zero_le _) (tofA headQ) 0
      (by rw [tinst_tofA]; exact headQ_fits),
    blockS_fp m q W (.const 0) (.const 0) (.const 0) env (by show 0 < W.eval env; omega),
    tsweepsS_fp m q W W (.const 0) (.const 0) env (Nat.le_refl _) (tofA tailQ) 1
      (by rw [tinst_tofA]; exact tailQ_fits)]
  rfl

theorem clauseS_ok (A Mx R W j : NumExpr k) (w : List Bool) (env : Env k)
    (hW : 1 ≤ W.eval env) :
    (clauseS m q A Mx R W j).Ok (m.ph (q.eval env)) (m.ch (q.eval env)) w env
      (mops (macroProg (W.eval env + 1) (clauseSteps (W.eval env)
        (bitsW w (A.eval env) (Mx.eval env) (R.eval env) (W.eval env) (j.eval env)))))
      (12 * (W.eval env + 1)) (12 * (W.eval env + 1)) := by
  have e0 : (NumExpr.const 0 : NumExpr k).eval env = 0 := rfl
  -- the head
  have hhead := tsweepsS_ok m q W (.const 0) (.const 0) (.const 0) w env _ rfl (Nat.zero_le _)
    (tofA headQ) 0 (by rw [tinst_tofA]; exact headQ_fits)
  rw [tinst_tofA, headQ_alen, e0, ashift_zero] at hhead
  -- the blocks
  have hvE : ∀ v, v < W.eval env → (revE W.lift (.var 0) : NumExpr (k + 1)).eval
      (extend (W.eval env - 1 - v) env) = v := by
    intro v hv
    rw [revE_eval, NumExpr.eval_lift]
    show W.eval env - 1 - (W.eval env - 1 - v) = v
    omega
  have hblocks := Seg.Ok.rep (ph := m.ph (q.eval env)) (ch := m.ch (q.eval env)) (w := w)
    (env := env) W (blockS m q.lift W.lift (revE W.lift (.var 0))
        (posE A.lift Mx.lift R.lift W.lift j.lift (revE W.lift (.var 0)) 1)
        (posE A.lift Mx.lift R.lift W.lift j.lift (revE W.lift (.var 0)) 0))
    (blockS m q W (.const 0) (.const 0) (.const 0)).fp
    (fun v => mops (macroProg (W.eval env + 2) (sweeps (W.eval env + 1) (blockQ v
      (bitsW w (A.eval env) (Mx.eval env) (R.eval env) (W.eval env) (j.eval env) v)))))
    (fun _ => 12 * (W.eval env + 2))
    (fun v hv => by
      have := blockS_ok m q.lift W.lift (revE W.lift (.var 0))
        (posE A.lift Mx.lift R.lift W.lift j.lift (revE W.lift (.var 0)) 1)
        (posE A.lift Mx.lift R.lift W.lift j.lift (revE W.lift (.var 0)) 0) w
        (extend (W.eval env - 1 - v) env) _ rfl
        (by rw [hvE v hv, NumExpr.eval_lift]; exact hv)
      simp only [posE_eval, NumExpr.eval_lift, hvE v hv] at this
      exact this)
    (fun v hv => by
      rw [blockS_fp _ _ _ _ _ _ _ (by rw [hvE v hv, NumExpr.eval_lift]; exact hv),
        blockS_fp _ _ _ _ _ _ _ (by show 0 < W.eval env; omega), NumExpr.eval_lift])
  -- the tail
  have htail := tsweepsS_ok m q W W (.const 0) (.const 0) w env _ rfl (Nat.le_refl _)
    (tofA tailQ) 1 (by rw [tinst_tofA]; exact tailQ_fits)
  rw [tinst_tofA, tailQ_alen] at htail
  refine ((hhead.cast rfl (by omega : 12 * (W.eval env + 0 + 1) = 12 * (W.eval env + 1))
    (by omega : 12 * (W.eval env + 1 + 1) = 12 * (W.eval env + 2))).seq (hblocks.seq
      (htail.cast rfl (by omega : 12 * (W.eval env + 1 + 1) = 12 * (W.eval env + 2))
        (by omega : 12 * (W.eval env + 0 + 1) = 12 * (W.eval env + 1))))).cast ?_ rfl rfl
  have hh := afits_add headQ 0 (W.eval env) headQ_fits
  rw [Nat.zero_add, headQ_alen] at hh
  have hA : plen (W.eval env + 1) (sweeps (W.eval env) headQ) = W.eval env + 2 := by
    have := (sweeps_facts headQ (W.eval env) hh.1).2.2
    rw [hh.2] at this
    omega
  have hB := macroProg_flatMap_range (fun v => sweeps (W.eval env + 1) (blockQ v
      (bitsW w (A.eval env) (Mx.eval env) (R.eval env) (W.eval env) (j.eval env) v)))
    (fun _ => W.eval env + 2) (W.eval env)
    (fun v hv => by
      have h := afits_blockQ (W.eval env) v
        (bitsW w (A.eval env) (Mx.eval env) (R.eval env) (W.eval env) (j.eval env) v) hv
      have := (sweeps_facts _ _ h.1).2.2
      rw [h.2] at this
      exact this)
  unfold clauseSteps
  rw [macroProg_append, hA, macroProg_append, hB.1, hB.2, mops_append, mops_append, mops_flatMap]
  rfl

/-! ## The whole program -/

/-- The segment of the board of the swept program of the occurrence table that is read from
the input. -/
def tableS (A Mx R W : NumExpr k) : Seg k :=
  (gS m q (plainOps startOps) fpStart).seq
    ((assignS m q W).seq
      ((Seg.rep Mx (clauseS m q.lift A.lift Mx.lift R.lift W.lift (revE Mx.lift (.var 0)))
          (clauseS m q A Mx R W (.const 0)).fp).seq
        ((releaseS m q W).seq (gS m q (closeOps (plainOps endOps)) fpEnd))))

theorem closeOps_progOps (M : List MStep) :
    closeOps (plainOps (progOps M)) =
      plainOps startOps ++ (mops M ++ closeOps (plainOps endOps)) := by
  simp [closeOps, plainOps, progOps, mops, List.append_assoc]

/-- **The segment of the table is correct** for the operations of the board of the swept
program of the table. -/
theorem tableS_ok (A Mx R W : NumExpr k) (w : List Bool) (env : Env k) (hW : 1 ≤ W.eval env) :
    (tableS m q A Mx R W).Ok (m.ph (q.eval env)) (m.ch (q.eval env)) w env
      (closeOps (plainOps (progOps (macroProg 1 (tableP (Mx.eval env) (W.eval env)
        (bitsW w (A.eval env) (Mx.eval env) (R.eval env) (W.eval env)))))))
      1 0 := by
  have hjE : ∀ j, j < Mx.eval env → (revE Mx.lift (.var 0) : NumExpr (k + 1)).eval
      (extend (Mx.eval env - 1 - j) env) = j := by
    intro j hj
    rw [revE_eval, NumExpr.eval_lift]
    show Mx.eval env - 1 - (Mx.eval env - 1 - j) = j
    omega
  have hclauses := Seg.Ok.rep (ph := m.ph (q.eval env)) (ch := m.ch (q.eval env)) (w := w)
    (env := env) Mx (clauseS m q.lift A.lift Mx.lift R.lift W.lift (revE Mx.lift (.var 0)))
    (clauseS m q A Mx R W (.const 0)).fp
    (fun j => mops (macroProg (W.eval env + 1) (clauseSteps (W.eval env)
      (bitsW w (A.eval env) (Mx.eval env) (R.eval env) (W.eval env) j))))
    (fun _ => 12 * (W.eval env + 1))
    (fun j hj => by
      have := clauseS_ok m q.lift A.lift Mx.lift R.lift W.lift (revE Mx.lift (.var 0)) w
        (extend (Mx.eval env - 1 - j) env) (by rw [NumExpr.eval_lift]; exact hW)
      simp only [NumExpr.eval_lift, hjE j hj] at this
      exact this)
    (fun j hj => by
      rw [clauseS_fp _ _ _ _ _ _ _ _ (by rw [NumExpr.eval_lift]; exact hW),
        clauseS_fp _ _ _ _ _ _ _ _ hW, NumExpr.eval_lift])
  refine ((startS_ok m q w env).seq ((assignS_ok m q W w env).seq (hclauses.seq
    ((releaseS_ok m q W w env).seq (endS_ok m q w env))))).cast ?_ rfl rfl
  rw [closeOps_progOps]
  congr 1
  rw [← List.append_assoc, ← List.append_assoc]
  congr 1
  -- the three parts of the program
  have hA : macroProg 1 ((List.range (W.eval env)).flatMap (fun v => sweep v (ins 0))) =
        (List.range (W.eval env)).flatMap (fun v => macroProg (v + 1) (sweep v (ins 0))) ∧
      plen 1 ((List.range (W.eval env)).flatMap (fun v => sweep v (ins 0))) = W.eval env + 1 :=
    macroProg_flatMap_range (fun v => sweep v (ins 0)) (fun v => v + 1) (W.eval env)
      (fun v _ => by rw [plen_sweep]; rfl)
  have hC := macroProg_flatMap_range (fun j => clauseSteps (W.eval env)
      (bitsW w (A.eval env) (Mx.eval env) (R.eval env) (W.eval env) j))
    (fun _ => W.eval env + 1) (Mx.eval env)
    (fun j _ => by
      have h := afits_clauseQ (W.eval env)
        (bitsW w (A.eval env) (Mx.eval env) (R.eval env) (W.eval env) j)
      have := (sweeps_facts _ _ h.1).2.2
      rw [h.2, sweeps_clauseQ] at this
      exact this)
  have hR : macroProg (W.eval env + 1)
        ((List.range (W.eval env)).flatMap (fun v => sweeps (W.eval env - v) releaseQ)) =
      (List.range (W.eval env)).flatMap
        (fun v => macroProg (W.eval env - v + 1) (sweeps (W.eval env - v) releaseQ)) :=
    (macroProg_flatMap_range (fun v => sweeps (W.eval env - v) releaseQ)
      (fun v => W.eval env - v + 1) (W.eval env)
      (fun v hv => by
        have h := afits_add releaseQ 1 (W.eval env - v - 1) releaseQ_fits
        rw [releaseQ_alen, show 1 + (W.eval env - v - 1) = W.eval env - v by omega] at h
        have := (sweeps_facts _ _ h.1).2.2
        rw [h.2] at this
        show plen (W.eval env - v + 1) (sweeps (W.eval env - v) releaseQ) =
          W.eval env - (v + 1) + 1
        omega)).1
  unfold tableP
  rw [macroProg_append, hA.1, hA.2, macroProg_append, hC.1, hC.2, hR, mops_append, mops_append,
    mops_flatMap, mops_flatMap, mops_flatMap, List.append_assoc]

end segs2

end Tiling
