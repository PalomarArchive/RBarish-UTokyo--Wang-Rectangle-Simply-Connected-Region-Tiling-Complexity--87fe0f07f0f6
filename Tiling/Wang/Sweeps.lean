module

public import Tiling.Wang.Seg
import Lean.Elab.Tactic.Omega

/-!
# Segments for the sweeps of a program

The scanning emitter of the board of a swept program is put together from the segments of the
gadgets: blocks of rotations, the gadgets of the step at the left end, the sweep of an
addressed step, and the sweeps of a template whose deleting steps may read their bit from the
input. Every segment is correct for the operations of the corresponding part of the program
on blocks, and its footprint does not depend on the addresses or on the bits.
-/

@[expose] public section

namespace Tiling

open Complexity Complexity.SAT Complexity.StackTableauEmitter Complexity.Planar.Emit

/-! ## The operations of a program on blocks -/

/-- The plain operations of the gadgets of a program on blocks. -/
def mops (M : List MStep) : List GOp := plainOps (bodyOps M)

theorem mops_nil : mops [] = [] := rfl

theorem mops_cons (σ : MStep) (M : List MStep) : mops (σ :: M) = plainOps σ.ops ++ mops M := by
  unfold mops
  rw [bodyOps_cons, plainOps_append]

theorem mops_append (M M' : List MStep) : mops (M ++ M') = mops M ++ mops M' := by
  induction M with
  | nil => rfl
  | cons σ M ih => rw [List.cons_append, mops_cons, mops_cons, ih, List.append_assoc]

theorem mops_singleton (σ : MStep) : mops [σ] = plainOps σ.ops := by
  rw [mops_cons, mops_nil, List.append_nil]

theorem mops_replicate_rot (n : Nat) :
    mops (List.replicate n .rot) = (List.range n).flatMap (fun _ => plainOps gRot) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', mops_append, ih, mops_singleton, List.range_succ,
      List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl

/-! ## Programs on blocks of sweeps -/

theorem macroProg_append (P P' : List Step) : ∀ L,
    macroProg L (P ++ P') = macroProg L P ++ macroProg (plen L P) P' := by
  induction P with
  | nil => intro L; rfl
  | cons σ P ih => intro L; simp only [List.cons_append, macroProg, plen, ih, List.append_assoc]

theorem plen_append (P P' : List Step) : ∀ L, plen L (P ++ P') = plen (plen L P) P' := by
  induction P with
  | nil => intro L; rfl
  | cons σ P ih => intro L; simp only [List.cons_append, plen, ih]

theorem pfits_append (P P' : List Step) : ∀ L,
    pfits L (P ++ P') = (pfits L P && pfits (plen L P) P') := by
  induction P with
  | nil => intro L; simp [pfits, plen]
  | cons σ P ih => intro L; simp only [List.cons_append, pfits, plen, ih, Bool.and_assoc]

theorem ppos_append (P P' : List Step) : ∀ L,
    ppos L (P ++ P') = (ppos L P && ppos (plen L P) P') := by
  induction P with
  | nil => intro L; simp [ppos, plen]
  | cons σ P ih => intro L; simp only [List.cons_append, ppos, plen, ih, Bool.and_assoc]

theorem macroProg_rotations (c L : Nat) :
    macroProg L (List.replicate c .rotate) = List.replicate c .rot := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [List.replicate_succ, List.replicate_succ]
    show [MStep.rot] ++ macroProg L (List.replicate c .rotate) = _
    rw [ih]
    rfl

theorem plen_rotations (c L : Nat) : plen L (List.replicate c .rotate) = L := by
  induction c with
  | zero => rfl
  | succ c ih => rw [List.replicate_succ]; exact ih

theorem pfits_rotations (c L : Nat) (hL : 1 ≤ L) :
    pfits L (List.replicate c .rotate) = true := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [List.replicate_succ]
    simp only [pfits, Step.sfits, Step.slen, Bool.and_eq_true]
    exact ⟨decide_eq_true hL, ih⟩

theorem ppos_rotations (c L : Nat) (hL : 1 ≤ L) :
    ppos L (List.replicate c .rotate) = true := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [List.replicate_succ]
    simp only [ppos, Step.slen, Bool.and_eq_true]
    exact ⟨decide_eq_true hL, ih⟩

theorem AStep.shift_front (j : Nat) (σ : AStep) : (σ.shift j).front = σ.front := by
  cases σ <;> rfl

theorem front_slen (σ : AStep) (N : Nat) (h : σ.fits N = true) :
    σ.front.slen (N + 1) = σ.next N + 1 := by
  rw [AStep.fits_iff] at h
  cases σ with
  | ins i => rfl
  | dup i => rfl
  | del i long b =>
    cases long <;>
      simp only [AStep.front, Step.slen, AStep.next, AStep.need, AStep.addr, blockLen,
        Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;> omega

theorem front_sfits (σ : AStep) (N : Nat) (h : σ.fits N = true) :
    σ.front.sfits (N + 1) = true := by
  rw [AStep.fits_iff] at h
  cases σ with
  | ins i => rfl
  | dup i => simp [AStep.front, Step.sfits]
  | del i long b =>
    cases long <;>
      simp only [AStep.front, Step.sfits, AStep.need, AStep.addr, blockLen,
        Bool.false_eq_true, ite_false, ite_true, decide_eq_true_eq] at h ⊢ <;> omega

theorem macroProg_sweep (N : Nat) (σ : AStep) : macroProg (N + 1) (sweep N σ) =
    List.replicate (N + 1) .rot ++ (List.replicate σ.addr .rot ++
      (macroStep (N + 1) σ.front ++ List.replicate (N + 1 - σ.addr - σ.need) .rot)) := by
  unfold sweep
  rw [macroProg_append, macroProg_rotations, plen_rotations, macroProg_append,
    macroProg_rotations, plen_rotations]
  show _ ++ (_ ++ (macroStep (N + 1) σ.front ++ macroProg _ _)) = _
  rw [macroProg_rotations]

theorem plen_sweep (N : Nat) (σ : AStep) : plen (N + 1) (sweep N σ) = σ.front.slen (N + 1) := by
  unfold sweep
  rw [plen_append, plen_rotations, plen_append, plen_rotations]
  show plen (σ.front.slen (N + 1)) _ = _
  rw [plen_rotations]

theorem pfits_sweep (N : Nat) (σ : AStep) (h : σ.fits N = true) :
    pfits (N + 1) (sweep N σ) = true := by
  unfold sweep
  rw [pfits_append, pfits_rotations _ _ (by omega), plen_rotations, pfits_append,
    pfits_rotations _ _ (by omega), plen_rotations]
  simp only [pfits, Bool.true_and, Bool.and_eq_true]
  exact ⟨front_sfits σ N h, pfits_rotations _ _ (by rw [front_slen σ N h]; omega)⟩

theorem ppos_sweep (N : Nat) (σ : AStep) (h : σ.fits N = true) :
    ppos (N + 1) (sweep N σ) = true := by
  unfold sweep
  rw [ppos_append, ppos_rotations _ _ (by omega), plen_rotations, ppos_append,
    ppos_rotations _ _ (by omega), plen_rotations]
  simp only [ppos, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by rw [front_slen σ N h]; omega, ppos_rotations _ _ (by rw [front_slen σ N h]; omega)⟩

/-- **The sweeps of an addressed program can be carried out** on strings with a spare bit,
and they never reach the empty string. -/
theorem sweeps_facts : ∀ (Q : List AStep) (N : Nat), afits Q N = true →
    pfits (N + 1) (sweeps N Q) = true ∧ ppos (N + 1) (sweeps N Q) = true ∧
      plen (N + 1) (sweeps N Q) = alen Q N + 1 := by
  intro Q
  induction Q with
  | nil => intro N _; exact ⟨rfl, rfl, rfl⟩
  | cons σ Q ih =>
    intro N h
    simp only [afits, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := ih (σ.next N) h.2
    simp only [sweeps, alen]
    rw [pfits_append, ppos_append, plen_append, plen_sweep, front_slen σ N h.1,
      pfits_sweep N σ h.1, ppos_sweep N σ h.1, h1, h2, h3]
    exact ⟨rfl, rfl, rfl⟩

/-! ## The segments of the gadgets -/

theorem gwidth_start : gwidth (plainOps startOps) = 41 := by decide +kernel
theorem gwidth_gApp : gwidth (plainOps gApp) = 40 := by decide +kernel
theorem gwidth_gRot : gwidth (plainOps gRot) = 55 := by decide +kernel
theorem gwidth_gDup : gwidth (plainOps gDup) = 94 := by decide +kernel
theorem gwidth_gRotPair : gwidth (plainOps gRotPair) = 108 := by decide +kernel
theorem gwidth_gMatch_two : ∀ b : Bool, gwidth (plainOps (gMatch false b)) = 29 := by
  decide +kernel
theorem gwidth_gMatch_three : ∀ b : Bool, gwidth (plainOps (gMatch true b)) = 48 := by
  decide +kernel
theorem gwidth_end : gwidth (closeOps (plainOps endOps)) = 71 := by decide +kernel

/-- The footprint of a rotation. -/
def fpRot : Fp := ⟨55, 12, 12⟩
/-- The footprint of the appending gadget. -/
def fpApp : Fp := ⟨40, 0, 12⟩
/-- The footprint of the duplicating gadget. -/
def fpDup : Fp := ⟨94, 12, 17⟩
/-- The footprint of the gadgets that take a pair apart. -/
def fpRot2 : Fp := ⟨108, 17, 24⟩
/-- The footprint of a match gadget. -/
def fpMat (long : Bool) : Fp := if long then ⟨48, 36, 0⟩ else ⟨29, 24, 0⟩
/-- The footprint of the start. -/
def fpStart : Fp := ⟨41, 1, 12⟩
/-- The footprint of the end. -/
def fpEnd : Fp := ⟨71, 25, 13⟩

section segs

variable {k : Nat} (m : Mode) (q : NumExpr k)

/-- The segment of a gadget for the cell or mark with the code `q`. -/
def gS (G : List GOp) (d : Fp) : Seg k := Seg.gadget (partP m q) (capP m q) G d

theorem gS_ok (w : List Bool) (env : Env k) (G : List GOp) (mm a c : Nat)
    (hbase : gfitb G 1 (1 + mm) = true) (ha : gnlo G 1 = 1 + a) (hc : gnhi G (1 + mm) = 1 + c)
    (d : Fp) (hd : d = ⟨gwidth G, a, c - mm⟩) (L L' : Nat) (hL : mm ≤ L)
    (hL' : L' + a = L + (c - mm)) (hmc : mm ≤ c) (hac : a ≤ c) :
    (gS m q G d).Ok (m.ph (q.eval env)) (m.ch (q.eval env)) w env G L L' := by
  subst hd
  have h := Seg.Ok.gadget (partP m q) (capP m q) (m.ph (q.eval env)) (m.ch (q.eval env)) w env
    (fun T lo hi α β => partP_emit m q T lo hi α β w env)
    (fun T Y b => capP_emit m q T Y b w env)
    (fun T a α β => m.ph_empty _ T a α β) G mm a c hbase ha hc hmc hac L hL
  have e : L + (c - mm) - a = L' := by omega
  rw [e] at h
  exact h

theorem rotS_ok (w : List Bool) (env : Env k) (L : Nat) (hL : 12 ≤ L) :
    (gS m q (plainOps gRot) fpRot).Ok (m.ph (q.eval env)) (m.ch (q.eval env)) w env
      (plainOps gRot) L L :=
  gS_ok m q w env _ 12 12 24 gRot_base.1 gRot_base.2.1 gRot_base.2.2 fpRot
    (by rw [gwidth_gRot]; rfl) L L hL (by omega) (by omega) (by omega)

theorem appS_ok (w : List Bool) (env : Env k) (L : Nat) (hL : 1 ≤ L) :
    (gS m q (plainOps gApp) fpApp).Ok (m.ph (q.eval env)) (m.ch (q.eval env)) w env
      (plainOps gApp) L (L + 12) :=
  gS_ok m q w env _ 1 0 13 gApp_base.1 gApp_base.2.1 gApp_base.2.2 fpApp
    (by rw [gwidth_gApp]; rfl) L (L + 12) hL (by omega) (by omega) (by omega)

theorem dupS_ok (w : List Bool) (env : Env k) (L : Nat) (hL : 12 ≤ L) :
    (gS m q (plainOps gDup) fpDup).Ok (m.ph (q.eval env)) (m.ch (q.eval env)) w env
      (plainOps gDup) L (L + 5) :=
  gS_ok m q w env _ 12 12 29 gDup_base.1 gDup_base.2.1 gDup_base.2.2 fpDup
    (by rw [gwidth_gDup]; rfl) L (L + 5) hL (by omega) (by omega) (by omega)

theorem rot2S_ok (w : List Bool) (env : Env k) (L : Nat) (hL : 17 ≤ L) :
    (gS m q (plainOps gRotPair) fpRot2).Ok (m.ph (q.eval env)) (m.ch (q.eval env)) w env
      (plainOps gRotPair) L (L + 7) :=
  gS_ok m q w env _ 17 17 41 gRotPair_base.1 gRotPair_base.2.1 gRotPair_base.2.2 fpRot2
    (by rw [gwidth_gRotPair]; rfl) L (L + 7) hL (by omega) (by omega) (by omega)

theorem matS_ok (long b : Bool) (w : List Bool) (env : Env k) (L L' : Nat)
    (hL : (if long then 37 else 25) ≤ L) (hL' : L' + (if long then 36 else 24) = L) :
    (gS m q (plainOps (gMatch long b)) (fpMat long)).Ok (m.ph (q.eval env)) (m.ch (q.eval env))
      w env (plainOps (gMatch long b)) L L' := by
  cases long with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hL hL'
    exact gS_ok m q w env _ 25 24 25 (gMatch_two_base b).1 (gMatch_two_base b).2.1
      (gMatch_two_base b).2.2 (fpMat false) (by rw [gwidth_gMatch_two]; rfl) L L' hL (by omega)
      (by omega) (by omega)
  | true =>
    simp only [ite_true] at hL hL'
    exact gS_ok m q w env _ 37 36 37 (gMatch_three_base b).1 (gMatch_three_base b).2.1
      (gMatch_three_base b).2.2 (fpMat true) (by rw [gwidth_gMatch_three]; rfl) L L' hL
      (by omega) (by omega) (by omega)

theorem startS_ok (w : List Bool) (env : Env k) :
    (gS m q (plainOps startOps) fpStart).Ok (m.ph (q.eval env)) (m.ch (q.eval env)) w env
      (plainOps startOps) 1 12 :=
  gS_ok m q w env _ 1 1 13 start_base.1 start_base.2.1 start_base.2.2 fpStart
    (by rw [gwidth_start]; rfl) 1 12 (by omega) (by omega) (by omega) (by omega)

theorem endS_ok (w : List Bool) (env : Env k) :
    (gS m q (closeOps (plainOps endOps)) fpEnd).Ok (m.ph (q.eval env)) (m.ch (q.eval env)) w env
      (closeOps (plainOps endOps)) 12 0 :=
  gS_ok m q w env _ 12 25 25 end_base.1 end_base.2.1 end_base.2.2 fpEnd
    (by rw [gwidth_end]; rfl) 12 0 (by omega) (by omega) (by omega) (by omega)

/-- The empty segment. -/
def Seg.nil : Seg k := ⟨fun _ => .skip, Anc.const ⟨0, 0, 0⟩⟩

theorem Seg.Ok.nil (ph : Nat → Nat → Nat → Bool → Bool → Nat) (ch : Nat → Nat → Bool → Nat)
    (w : List Bool) (env : Env k) (L : Nat) : (Seg.nil : Seg k).Ok ph ch w env [] L L :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, by show L + 0 = 0 + L; omega⟩

theorem Seg.Ok.cast {ph : Nat → Nat → Nat → Bool → Bool → Nat} {ch : Nat → Nat → Bool → Nat}
    {w : List Bool} {S : Seg k} {env : Env k} {G G' : List GOp} {L L' L₁ L₁' : Nat}
    (h : S.Ok ph ch w env G L L') (hG : G = G') (hL : L = L₁) (hL' : L' = L₁') :
    S.Ok ph ch w env G' L₁ L₁' := by
  subst hG hL hL'
  exact h

/-- A block of rotations. -/
def rotsS (n : NumExpr k) : Seg k :=
  Seg.rep n (gS m q.lift (plainOps gRot) fpRot) (Anc.const fpRot)

theorem rotsS_ok (n : NumExpr k) (w : List Bool) (env : Env k) (L : Nat) (hL : 12 ≤ L) :
    (rotsS m q n).Ok (m.ph (q.eval env)) (m.ch (q.eval env)) w env
      (mops (List.replicate (n.eval env) .rot)) L L := by
  have h := Seg.Ok.rep (ph := m.ph (q.eval env)) (ch := m.ch (q.eval env)) (w := w) (env := env) n
    (gS m q.lift (plainOps gRot) fpRot) (Anc.const fpRot) (fun _ => plainOps gRot) (fun _ => L)
    (fun j _ => by
      have := rotS_ok m q.lift w (extend (n.eval env - 1 - j) env) L hL
      rw [NumExpr.eval_lift] at this
      exact this)
    (fun j _ => rfl)
  rw [mops_replicate_rot]
  exact h

/-- The segment of the program on blocks of a step, on strings of `Le` letters. -/
def stepS (Le : NumExpr k) : Step → Seg k
  | .append => gS m q (plainOps gApp) fpApp
  | .rotate => gS m q (plainOps gRot) fpRot
  | .duplicate =>
      (gS m q (plainOps gDup) fpDup).seq ((rotsS m q (.pred Le)).seq
        ((gS m q (plainOps gRotPair) fpRot2).seq (rotsS m q (.add Le (.const 1)))))
  | .matchDelete long b => gS m q (plainOps (gMatch long b)) (fpMat long)

theorem stepS_ok (Le : NumExpr k) (σ : Step) (w : List Bool) (env : Env k) (L : Nat)
    (hLe : Le.eval env = L) (hfit : σ.sfits L = true) (hL : 1 ≤ L) (hL' : 1 ≤ σ.slen L) :
    (stepS m q Le σ).Ok (m.ph (q.eval env)) (m.ch (q.eval env)) w env (mops (macroStep L σ))
      (12 * L) (12 * σ.slen L) := by
  cases σ with
  | append =>
    exact (appS_ok m q w env (12 * L) (by omega)).cast (mops_singleton .app).symm rfl
      (by simp only [Step.slen]; omega)
  | rotate =>
    exact (rotS_ok m q w env (12 * L) (by omega)).cast (mops_singleton .rot).symm rfl rfl
  | duplicate =>
    have h1 := dupS_ok m q w env (12 * L) (by omega)
    have h2 := rotsS_ok m q (.pred Le) w env (12 * L + 5) (by omega)
    have h3 := rot2S_ok m q w env (12 * L + 5) (by omega)
    have h4 := rotsS_ok m q (.add Le (.const 1)) w env (12 * L + 5 + 7) (by omega)
    have e1 : (NumExpr.pred Le).eval env = L - 1 := by show Le.eval env - 1 = _; rw [hLe]
    have e2 : (NumExpr.add Le (.const 1)).eval env = L + 1 := by
      show Le.eval env + 1 = _; rw [hLe]
    rw [e1] at h2
    rw [e2] at h4
    refine (h1.seq (h2.seq (h3.seq h4))).cast ?_ rfl (by simp only [Step.slen]; omega)
    show _ = mops (.dup :: (List.replicate (L - 1) .rot ++ (.rot2 :: List.replicate (L + 1) .rot)))
    rw [mops_cons, mops_append, mops_cons]
    rfl
  | matchDelete long b =>
    refine (matS_ok m q long b w env (12 * L) (12 * (Step.matchDelete long b).slen L) ?_ ?_).cast
      (mops_singleton (.mat long b)).symm rfl rfl
    · cases long <;>
        simp only [Step.sfits, Step.slen, Bool.false_eq_true, ite_false, ite_true,
          decide_eq_true_eq] at hfit hL' ⊢ <;> omega
    · cases long <;>
        simp only [Step.sfits, Step.slen, Bool.false_eq_true, ite_false, ite_true,
          decide_eq_true_eq] at hfit hL' ⊢ <;> omega

/-- The footprint of the program on blocks of a step, on strings of `L` letters. -/
def stepFp (L : Nat) : Step → Fp
  | .append => fpApp
  | .rotate => fpRot
  | .duplicate => fpDup + (Fp.smul (L - 1) fpRot + (fpRot2 + Fp.smul (L + 1) fpRot))
  | .matchDelete long _ => fpMat long

theorem stepS_fp (Le : NumExpr k) (σ : Step) (env : Env k) :
    (stepS m q Le σ).fp.ev env = stepFp (Le.eval env) σ := by
  cases σ <;> rfl

/-- The segment of the step at the left end of a template step; a bit from the occurrence
table is read from the input at the position `pb` or `nb`. -/
def tfrontS (pb nb Le : NumExpr k) : TStep → Seg k
  | .ins _ => stepS m q Le .append
  | .dup _ => stepS m q Le .duplicate
  | .del _ long (.lit b) => stepS m q Le (.matchDelete long b)
  | .del _ long .pos =>
      Seg.bit pb (stepS m q Le (.matchDelete long false)) (stepS m q Le (.matchDelete long true))
  | .del _ long .neg =>
      Seg.bit nb (stepS m q Le (.matchDelete long false)) (stepS m q Le (.matchDelete long true))

theorem tfrontS_ok (pb nb Le : NumExpr k) (τ : TStep) (w : List Bool) (env : Env k)
    (bits : Bool × Bool)
    (hbits : bits = ((w[pb.eval env]?).getD false, (w[nb.eval env]?).getD false)) (L : Nat)
    (hLe : Le.eval env = L) (hfit : (τ.inst bits).front.sfits L = true) (hL : 1 ≤ L)
    (hL' : 1 ≤ (τ.inst bits).front.slen L) :
    (tfrontS m q pb nb Le τ).Ok (m.ph (q.eval env)) (m.ch (q.eval env)) w env
      (mops (macroStep L (τ.inst bits).front)) (12 * L) (12 * (τ.inst bits).front.slen L) := by
  cases τ with
  | ins i => exact stepS_ok m q Le .append w env L hLe hfit hL hL'
  | dup i => exact stepS_ok m q Le .duplicate w env L hLe hfit hL hL'
  | del i long p =>
    cases p with
    | lit b => exact stepS_ok m q Le (.matchDelete long b) w env L hLe hfit hL hL'
    | pos =>
      have h0 := stepS_ok m q Le (.matchDelete long false) w env L hLe hfit hL hL'
      have h1 := stepS_ok m q Le (.matchDelete long true) w env L hLe hfit hL hL'
      refine (Seg.Ok.bit pb h0 h1 rfl).cast ?_ rfl rfl
      rw [hbits]
      show _ = mops (macroStep L (.matchDelete long ((w[pb.eval env]?).getD false)))
      cases (w[pb.eval env]?).getD false <;> rfl
    | neg =>
      have h0 := stepS_ok m q Le (.matchDelete long false) w env L hLe hfit hL hL'
      have h1 := stepS_ok m q Le (.matchDelete long true) w env L hLe hfit hL hL'
      refine (Seg.Ok.bit nb h0 h1 rfl).cast ?_ rfl rfl
      rw [hbits]
      show _ = mops (macroStep L (.matchDelete long ((w[nb.eval env]?).getD false)))
      cases (w[nb.eval env]?).getD false <;> rfl

theorem tfrontS_fp (pb nb Le : NumExpr k) (τ : TStep) (env : Env k) (bits : Bool × Bool) :
    (tfrontS m q pb nb Le τ).fp.ev env = stepFp (Le.eval env) (τ.inst bits).front := by
  cases τ with
  | ins i => rfl
  | dup i => rfl
  | del i long p => cases p <;> rfl

/-- The segment of the sweep of a step with the left-end segment `front`, on strings of
length `n`, at the address `i`, needing `need` letters. -/
def sweepS (front : Seg k) (n i : NumExpr k) (need : Nat) : Seg k :=
  (rotsS m q (.add n (.const 1))).seq ((rotsS m q i).seq
    (front.seq (rotsS m q (.sub (.sub (.add n (.const 1)) i) (.const need)))))

theorem sweepS_ok (front : Seg k) (σ : AStep) (n i : NumExpr k) (w : List Bool) (env : Env k)
    (N : Nat) (hn : n.eval env = N) (hi : i.eval env = σ.addr) (_hfit : σ.fits N = true)
    (hfront : front.Ok (m.ph (q.eval env)) (m.ch (q.eval env)) w env
      (mops (macroStep (N + 1) σ.front)) (12 * (N + 1)) (12 * (σ.next N + 1))) :
    (sweepS m q front n i σ.need).Ok (m.ph (q.eval env)) (m.ch (q.eval env)) w env
      (mops (macroProg (N + 1) (sweep N σ))) (12 * (N + 1)) (12 * (σ.next N + 1)) := by
  have h1 := rotsS_ok m q (.add n (.const 1)) w env (12 * (N + 1)) (by omega)
  have h2 := rotsS_ok m q i w env (12 * (N + 1)) (by omega)
  have h4 := rotsS_ok m q (.sub (.sub (.add n (.const 1)) i) (.const σ.need)) w env
    (12 * (σ.next N + 1)) (by omega)
  have e1 : (NumExpr.add n (.const 1)).eval env = N + 1 := by show n.eval env + 1 = _; rw [hn]
  have e4 : (NumExpr.sub (.sub (.add n (.const 1)) i) (.const σ.need)).eval env =
      N + 1 - σ.addr - σ.need := by
    show n.eval env + 1 - i.eval env - σ.need = _
    rw [hn, hi]
  rw [e1] at h1
  rw [hi] at h2
  rw [e4] at h4
  refine (h1.seq (h2.seq (hfront.seq h4))).cast ?_ rfl rfl
  rw [macroProg_sweep, mops_append, mops_append, mops_append]

theorem sweepS_fp (front : Seg k) (n i : NumExpr k) (need : Nat) (env : Env k) :
    (sweepS m q front n i need).fp.ev env =
      Fp.smul (n.eval env + 1) fpRot + (Fp.smul (i.eval env) fpRot +
        (front.fp.ev env + Fp.smul (n.eval env + 1 - i.eval env - need) fpRot)) := rfl

/-- The segment of the sweeps of a template whose window starts with `ℓw` letters, with `o`
letters outside the window and the window at the address `b`. -/
def tsweepsS (o b pb nb : NumExpr k) : Nat → List TStep → Seg k
  | _, [] => Seg.nil
  | ℓw, τ :: T =>
      (sweepS m q (tfrontS m q pb nb (.add o (.const (ℓw + 1))) τ) (.add o (.const ℓw))
        (.add b (.const τ.addr)) τ.need).seq (tsweepsS o b pb nb (τ.next ℓw) T)

theorem tsweepsS_ok (o b pb nb : NumExpr k) (w : List Bool) (env : Env k) (bits : Bool × Bool)
    (hbits : bits = ((w[pb.eval env]?).getD false, (w[nb.eval env]?).getD false))
    (hb : b.eval env ≤ o.eval env) :
    ∀ (T : List TStep) (ℓw : Nat), afits (tinst bits T) ℓw = true →
      (tsweepsS m q o b pb nb ℓw T).Ok (m.ph (q.eval env)) (m.ch (q.eval env)) w env
        (mops (macroProg (o.eval env + ℓw + 1)
          (sweeps (o.eval env + ℓw) (ashift (b.eval env) (tinst bits T)))))
        (12 * (o.eval env + ℓw + 1)) (12 * (o.eval env + alen (tinst bits T) ℓw + 1)) := by
  intro T
  induction T with
  | nil => intro ℓw _; exact Seg.Ok.nil _ _ w env _
  | cons τ T ih =>
    intro ℓw hfit
    simp only [tinst, List.map_cons, afits, Bool.and_eq_true] at hfit
    have hf := (AStep.fits_iff _ _).mp hfit.1
    rw [TStep.inst_addr', TStep.inst_need'] at hf
    have hσfit : ((τ.inst bits).shift (b.eval env)).fits (o.eval env + ℓw) = true := by
      rw [AStep.fits_iff, AStep.shift_addr, AStep.shift_need, TStep.inst_addr',
        TStep.inst_need']
      omega
    have hnext : ((τ.inst bits).shift (b.eval env)).next (o.eval env + ℓw) =
        o.eval env + τ.next ℓw := by
      cases τ <;>
        simp only [TStep.inst, AStep.shift, AStep.next, TStep.next, TStep.addr, TStep.need]
          at hf ⊢ <;> omega
    have hfs := front_slen _ _ hσfit
    rw [AStep.shift_front] at hfs
    have hfront := tfrontS_ok m q pb nb (.add o (.const (ℓw + 1))) τ w env bits hbits
      (o.eval env + ℓw + 1) (by show o.eval env + (ℓw + 1) = _; omega)
      (by have := front_sfits _ _ hσfit; rw [AStep.shift_front] at this; exact this)
      (by omega) (by rw [hfs]; omega)
    rw [hfs, ← AStep.shift_front (b.eval env)] at hfront
    have hsweep := sweepS_ok m q _ ((τ.inst bits).shift (b.eval env)) (.add o (.const ℓw))
      (.add b (.const τ.addr)) w env (o.eval env + ℓw) rfl
      (by rw [AStep.shift_addr, TStep.inst_addr']; rfl) hσfit hfront
    rw [AStep.shift_need, TStep.inst_need', hnext] at hsweep
    have hrest := ih (τ.next ℓw) (by rw [← TStep.inst_next' bits]; exact hfit.2)
    refine (hsweep.seq hrest).cast ?_ rfl ?_
    · show _ = mops (macroProg (o.eval env + ℓw + 1) (sweep (o.eval env + ℓw)
        ((τ.inst bits).shift (b.eval env)) ++ sweeps (((τ.inst bits).shift (b.eval env)).next
          (o.eval env + ℓw)) (ashift (b.eval env) (tinst bits T))))
      rw [macroProg_append, plen_sweep, AStep.shift_front, hfs, mops_append, hnext]
    · show _ = 12 * (o.eval env + alen (tinst bits T) ((τ.inst bits).next ℓw) + 1)
      rw [TStep.inst_next']

/-- The footprint of the sweeps of a template whose window starts with `ℓw` letters, with `O`
letters outside the window. -/
def tfpN (O : Nat) : Nat → List TStep → Fp
  | _, [] => ⟨0, 0, 0⟩
  | ℓw, τ :: T =>
      Fp.smul (2 * (O + ℓw) + 2 - τ.need) fpRot +
        stepFp (O + ℓw + 1) (τ.inst (false, false)).front + tfpN O (τ.next ℓw) T

theorem stepFp_inst (L : Nat) (τ : TStep) (bits bits' : Bool × Bool) :
    stepFp L (τ.inst bits).front = stepFp L (τ.inst bits').front := by
  cases τ with
  | ins i => rfl
  | dup i => rfl
  | del i long p => rfl

/-- **The footprint of the sweeps of a template** does not depend on the addresses and on the
bits. -/
theorem tsweepsS_fp (o b pb nb : NumExpr k) (env : Env k) (hb : b.eval env ≤ o.eval env) :
    ∀ (T : List TStep) (ℓw : Nat), afits (tinst (false, false) T) ℓw = true →
      (tsweepsS m q o b pb nb ℓw T).fp.ev env = tfpN (o.eval env) ℓw T := by
  intro T
  induction T with
  | nil => intro ℓw _; rfl
  | cons τ T ih =>
    intro ℓw hfit
    simp only [tinst, List.map_cons, afits, Bool.and_eq_true] at hfit
    have hf := (AStep.fits_iff _ _).mp hfit.1
    rw [TStep.inst_addr', TStep.inst_need'] at hf
    have hrest := ih (τ.next ℓw) (by rw [← TStep.inst_next' (false, false)]; exact hfit.2)
    show (sweepS m q _ _ _ τ.need).fp.ev env + (tsweepsS m q o b pb nb (τ.next ℓw) T).fp.ev env = _
    rw [hrest, sweepS_fp, tfrontS_fp m q pb nb _ τ env (false, false)]
    have e1 : (NumExpr.add o (.const ℓw)).eval env = o.eval env + ℓw := rfl
    have e2 : (NumExpr.add b (.const τ.addr)).eval env = b.eval env + τ.addr := rfl
    have e3 : (NumExpr.add o (.const (ℓw + 1))).eval env = o.eval env + ℓw + 1 := by
      show o.eval env + (ℓw + 1) = _
      omega
    rw [e1, e2, e3]
    simp only [tfpN]
    ext
    · simp only [Fp.add_X, Fp.smul, fpRot]
      omega
    · simp only [Fp.add_ℓ, Fp.smul, fpRot]
      omega
    · simp only [Fp.add_r, Fp.smul, fpRot]
      omega

end segs

end Tiling
