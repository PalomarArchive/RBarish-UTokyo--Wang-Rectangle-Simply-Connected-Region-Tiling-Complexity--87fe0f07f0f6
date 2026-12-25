module

public import Tiling.Wang.Scan
public import Tiling.Rewriting.Emit
import Lean.Elab.Tactic.Omega

/-!
# Segments of a scanning emitter

The scanning emitter of a long list of operations is put together from segments. A segment is
an emitter that depends on an anchor, the expressions for the time and the main bundle at
which its operations start, together with its footprint: the expressions for the number of
its columns and for the numbers of wires by which the two ends of the main bundle move.

A segment is correct for a list of operations if it writes the hits of the list at every
admissible anchor and if the list moves the anchor by the footprint. This file shows that
correct segments can be put one behind the other, repeated in a loop, and chosen by a bit of
the input.
-/

@[expose] public section

namespace Tiling

open Complexity Complexity.SAT Complexity.StackTableauEmitter Complexity.Planar.Emit

/-- A place or a footprint: a time and the two ends of the main bundle, or the amounts by
which a list of operations moves them. -/
@[ext] structure Fp where
  X : Nat
  ℓ : Nat
  r : Nat

instance : Add Fp := ⟨fun a b => ⟨a.X + b.X, a.ℓ + b.ℓ, a.r + b.r⟩⟩

theorem Fp.add_X (a b : Fp) : (a + b).X = a.X + b.X := rfl
theorem Fp.add_ℓ (a b : Fp) : (a + b).ℓ = a.ℓ + b.ℓ := rfl
theorem Fp.add_r (a b : Fp) : (a + b).r = a.r + b.r := rfl

/-- A multiple of a footprint. -/
def Fp.smul (n : Nat) (a : Fp) : Fp := ⟨n * a.X, n * a.ℓ, n * a.r⟩

theorem Fp.add_assoc (a b c : Fp) : a + b + c = a + (b + c) := by
  ext
  · simp only [Fp.add_X]; omega
  · simp only [Fp.add_ℓ]; omega
  · simp only [Fp.add_r]; omega

/-- An anchor: expressions for a time and the two ends of the main bundle. -/
structure Anc (k : Nat) where
  X : NumExpr k
  ℓ : NumExpr k
  r : NumExpr k

namespace Anc

variable {k : Nat}

/-- The sum of two anchors. -/
def add (A B : Anc k) : Anc k := ⟨.add A.X B.X, .add A.ℓ B.ℓ, .add A.r B.r⟩

/-- A multiple of an anchor. -/
def smul (n : NumExpr k) (A : Anc k) : Anc k := ⟨.mul n A.X, .mul n A.ℓ, .mul n A.r⟩

/-- An anchor inside one more loop. -/
def lift (A : Anc k) : Anc (k + 1) := ⟨A.X.lift, A.ℓ.lift, A.r.lift⟩

/-- A constant anchor. -/
def const (d : Fp) : Anc k := ⟨.const d.X, .const d.ℓ, .const d.r⟩

/-- The value of an anchor. -/
def ev (A : Anc k) (env : Env k) : Fp := ⟨A.X.eval env, A.ℓ.eval env, A.r.eval env⟩

theorem ev_add (A B : Anc k) (env : Env k) : (A.add B).ev env = A.ev env + B.ev env := rfl

theorem ev_smul (n : NumExpr k) (A : Anc k) (env : Env k) :
    (smul n A).ev env = Fp.smul (n.eval env) (A.ev env) := rfl

theorem ev_lift (A : Anc k) (i : Nat) (env : Env k) : A.lift.ev (extend i env) = A.ev env := by
  simp [ev, lift]

theorem ev_const (d : Fp) (env : Env k) : (const d : Anc k).ev env = d := rfl

end Anc

/-- The place behind a list of operations that starts at the place `p`. -/
def gnext (ops : List GOp) (p : Fp) : Fp := ⟨p.X + gwidth ops, gnlo ops p.ℓ, gnhi ops p.r⟩

theorem gnext_append (ops ops' : List GOp) (p : Fp) :
    gnext (ops ++ ops') p = gnext ops' (gnext ops p) := by
  unfold gnext
  rw [gwidth_append, gnlo_append, gnhi_append, Nat.add_assoc]

theorem gnext_nil (p : Fp) : gnext [] p = p + ⟨0, 0, 0⟩ := rfl

/-- The hits of a list of operations that starts at the place `p`. -/
def gHitsAt (ph : Nat → Nat → Nat → Bool → Bool → Nat) (ch : Nat → Nat → Bool → Nat)
    (ops : List GOp) (p : Fp) : Nat := gHits ph ch ops p.X p.ℓ p.r

theorem gHitsAt_append (ph : Nat → Nat → Nat → Bool → Bool → Nat) (ch : Nat → Nat → Bool → Nat)
    (ops ops' : List GOp) (p : Fp) :
    gHitsAt ph ch (ops ++ ops') p = gHitsAt ph ch ops p + gHitsAt ph ch ops' (gnext ops p) :=
  gHits_append ph ch ops ops' p.X p.ℓ p.r

/-- A place whose main bundle starts at a positive wire and has `L` wires. -/
def Pre (p : Fp) (L : Nat) : Prop := 1 ≤ p.ℓ ∧ p.r = p.ℓ + L

/-- A segment: an emitter that depends on an anchor, and its footprint. -/
structure Seg (k : Nat) where
  prog : Anc k → ClauseProgram k
  fp : Anc k

section ok

variable {k : Nat} (ph : Nat → Nat → Nat → Bool → Bool → Nat) (ch : Nat → Nat → Bool → Nat)
  (w : List Bool)

/-- The segment is correct for the list of operations `ops` on main bundles with `L` wires:
it writes the hits of the list, the list moves the place by the footprint, and the main bundle
behind the list has `L'` wires. -/
structure Seg.Ok (S : Seg k) (env : Env k) (ops : List GOp) (L L' : Nat) : Prop where
  emit : ∀ A : Anc k, Pre (A.ev env) L →
    (S.prog A).emit w env = List.replicate (gHitsAt ph ch ops (A.ev env)) hitC
  next : ∀ p : Fp, Pre p L → gnext ops p = p + S.fp.ev env
  len : L + (S.fp.ev env).r = (S.fp.ev env).ℓ + L'

variable {ph ch w}

theorem Seg.Ok.pre {S : Seg k} {env : Env k} {ops : List GOp} {L L' : Nat}
    (h : S.Ok ph ch w env ops L L') {p : Fp} (hp : Pre p L) : Pre (p + S.fp.ev env) L' := by
  have := h.len
  unfold Pre at hp ⊢
  simp only [Fp.add_ℓ, Fp.add_r]
  omega

/-- Two segments, one behind the other. -/
def Seg.seq (S₁ S₂ : Seg k) : Seg k :=
  ⟨fun A => .seq (S₁.prog A) (S₂.prog (A.add S₁.fp)), S₁.fp.add S₂.fp⟩

theorem Seg.Ok.seq {S₁ S₂ : Seg k} {env : Env k} {G₁ G₂ : List GOp} {L₁ L₂ L₃ : Nat}
    (h₁ : S₁.Ok ph ch w env G₁ L₁ L₂) (h₂ : S₂.Ok ph ch w env G₂ L₂ L₃) :
    (S₁.seq S₂).Ok ph ch w env (G₁ ++ G₂) L₁ L₃ := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    show (S₁.prog A).emit w env ++ (S₂.prog (A.add S₁.fp)).emit w env = _
    rw [h₁.emit A hA, h₂.emit (A.add S₁.fp) (by rw [Anc.ev_add]; exact h₁.pre hA), rep_add,
      gHitsAt_append, h₁.next _ hA, Anc.ev_add]
  · intro p hp
    rw [gnext_append, h₁.next p hp, h₂.next _ (h₁.pre hp)]
    show _ = p + (S₁.fp.ev env + S₂.fp.ev env)
    rw [Fp.add_assoc]
  · have e1 := h₁.len
    have e2 := h₂.len
    show L₁ + (S₁.fp.ev env + S₂.fp.ev env).r = (S₁.fp.ev env + S₂.fp.ev env).ℓ + L₃
    simp only [Fp.add_ℓ, Fp.add_r]
    omega

theorem Seg.Ok.congr {S : Seg k} {env : Env k} {G G' : List GOp} {L L' : Nat}
    (h : S.Ok ph ch w env G L L') (hG : G = G') : S.Ok ph ch w env G' L L' := hG ▸ h

/-- A segment in a loop. The anchor of an iteration is the anchor of the loop plus `sum`, and
`total` is the footprint of the loop. -/
def Seg.loop (n : NumExpr k) (body : Seg (k + 1)) (sum : Anc (k + 1)) (total : Anc k) : Seg k :=
  ⟨fun A => .forDown n (body.prog (A.lift.add sum)), total⟩

/-- **A loop of correct segments is correct,** if the anchors of the iterations are the sums
of the footprints of the iterations before. -/
theorem Seg.Ok.loop {env : Env k} (n : NumExpr k) (body : Seg (k + 1)) (sum : Anc (k + 1))
    (total : Anc k) (G : Nat → List GOp) (L : Nat → Nat) (off : Nat → Fp)
    (hbody : ∀ j, j < n.eval env →
      body.Ok ph ch w (extend (n.eval env - 1 - j) env) (G j) (L j) (L (j + 1)))
    (hoff0 : off 0 = ⟨0, 0, 0⟩)
    (hoff : ∀ j, j < n.eval env →
      off (j + 1) = off j + body.fp.ev (extend (n.eval env - 1 - j) env))
    (hsum : ∀ j, j < n.eval env → sum.ev (extend (n.eval env - 1 - j) env) = off j)
    (htot : total.ev env = off (n.eval env)) :
    (Seg.loop n body sum total).Ok ph ch w env ((List.range (n.eval env)).flatMap G) (L 0)
      (L (n.eval env)) := by
  have key : ∀ m, m ≤ n.eval env →
      (∀ p : Fp, Pre p (L 0) → gnext ((List.range m).flatMap G) p = p + off m) ∧
      L 0 + (off m).r = (off m).ℓ + L m ∧
      (∀ A : Anc k, Pre (A.ev env) (L 0) →
        (List.range m).flatMap (fun j => (body.prog (A.lift.add sum)).emit w
          (extend (n.eval env - 1 - j) env)) =
        List.replicate (gHitsAt ph ch ((List.range m).flatMap G) (A.ev env)) hitC) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun p _ => ?_, ?_, fun A _ => rfl⟩
      · rw [hoff0]; rfl
      · rw [hoff0]
        show L 0 + 0 = 0 + L 0
        omega
    | succ m ih =>
      intro hm
      obtain ⟨ha, hb, hc⟩ := ih (by omega)
      have hbm := hbody m (by omega)
      have hpre : ∀ p : Fp, Pre p (L 0) → Pre (p + off m) (L m) := by
        intro p hp
        unfold Pre at hp ⊢
        simp only [Fp.add_ℓ, Fp.add_r]
        omega
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        rw [List.range_succ, List.flatMap_append, gnext_append, ha p hp]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [hbm.next _ (hpre p hp), hoff m (by omega), Fp.add_assoc]
      · have := hbm.len
        rw [hoff m (by omega)]
        simp only [Fp.add_ℓ, Fp.add_r]
        omega
      · intro A hA
        rw [List.range_succ, List.flatMap_append, List.flatMap_append, hc A hA, gHitsAt_append,
          ha _ hA]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hev : (A.lift.add sum).ev (extend (n.eval env - 1 - m) env) = A.ev env + off m := by
          rw [Anc.ev_add, Anc.ev_lift, hsum m (by omega)]
        rw [hbm.emit _ (by rw [hev]; exact hpre _ hA), hev, rep_add]
  obtain ⟨ha, hb, hc⟩ := key (n.eval env) (Nat.le_refl _)
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    show (List.range (n.eval env)).reverse.flatMap
      (fun i => (body.prog (A.lift.add sum)).emit w (extend i env)) = _
    rw [← hc A hA, ← flatMap_range_reverse]
    apply flatMap_congr_mem
    intro i hi
    simp only [List.mem_reverse, List.mem_range] at hi
    rw [show n.eval env - 1 - (n.eval env - 1 - i) = i by omega]
  · intro p hp
    rw [ha p hp]
    show _ = p + total.ev env
    rw [htot]
  · show L 0 + (total.ev env).r = (total.ev env).ℓ + L (n.eval env)
    rw [htot]
    exact hb

/-- A segment that is repeated with the same footprint `fp₀`. -/
def Seg.rep (n : NumExpr k) (body : Seg (k + 1)) (fp₀ : Anc k) : Seg k :=
  Seg.loop n body (Anc.smul (revE n.lift (.var 0)) fp₀.lift) (Anc.smul n fp₀)

theorem Seg.Ok.rep {env : Env k} (n : NumExpr k) (body : Seg (k + 1)) (fp₀ : Anc k)
    (G : Nat → List GOp) (L : Nat → Nat)
    (hbody : ∀ j, j < n.eval env →
      body.Ok ph ch w (extend (n.eval env - 1 - j) env) (G j) (L j) (L (j + 1)))
    (hfp : ∀ j, j < n.eval env →
      body.fp.ev (extend (n.eval env - 1 - j) env) = fp₀.ev env) :
    (Seg.rep n body fp₀).Ok ph ch w env ((List.range (n.eval env)).flatMap G) (L 0)
      (L (n.eval env)) := by
  apply Seg.Ok.loop n body _ _ G L (fun j => Fp.smul j (fp₀.ev env)) hbody
  · simp [Fp.smul]
  · intro j hj
    rw [hfp j hj]
    ext
    · show (j + 1) * _ = j * _ + _
      rw [Nat.succ_mul]
    · show (j + 1) * _ = j * _ + _
      rw [Nat.succ_mul]
    · show (j + 1) * _ = j * _ + _
      rw [Nat.succ_mul]
  · intro j hj
    rw [Anc.ev_smul, Anc.ev_lift]
    have : (revE n.lift (.var 0) : NumExpr (k + 1)).eval (extend (n.eval env - 1 - j) env) = j := by
      rw [revE_eval, NumExpr.eval_lift]
      show n.eval env - 1 - (n.eval env - 1 - j) = j
      omega
    rw [this]
  · rfl

/-- A segment that is chosen by a bit of the input. The two segments have the same
footprint. -/
def Seg.bit (idx : NumExpr k) (S₀ S₁ : Seg k) : Seg k :=
  ⟨fun A => .ifInput idx (S₀.prog A) (S₀.prog A) (S₁.prog A), S₀.fp⟩

theorem Seg.Ok.bit {env : Env k} (idx : NumExpr k) {S₀ S₁ : Seg k} {G₀ G₁ : List GOp}
    {L L' : Nat} (h₀ : S₀.Ok ph ch w env G₀ L L') (h₁ : S₁.Ok ph ch w env G₁ L L')
    (hfp : S₁.fp.ev env = S₀.fp.ev env) :
    (Seg.bit idx S₀ S₁).Ok ph ch w env
      (if (w[idx.eval env]?).getD false = true then G₁ else G₀) L L' := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    have := ifInput_bool idx (fun b => if b = true then S₁.prog A else S₀.prog A) w env
    show (ClauseProgram.ifInput idx (S₀.prog A) (S₀.prog A) (S₁.prog A)).emit w env = _
    rw [show (ClauseProgram.ifInput idx (S₀.prog A) (S₀.prog A) (S₁.prog A)).emit w env =
      ((fun b : Bool => if b = true then S₁.prog A else S₀.prog A)
        ((w[idx.eval env]?).getD false)).emit w env from this]
    cases (w[idx.eval env]?).getD false
    · exact h₀.emit A hA
    · exact h₁.emit A hA
  · intro p hp
    show _ = p + S₀.fp.ev env
    cases (w[idx.eval env]?).getD false
    · exact h₀.next p hp
    · rw [← hfp]; exact h₁.next p hp
  · exact h₀.len

end ok

/-! ## Gadgets -/

section gadget

variable {k : Nat} (part : NumExpr k → NumExpr k → NumExpr k → Bool → Bool → ClauseProgram k)
  (cap : NumExpr k → NumExpr k → Bool → ClauseProgram k)

/-- The segment of a fixed list of operations with the footprint `d`. -/
def Seg.gadget (G : List GOp) (d : Fp) : Seg k :=
  ⟨fun A => scanP part cap G A.X A.ℓ A.r, Anc.const d⟩

/-- **The segment of a gadget is correct** on every main bundle with at least `m` wires, if
the gadget is checked for the main bundle with the wires `1, …, m`. -/
theorem Seg.Ok.gadget (ph : Nat → Nat → Nat → Bool → Bool → Nat) (ch : Nat → Nat → Bool → Nat)
    (w : List Bool) (env : Env k)
    (hpart : ∀ T lo hi α β, (part T lo hi α β).emit w env =
      List.replicate (ph (T.eval env) (lo.eval env) (hi.eval env) α β) hitC)
    (hcap : ∀ T Y b, (cap T Y b).emit w env =
      List.replicate (ch (T.eval env) (Y.eval env) b) hitC)
    (hph : ∀ T a α β, ph T a a α β = 0) (G : List GOp) (m a c : Nat)
    (hbase : gfitb G 1 (1 + m) = true) (ha : gnlo G 1 = 1 + a) (hc : gnhi G (1 + m) = 1 + c)
    (hmc : m ≤ c) (hac : a ≤ c) (L : Nat) (hL : m ≤ L) :
    (Seg.gadget part cap G ⟨gwidth G, a, c - m⟩).Ok ph ch w env G L (L + (c - m) - a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _
    exact scanP_emit part cap ph ch w env hpart hcap hph G A.X A.ℓ A.r
  · intro p hp
    obtain ⟨_, h2, h3⟩ := gadget_fit G m a c hbase ha hc p.ℓ p.r hp.1 (by have := hp.2; omega)
    show (⟨p.X + gwidth G, gnlo G p.ℓ, gnhi G p.r⟩ : Fp) = p + (⟨gwidth G, a, c - m⟩ : Fp)
    ext
    · rfl
    · exact h2
    · show gnhi G p.r = p.r + (c - m)
      omega
  · show L + (c - m) = a + (L + (c - m) - a)
    omega

end gadget

end Tiling
