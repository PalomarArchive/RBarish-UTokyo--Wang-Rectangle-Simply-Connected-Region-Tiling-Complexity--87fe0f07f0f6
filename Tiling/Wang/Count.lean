module

public import Tiling.Wang.Words
import Lean.Elab.Tactic.Omega

/-!
# Wires, targets, and the count of breakpoints

A wire carries a bit and has a target, the color with which it will end. The difference of a
wire says whether its bit differs from its target. The count of a list of wires is the number
of breakpoints of the sequence of its differences, with a zero added on the left and an
accounting bit on the right.

Operations are annotated with the targets of the wires that they start, and a run records how
much the count gains and loses: a switch changes the count by exactly one, and it lowers the
count exactly if its pivot stands at a breakpoint.
-/

@[expose] public section

namespace Tiling

/-- A wire: its current bit and its target. -/
abbrev Wire := Bool × Bool

/-- The difference of a wire: whether its bit differs from its target. -/
def Wire.d (w : Wire) : Bool := w.1 != w.2

/-- The bits of a list of wires. -/
def wbits (ws : List Wire) : List Bool := ws.map Prod.fst

/-- The targets of a list of wires. -/
def wtargets (ws : List Wire) : List Bool := ws.map Prod.snd

/-- The wires with all bits complemented. -/
def wflip (ws : List Wire) : List Wire := ws.map (fun w => (!w.1, w.2))

/-- Wires that carry their targets `p`. -/
def wdiag (p : List Bool) : List Wire := p.map (fun c => (c, c))

/-- Four wires with the bit `0` and the target `0`. -/
def sp4 : List Wire := [(false, false), (false, false), (false, false), (false, false)]

/-- The difference of the first wire of a list, or the accounting bit if the list is empty. -/
def nextD : List Wire → Bool → Bool
  | [], e => e
  | w :: _, _ => w.d

/-! ## Breakpoints -/

/-- The number of places at which two neighbors of a list differ. -/
def brk : List Bool → Nat
  | a :: b :: r => (if a = b then 0 else 1) + brk (b :: r)
  | _ => 0

/-- The count of the wires `ws` with the accounting bit `e`. -/
def pot (ws : List Wire) (e : Bool) : Nat := brk (false :: (ws.map Wire.d ++ [e]))

theorem brk_append_mid (X : List Bool) (c : Bool) (Y : List Bool) :
    brk (X ++ c :: Y) = brk (X ++ [c]) + brk (c :: Y) := by
  induction X with
  | nil => simp [brk]
  | cons a X ih =>
    cases X with
    | nil => simp [brk]
    | cons b X' =>
      simp only [List.cons_append, brk] at ih ⊢
      omega

theorem brk_map_not (a : Bool) (l : List Bool) : brk ((a :: l).map not) = brk (a :: l) := by
  induction l generalizing a with
  | nil => simp [brk]
  | cons b l ih =>
    have := ih b
    simp only [List.map_cons, brk] at this ⊢
    rw [this]
    cases a <;> cases b <;> simp

theorem brk_dup (X : List Bool) (c : Bool) : brk (X ++ [c, c]) = brk (X ++ [c]) := by
  rw [brk_append_mid]; simp [brk]

theorem brk_flipend (X : List Bool) (c : Bool) : brk (X ++ [c, !c]) = brk (X ++ [c]) + 1 := by
  rw [brk_append_mid]; cases c <;> simp [brk]

theorem brk_append_replicate (X : List Bool) (e : Bool) (k : Nat) :
    brk (X ++ (List.replicate k e ++ [e])) = brk (X ++ [e]) := by
  induction k generalizing X with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append,
      show X ++ e :: (List.replicate k e ++ [e]) = (X ++ [e]) ++ (List.replicate k e ++ [e]) by
        simp,
      ih, List.append_assoc]
    exact brk_dup X e

theorem brk_false_replicate (k : Nat) (Y : List Bool) :
    brk (false :: (List.replicate k false ++ Y)) = brk (false :: Y) := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.cons_append]; simp only [brk]; simpa using ih

/-! ## The count under the operations -/

theorem d_wflip (ws : List Wire) : (wflip ws).map Wire.d = (ws.map Wire.d).map not := by
  simp only [wflip, List.map_map]
  apply List.map_congr_left
  rintro ⟨b, t⟩ _
  simp only [Function.comp, Wire.d]
  cases b <;> cases t <;> rfl

theorem wtargets_wflip (ws : List Wire) : wtargets (wflip ws) = wtargets ws := by
  simp [wtargets, wflip, List.map_map, Function.comp_def]

theorem wflip_wflip (ws : List Wire) : wflip (wflip ws) = ws := by
  simp [wflip, List.map_map, Function.comp_def]

theorem wflip_append (a b : List Wire) : wflip (a ++ b) = wflip a ++ wflip b := by
  simp [wflip]

theorem d_wdiag (p : List Bool) : (wdiag p).map Wire.d = List.replicate p.length false := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [wdiag, List.map_cons, List.length_cons, List.replicate_succ] at ih ⊢
    rw [ih]
    simp [Wire.d]

/-- A switch changes the count by exactly one. It lowers the count exactly if the difference
of the pivot differs from the next difference, or from the accounting bit if the pivot is the
last wire. -/
theorem pot_sw (pre : List Wire) (w : Wire) (post : List Wire) (e : Bool) :
    pot (pre ++ w :: wflip post) (!e) + (if w.d = nextD post e then 0 else 1) =
      pot (pre ++ w :: post) e + (if w.d = nextD post e then 1 else 0) := by
  unfold pot
  simp only [List.map_append, List.map_cons, d_wflip]
  rw [show false :: (pre.map Wire.d ++ w.d :: (post.map Wire.d).map not ++ [!e]) =
      (false :: pre.map Wire.d) ++ w.d :: ((post.map Wire.d).map not ++ [!e]) by simp,
    show false :: (pre.map Wire.d ++ w.d :: post.map Wire.d ++ [e]) =
      (false :: pre.map Wire.d) ++ w.d :: (post.map Wire.d ++ [e]) by simp,
    brk_append_mid (false :: pre.map Wire.d) w.d ((post.map Wire.d).map not ++ [!e]),
    brk_append_mid (false :: pre.map Wire.d) w.d (post.map Wire.d ++ [e])]
  have key : brk (w.d :: ((post.map Wire.d).map not ++ [!e])) +
      (if w.d = nextD post e then 0 else 1) =
      brk (w.d :: (post.map Wire.d ++ [e])) + (if w.d = nextD post e then 1 else 0) := by
    cases post with
    | nil =>
      simp only [List.map_nil, List.nil_append, nextD, brk]
      cases w.d <;> cases e <;> simp
    | cons v post =>
      have h := brk_map_not v.d (post.map Wire.d ++ [e])
      simp only [List.map_cons, List.cons_append, nextD, brk, List.map_append, List.map_nil]
        at h ⊢
      rw [h]
      generalize brk (v.d :: (List.map Wire.d post ++ [e])) = B
      have hv : v.d = true ∨ v.d = false := by cases v.d <;> simp
      have hw : w.d = true ∨ w.d = false := by cases w.d <;> simp
      rcases hv with hv | hv <;> rcases hw with hw | hw <;> simp [hv, hw] <;> omega
  omega

theorem pot_endL (p : List Bool) (ws : List Wire) (e : Bool) :
    pot (wdiag p ++ ws) e = pot ws e := by
  unfold pot
  rw [List.map_append, d_wdiag, List.append_assoc]
  exact brk_false_replicate _ _

theorem pot_endR (q : Bool) (ws : List Wire) : pot (ws ++ [(q, q)]) false = pot ws false := by
  unfold pot
  have hd : Wire.d (q, q) = false := by simp [Wire.d]
  simp only [List.map_append, List.map_cons, List.map_nil, hd]
  rw [show false :: (ws.map Wire.d ++ [false] ++ [false]) =
    (false :: ws.map Wire.d) ++ [false, false] by simp]
  exact brk_dup _ _

theorem pot_keep (new ws : List Wire) (e : Bool) (h : ∀ w, w ∈ new → w.d = e) :
    pot (ws ++ new) e = pot ws e := by
  unfold pot
  have hnew : new.map Wire.d = List.replicate new.length e := by
    induction new with
    | nil => rfl
    | cons w new ih =>
      rw [List.map_cons, List.length_cons, List.replicate_succ, h w (List.mem_cons_self),
        ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]
  rw [List.map_append, hnew,
    show false :: (ws.map Wire.d ++ List.replicate new.length e ++ [e]) =
      (false :: ws.map Wire.d) ++ (List.replicate new.length e ++ [e]) by simp]
  exact brk_append_replicate _ _ _

theorem pot_flip (w : Wire) (ws : List Wire) (e : Bool) (h : w.d = e) :
    pot (ws ++ [w]) (!e) = pot ws e + 1 := by
  unfold pot
  simp only [List.map_append, List.map_cons, List.map_nil, h]
  rw [show false :: (ws.map Wire.d ++ [e] ++ [!e]) = (false :: ws.map Wire.d) ++ [e, !e] by simp]
  exact brk_flipend _ _

theorem pot_obs (w₁ w₂ : Wire) (ws : List Wire) (e : Bool) (h₁ : w₁.d = e) (h₂ : w₂.d = !e) :
    pot (ws ++ [w₁, w₂]) (!e) = pot ws e + 1 := by
  unfold pot
  simp only [List.map_append, List.map_cons, List.map_nil, h₁, h₂]
  rw [show false :: (ws.map Wire.d ++ [e, !e] ++ [!e]) =
      ((false :: ws.map Wire.d) ++ [e]) ++ [!e, !e] by simp,
    brk_dup, List.append_assoc]
  exact brk_flipend _ _

/-- Four wires with the difference `0` separate the counts of the two sides. -/
theorem pot_sp4 (ws tw : List Wire) :
    pot (ws ++ (sp4 ++ tw)) false = pot ws false + pot tw false := by
  unfold pot
  simp only [List.map_append, sp4, List.map_cons, List.map_nil]
  have hd : Wire.d (false, false) = false := rfl
  rw [hd,
    show false :: (ws.map Wire.d ++ ([false, false, false, false] ++ tw.map Wire.d) ++ [false]) =
      (false :: ws.map Wire.d) ++ false :: ([false, false, false] ++ (tw.map Wire.d ++ [false]))
      by simp,
    brk_append_mid]
  simp [brk]

/-! ## Annotated operations and their runs -/

/-- An elementary annotated operation. A switch and the end of wires are as before. New wires
come with their targets: `keep` starts wires whose difference equals the accounting bit;
`flip` starts one such wire and flips the accounting bit; `obs` starts a wire whose difference
equals the accounting bit and then a wire with the opposite difference, and flips the
accounting bit. -/
inductive XOp where
  | sw (b : Bool)
  | endL (p : List Bool)
  | endR (q : Bool)
  | keep (ws : List Wire)
  | flip (w : Wire)
  | obs (w₁ w₂ : Wire)

/-- A step of an elementary annotated operation, between pairs of a list of wires and an
accounting bit, with the gain and the loss of the count. -/
inductive XStep : XOp → List Wire × Bool → List Wire × Bool → Nat → Nat → Prop where
  | swGood (b : Bool) (pre : List Wire) (w : Wire) (post : List Wire) (e : Bool) (hb : w.1 = b)
      (hbrk : w.d ≠ nextD post e) :
      XStep (.sw b) (pre ++ w :: post, e) (pre ++ w :: wflip post, !e) 0 1
  | swBad (b : Bool) (pre : List Wire) (w : Wire) (post : List Wire) (e : Bool) (hb : w.1 = b)
      (hbrk : w.d = nextD post e) :
      XStep (.sw b) (pre ++ w :: post, e) (pre ++ w :: wflip post, !e) 1 0
  | endL (p : List Bool) (ws : List Wire) (e : Bool) :
      XStep (.endL p) (wdiag p ++ ws, e) (ws, e) 0 0
  | endR (q : Bool) (ws : List Wire) : XStep (.endR q) (ws ++ [(q, q)], false) (ws, false) 0 0
  | keep (new ws : List Wire) (e : Bool) (h : ∀ w, w ∈ new → w.d = e) :
      XStep (.keep new) (ws, e) (ws ++ new, e) 0 0
  | flip (w : Wire) (ws : List Wire) (e : Bool) (h : w.d = e) :
      XStep (.flip w) (ws, e) (ws ++ [w], !e) 1 0
  | obs (w₁ w₂ : Wire) (ws : List Wire) (e : Bool) (h₁ : w₁.d = e) (h₂ : w₂.d = !e) :
      XStep (.obs w₁ w₂) (ws, e) (ws ++ [w₁, w₂], !e) 1 0

theorem XStep.pot_eq {o : XOp} {s s' : List Wire × Bool} {g l : Nat} (h : XStep o s s' g l) :
    pot s'.1 s'.2 + l = pot s.1 s.2 + g := by
  cases h with
  | swGood b pre w post e hb hbrk =>
    have := pot_sw pre w post e
    rw [ite_eq_right hbrk, ite_eq_right hbrk] at this
    exact this
  | swBad b pre w post e hb hbrk =>
    have := pot_sw pre w post e
    rw [ite_eq_left hbrk, ite_eq_left hbrk] at this
    omega
  | endL p ws e => simp [pot_endL]
  | endR q ws => simp [pot_endR]
  | keep new ws e h => simp [pot_keep new ws e h]
  | flip w ws e h => simp [pot_flip w ws e h]
  | obs w₁ w₂ ws e h₁ h₂ => simp [pot_obs w₁ w₂ ws e h₁ h₂]

/-- A run of a list of elementary annotated operations, with the total gain and loss. -/
inductive XRun : List XOp → List Wire × Bool → List Wire × Bool → Nat → Nat → Prop where
  | nil (s : List Wire × Bool) : XRun [] s s 0 0
  | cons {o : XOp} {os : List XOp} {s s' s'' : List Wire × Bool} {g l g' l' : Nat}
      (first : XStep o s s' g l) (rest : XRun os s' s'' g' l') :
      XRun (o :: os) s s'' (g + g') (l + l')

theorem XRun.pot_eq {os : List XOp} {s s' : List Wire × Bool} {g l : Nat}
    (h : XRun os s s' g l) : pot s'.1 s'.2 + l = pot s.1 s.2 + g := by
  induction h with
  | nil => rfl
  | cons first _ ih =>
    have := first.pot_eq
    omega

/-- The number of switches of an elementary operation. -/
def XOp.nsw : XOp → Nat
  | .sw _ => 1
  | _ => 0

/-- The least gain of an elementary operation. -/
def XOp.gmin : XOp → Nat
  | .flip _ => 1
  | .obs _ _ => 1
  | _ => 0

/-- The numbers of switches of a list. -/
def xnsw (os : List XOp) : Nat := (os.map XOp.nsw).sum

/-- The least gain of a list. -/
def xgmin (os : List XOp) : Nat := (os.map XOp.gmin).sum

theorem XStep.bounds {o : XOp} {s s' : List Wire × Bool} {g l : Nat} (h : XStep o s s' g l) :
    l ≤ o.nsw ∧ o.gmin ≤ g := by
  cases h <;> simp [XOp.nsw, XOp.gmin]

theorem XRun.bounds {os : List XOp} {s s' : List Wire × Bool} {g l : Nat}
    (h : XRun os s s' g l) : l ≤ xnsw os ∧ xgmin os ≤ g := by
  induction h with
  | nil => simp [xnsw, xgmin]
  | cons first _ ih =>
    have := first.bounds
    simp only [xnsw, xgmin, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- An efficient run: every switch lowers the count, and the gain is the least possible. -/
def XEff (os : List XOp) (s s' : List Wire × Bool) : Prop := XRun os s s' (xgmin os) (xnsw os)

theorem XEff.cons_inv {o : XOp} {os : List XOp} {s s'' : List Wire × Bool}
    (h : XEff (o :: os) s s'') : ∃ s', XStep o s s' o.gmin o.nsw ∧ XEff os s' s'' := by
  unfold XEff at h
  generalize hg : xgmin (o :: os) = G at h
  generalize hl : xnsw (o :: os) = L at h
  cases h with
  | @cons _ _ _ s' _ g l g' l' first rest =>
    have b1 := first.bounds
    have b2 := rest.bounds
    simp only [xnsw, xgmin, List.map_cons, List.sum_cons] at hg hl b2
    have e1 : g = o.gmin := by omega
    have e2 : l = o.nsw := by omega
    have e3 : g' = xgmin os := by unfold xgmin; omega
    have e4 : l' = xnsw os := by unfold xnsw; omega
    subst e1 e2 e3 e4
    exact ⟨s', first, rest⟩

/-- An annotated operation of a board: an elementary one; a join with a patch `C` whose output
wires get the targets `τ`; or a cut of a piece of `n` wires that follows the list `τ`. A join
also carries a list of candidates for the outputs of least cost. The list has no effect on
the steps; the search for efficient runs uses it. -/
inductive AOp where
  | elem (o : XOp)
  | join (C : List Op) (τ : List Bool) (cands : List (List Bool))
  | cut (τ : List XOp) (n : Nat)

/-- A step of an annotated operation. A join and a cut need the accounting bit `0`. -/
inductive AOpStep : AOp → List Wire × Bool → List Wire × Bool → Nat → Nat → Prop where
  | elem {o : XOp} {s s' : List Wire × Bool} {g l : Nat} (h : XStep o s s' g l) :
      AOpStep (.elem o) s s' g l
  | join (C : List Op) (τ : List Bool) (cands : List (List Bool)) (t : List Bool)
      (ws : List Wire) (ht : ORun C [] t) (hlen : t.length = τ.length) :
      AOpStep (.join C τ cands) (ws, false) (ws ++ (sp4 ++ t.zip τ), false) (pot (t.zip τ) false) 0
  | cut (τ : List XOp) (n : Nat) (t ws : List Wire) (g l : Nat) (hn : t.length = n)
      (hrun : XRun τ (t, false) ([], false) g l) :
      AOpStep (.cut τ n) (t ++ (sp4 ++ ws), false) (ws, false) g l

theorem AOpStep.pot_eq {o : AOp} {s s' : List Wire × Bool} {g l : Nat} (h : AOpStep o s s' g l) :
    pot s'.1 s'.2 + l = pot s.1 s.2 + g := by
  cases h with
  | elem h => exact h.pot_eq
  | join C τ cands t ws ht hlen => simp [pot_sp4]
  | cut τ n t ws g l hn hrun =>
    have h1 := hrun.pot_eq
    have h2 := pot_sp4 t ws
    have h3 : pot ([] : List Wire) false = 0 := rfl
    simp only at h1 ⊢
    omega

/-- A run of a list of annotated operations. -/
inductive ARun : List AOp → List Wire × Bool → List Wire × Bool → Nat → Nat → Prop where
  | nil (s : List Wire × Bool) : ARun [] s s 0 0
  | cons {o : AOp} {os : List AOp} {s s' s'' : List Wire × Bool} {g l g' l' : Nat}
      (first : AOpStep o s s' g l) (rest : ARun os s' s'' g' l') :
      ARun (o :: os) s s'' (g + g') (l + l')

theorem ARun.pot_eq {os : List AOp} {s s' : List Wire × Bool} {g l : Nat}
    (h : ARun os s s' g l) : pot s'.1 s'.2 + l = pot s.1 s.2 + g := by
  induction h with
  | nil => rfl
  | cons first _ ih =>
    have := first.pot_eq
    omega

/-- The least element of a list of numbers, or `0` for the empty list. -/
def listMin : List Nat → Nat
  | [] => 0
  | [a] => a
  | a :: b :: r => min a (listMin (b :: r))

theorem listMin_le (l : List Nat) (a : Nat) (h : a ∈ l) : listMin l ≤ a := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    cases l with
    | nil =>
      simp only [List.mem_singleton] at h
      simp [listMin, h]
    | cons c l =>
      simp only [listMin]
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (ih h')

/-- The cost of an output `t` of a patch whose wires have the targets `τ`. -/
def cost (τ t : List Bool) : Nat := pot (t.zip τ) false

/-- The least cost of an output of the patch `C`. -/
def minCost (C : List Op) (τ : List Bool) : Nat := listMin ((reach C [[]]).map (cost τ))

theorem minCost_le (C : List Op) (τ t : List Bool) (h : ORun C [] t) : minCost C τ ≤ cost τ t :=
  listMin_le _ _ (List.mem_map.mpr ⟨t, (mem_reach C [[]] t).mpr ⟨[], by simp, h⟩, rfl⟩)

/-- The number of switches of an annotated operation. -/
def AOp.nsw : AOp → Nat
  | .elem o => o.nsw
  | .join _ _ _ => 0
  | .cut τ _ => xnsw τ

/-- The least gain of an annotated operation. -/
def AOp.gmin : AOp → Nat
  | .elem o => o.gmin
  | .join C τ _ => minCost C τ
  | .cut τ _ => xgmin τ

def answ (os : List AOp) : Nat := (os.map AOp.nsw).sum

def agmin (os : List AOp) : Nat := (os.map AOp.gmin).sum

theorem AOpStep.bounds {o : AOp} {s s' : List Wire × Bool} {g l : Nat} (h : AOpStep o s s' g l) :
    l ≤ o.nsw ∧ o.gmin ≤ g := by
  cases h with
  | elem h => exact h.bounds
  | join C τ cands t ws ht hlen => exact ⟨Nat.le_refl _, minCost_le C τ t ht⟩
  | cut τ n t ws g l hn hrun => exact hrun.bounds

theorem ARun.bounds {os : List AOp} {s s' : List Wire × Bool} {g l : Nat}
    (h : ARun os s s' g l) : l ≤ answ os ∧ agmin os ≤ g := by
  induction h with
  | nil => simp [answ, agmin]
  | cons first _ ih =>
    have := first.bounds
    simp only [answ, agmin, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- An efficient run of annotated operations. -/
def AEff (os : List AOp) (s s' : List Wire × Bool) : Prop := ARun os s s' (agmin os) (answ os)

theorem AEff.cons_inv {o : AOp} {os : List AOp} {s s'' : List Wire × Bool}
    (h : AEff (o :: os) s s'') : ∃ s', AOpStep o s s' o.gmin o.nsw ∧ AEff os s' s'' := by
  unfold AEff at h
  generalize hg : agmin (o :: os) = G at h
  generalize hl : answ (o :: os) = L at h
  cases h with
  | @cons _ _ _ s' _ g l g' l' first rest =>
    have b1 := first.bounds
    have b2 := rest.bounds
    simp only [answ, agmin, List.map_cons, List.sum_cons] at hg hl b2
    have e1 : g = o.gmin := by omega
    have e2 : l = o.nsw := by omega
    have e3 : g' = agmin os := by unfold agmin; omega
    have e4 : l' = answ os := by unfold answ; omega
    subst e1 e2 e3 e4
    exact ⟨s', first, rest⟩

theorem ARun.append {os os' : List AOp} {s s' s'' : List Wire × Bool} {g l g' l' : Nat}
    (h : ARun os s s' g l) (h' : ARun os' s' s'' g' l') :
    ARun (os ++ os') s s'' (g + g') (l + l') := by
  induction h with
  | nil => simpa using h'
  | cons first _ ih =>
    have := ARun.cons first (ih h')
    simpa [Nat.add_assoc] using this

theorem agmin_append (os os' : List AOp) : agmin (os ++ os') = agmin os + agmin os' := by
  simp [agmin]

theorem answ_append (os os' : List AOp) : answ (os ++ os') = answ os + answ os' := by
  simp [answ]

/-- An efficient run of a concatenation consists of efficient runs of its parts. -/
theorem AEff.append_inv {os os' : List AOp} {s s'' : List Wire × Bool}
    (h : AEff (os ++ os') s s'') : ∃ s', AEff os s s' ∧ AEff os' s' s'' := by
  induction os generalizing s with
  | nil => exact ⟨s, .nil s, h⟩
  | cons o os ih =>
    obtain ⟨s₁, hfirst, hrest⟩ := AEff.cons_inv (os := os ++ os') h
    obtain ⟨s', h1, h2⟩ := ih hrest
    refine ⟨s', ?_, h2⟩
    unfold AEff at h1 ⊢
    have := ARun.cons hfirst h1
    simpa [agmin, answ] using this

end Tiling
