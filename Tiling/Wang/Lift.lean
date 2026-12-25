module

public import Tiling.Wang.Count
import Lean.Elab.Tactic.Omega

/-!
# From word runs to annotated runs

An annotated operation acts on bits like a plain operation. Conversely, a word run of the
plain operations is an annotated run if the targets fit: the wires that end must
have the colors of the operation as their targets, and the wires that start must have the
differences that the annotation claims. Whether the targets fit does not depend on the run.
It is decided by a computation on the list of targets alone, of which only a known left part
and a known right part are inspected.

The file also shows that the leftmost wire of a run keeps its bit until it ends.
-/

@[expose] public section

namespace Tiling

/-- The plain operation of an elementary annotated operation. -/
def XOp.plain : XOp → Op
  | .sw b => .sw b
  | .endL p => .endL p
  | .endR q => .endR q
  | .keep ws => .newR (wbits ws)
  | .flip w => .newR [w.1]
  | .obs w₁ w₂ => .newR [w₁.1, w₂.1]

/-- The plain operation of an annotated operation. -/
def AOp.plain : AOp → GOp
  | .elem o => .elem o.plain
  | .join C _ _ => .join C
  | .cut τ n => .cut (τ.map XOp.plain) n

theorem wbits_append (a b : List Wire) : wbits (a ++ b) = wbits a ++ wbits b := by
  simp [wbits]

theorem wtargets_append (a b : List Wire) : wtargets (a ++ b) = wtargets a ++ wtargets b := by
  simp [wtargets]

theorem wbits_wflip (ws : List Wire) : wbits (wflip ws) = (wbits ws).map not := by
  simp [wbits, wflip, List.map_map, Function.comp_def]

theorem wbits_wdiag (p : List Bool) : wbits (wdiag p) = p := by
  simp [wbits, wdiag, List.map_map, Function.comp_def]

theorem wtargets_wdiag (p : List Bool) : wtargets (wdiag p) = p := by
  simp [wtargets, wdiag, List.map_map, Function.comp_def]

theorem wbits_length (ws : List Wire) : (wbits ws).length = ws.length := by simp [wbits]

theorem wtargets_length (ws : List Wire) : (wtargets ws).length = ws.length := by
  simp [wtargets]

theorem eq_wdiag : ∀ (ws : List Wire) (p : List Bool), wbits ws = p → wtargets ws = p →
    ws = wdiag p
  | [], p, hb, _ => by
    simp only [wbits, List.map_nil] at hb
    subst hb; rfl
  | (b, t) :: ws, p, hb, ht => by
    cases p with
    | nil => simp [wbits] at hb
    | cons c p =>
      simp only [wbits, wtargets, List.map_cons, List.cons.injEq] at hb ht
      obtain ⟨rfl, hb⟩ := hb
      obtain ⟨rfl, ht⟩ := ht
      rw [eq_wdiag ws p hb ht]; rfl

/-- Wires with given bits split like their bits. -/
theorem split_bits (ws : List Wire) (a b : List Bool) (h : wbits ws = a ++ b) :
    ∃ wa wb, ws = wa ++ wb ∧ wbits wa = a ∧ wbits wb = b :=
  List.map_eq_append_iff.mp h

theorem wbits_zip (t τ : List Bool) (h : t.length = τ.length) : wbits (t.zip τ) = t :=
  List.map_fst_zip (by omega)

theorem wtargets_zip (t τ : List Bool) (h : t.length = τ.length) : wtargets (t.zip τ) = τ :=
  List.map_snd_zip (by omega)

/-! ## Annotated steps act on bits like plain steps -/

theorem XStep.plain {o : XOp} {s s' : List Wire × Bool} {g l : Nat} (h : XStep o s s' g l) :
    o.plain.Rel (wbits s.1) (wbits s'.1) := by
  cases h with
  | swGood b pre w post e hb hbrk =>
    exact ⟨wbits pre, wbits post, by simp [wbits, hb], by simp [wbits, wflip, hb, List.map_map,
      Function.comp_def]⟩
  | swBad b pre w post e hb hbrk =>
    exact ⟨wbits pre, wbits post, by simp [wbits, hb], by simp [wbits, wflip, hb, List.map_map,
      Function.comp_def]⟩
  | endL p ws e => simp [XOp.plain, Op.Rel, wbits_append, wbits_wdiag]
  | endR q ws => simp [XOp.plain, Op.Rel, wbits]
  | keep new ws e h => simp [XOp.plain, Op.Rel, wbits_append]
  | flip w ws e h => simp [XOp.plain, Op.Rel, wbits]
  | obs w₁ w₂ ws e h₁ h₂ => simp [XOp.plain, Op.Rel, wbits]

theorem XRun.plain {os : List XOp} {s s' : List Wire × Bool} {g l : Nat}
    (h : XRun os s s' g l) : ORun (os.map XOp.plain) (wbits s.1) (wbits s'.1) := by
  induction h with
  | nil => exact .nil _
  | cons first _ ih => exact .cons first.plain ih

theorem AOpStep.plain {o : AOp} {s s' : List Wire × Bool} {g l : Nat} (h : AOpStep o s s' g l) :
    o.plain.Rel (wbits s.1) (wbits s'.1) := by
  cases h with
  | elem h => exact h.plain
  | join C τ cands t ws ht hlen =>
    refine ⟨t, ht, ?_⟩
    simp only [wbits_append, wbits_zip t τ hlen]
    rfl
  | cut τ n t ws g l hn hrun =>
    refine ⟨wbits t, by rw [wbits_length]; exact hn, hrun.plain, ?_⟩
    simp only [wbits_append]
    rfl

theorem ARun.plain {os : List AOp} {s s' : List Wire × Bool} {g l : Nat}
    (h : ARun os s s' g l) : GRun (os.map AOp.plain) (wbits s.1) (wbits s'.1) := by
  induction h with
  | nil => exact .nil _
  | cons first _ ih => exact .cons first.plain ih

/-! ## The static check of the targets -/

/-- The check of an elementary operation on targets `hd ++ mid ++ tl.reverse` with an
accounting bit: the new known parts and the new accounting bit, if the targets fit. -/
def XOp.tcheck : XOp → List Bool × List Bool × Bool → Option (List Bool × List Bool × Bool)
  | .sw _, (hd, tl, e) => some (hd, tl, !e)
  | .endL p, (hd, tl, e) => (stripL p hd).map (fun hd' => (hd', tl, e))
  | .endR q, (hd, tl, e) =>
      match tl, e with
      | c :: tl', false => if c = q then some (hd, tl', false) else none
      | _, _ => none
  | .keep new, (hd, tl, e) =>
      if new.all (fun w => Wire.d w == e) then some (hd, (wtargets new).reverse ++ tl, e)
      else none
  | .flip w, (hd, tl, e) => if Wire.d w = e then some (hd, w.2 :: tl, !e) else none
  | .obs w₁ w₂, (hd, tl, e) =>
      if Wire.d w₁ = e ∧ Wire.d w₂ = !e then some (hd, w₂.2 :: w₁.2 :: tl, !e) else none

/-- The check of a list of elementary operations. -/
def xtcheck : List XOp → List Bool × List Bool × Bool → Option (List Bool × List Bool × Bool)
  | [], s => some s
  | o :: os, s => (o.tcheck s).bind (xtcheck os)

theorem XOp.lift (o : XOp) (hd tl : List Bool) (e : Bool) (hd' tl' : List Bool) (e' : Bool)
    (h : o.tcheck (hd, tl, e) = some (hd', tl', e')) (mid : List Bool) (ws : List Wire)
    (ht : wtargets ws = hd ++ (mid ++ tl.reverse)) (x' : List Bool)
    (hrel : o.plain.Rel (wbits ws) x') :
    ∃ ws' g l, XStep o (ws, e) (ws', e') g l ∧ wbits ws' = x' ∧
      wtargets ws' = hd' ++ (mid ++ tl'.reverse) := by
  cases o with
  | sw b =>
    simp only [XOp.tcheck, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨pre, post, h1, rfl⟩ := hrel
    obtain ⟨wpre, wrest, rfl, hpre, hrest⟩ := split_bits ws pre (b :: post) h1
    obtain ⟨w, wpost, rfl, hw, hpost⟩ := List.map_eq_cons_iff.mp hrest
    have hbits : wbits (wpre ++ w :: wflip wpost) = pre ++ b :: post.map not := by
      rw [wbits_append, hpre]
      simp only [wbits, List.map_cons, hw]
      rw [show List.map Prod.fst (wflip wpost) = wbits (wflip wpost) from rfl, wbits_wflip,
        show wbits wpost = post from hpost]
    have htar : wtargets (wpre ++ w :: wflip wpost) = hd ++ (mid ++ tl.reverse) := by
      rw [← ht]
      simp only [wtargets, List.map_append, List.map_cons]
      rw [show List.map Prod.snd (wflip wpost) = wtargets (wflip wpost) from rfl,
        wtargets_wflip]
      rfl
    by_cases hb : Wire.d w = nextD wpost e
    · exact ⟨_, 1, 0, .swBad b wpre w wpost e hw hb, hbits, htar⟩
    · exact ⟨_, 0, 1, .swGood b wpre w wpost e hw hb, hbits, htar⟩
  | endL p =>
    simp only [XOp.tcheck, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨hd₁, hstrip, rfl, rfl, rfl⟩ := h
    rw [stripL_eq_some] at hstrip
    subst hstrip
    have hrel' : wbits ws = p ++ x' := hrel
    obtain ⟨w₁, w₂, rfl, h1, h2⟩ := split_bits ws p x' hrel'
    rw [wtargets_append, List.append_assoc] at ht
    have hlen : (wtargets w₁).length = p.length := by
      rw [wtargets_length, ← wbits_length, h1]
    obtain ⟨ht1, ht2⟩ := List.append_inj ht hlen
    rw [eq_wdiag w₁ p h1 ht1]
    exact ⟨w₂, 0, 0, .endL p w₂ e, h2, ht2⟩
  | endR q =>
    simp only [XOp.tcheck] at h
    cases tl with
    | nil => simp at h
    | cons c tl₁ =>
      cases e with
      | true => simp at h
      | false =>
        simp only at h
        by_cases hc : c = q
        · rw [ite_eq_left hc] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          subst hc
          have hrel' : wbits ws = x' ++ [c] := hrel
          obtain ⟨w₁, w₂, rfl, h1, h2⟩ := split_bits ws x' [c] hrel'
          obtain ⟨w, rest, rfl, hw, hrest⟩ := List.map_eq_cons_iff.mp h2
          have hnil : rest = [] := by simpa using hrest
          subst hnil
          rw [wtargets_append, List.reverse_cons, ← List.append_assoc, ← List.append_assoc] at ht
          have hlen : (wtargets [w]).length = [c].length := rfl
          obtain ⟨ht1, ht2⟩ := List.append_inj' ht hlen
          have hw2 : w.2 = c := by simpa [wtargets] using ht2
          have hweq : w = (c, c) := Prod.ext hw hw2
          subst hweq
          refine ⟨w₁, 0, 0, .endR c w₁, h1, ?_⟩
          rw [ht1, List.append_assoc]
        · rw [ite_eq_right hc] at h
          simp at h
  | keep new =>
    simp only [XOp.tcheck] at h
    by_cases hall : new.all (fun w => Wire.d w == e) = true
    · rw [ite_eq_left hall] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hrel' : x' = wbits ws ++ wbits new := hrel
      refine ⟨ws ++ new, 0, 0, .keep new ws e ?_, ?_, ?_⟩
      · intro w hw
        have := List.all_eq_true.mp hall w hw
        simpa using this
      · rw [hrel', wbits_append]
      · rw [wtargets_append, ht]
        simp [List.append_assoc]
    · rw [ite_eq_right hall] at h
      simp at h
  | flip w =>
    simp only [XOp.tcheck] at h
    by_cases hd₀ : w.d = e
    · rw [ite_eq_left hd₀] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hrel' : x' = wbits ws ++ [w.1] := hrel
      refine ⟨ws ++ [w], 1, 0, .flip w ws e hd₀, ?_, ?_⟩
      · rw [hrel', wbits_append]; rfl
      · rw [wtargets_append, ht]
        simp [wtargets, List.append_assoc]
    · rw [ite_eq_right hd₀] at h
      simp at h
  | obs w₁ w₂ =>
    simp only [XOp.tcheck] at h
    by_cases hd₀ : w₁.d = e ∧ w₂.d = !e
    · rw [ite_eq_left hd₀] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hrel' : x' = wbits ws ++ [w₁.1, w₂.1] := hrel
      refine ⟨ws ++ [w₁, w₂], 1, 0, .obs w₁ w₂ ws e hd₀.1 hd₀.2, ?_, ?_⟩
      · rw [hrel', wbits_append]; rfl
      · rw [wtargets_append, ht]
        simp [wtargets, List.append_assoc]
    · rw [ite_eq_right hd₀] at h
      simp at h

/-- A word run of elementary operations whose targets fit is an annotated run. -/
theorem xlift (os : List XOp) : ∀ (hd tl : List Bool) (e : Bool) (hd' tl' : List Bool)
    (e' : Bool), xtcheck os (hd, tl, e) = some (hd', tl', e') → ∀ (mid : List Bool)
    (ws : List Wire), wtargets ws = hd ++ (mid ++ tl.reverse) → ∀ (x' : List Bool),
    ORun (os.map XOp.plain) (wbits ws) x' →
    ∃ ws' g l, XRun os (ws, e) (ws', e') g l ∧ wbits ws' = x' ∧
      wtargets ws' = hd' ++ (mid ++ tl'.reverse) := by
  induction os with
  | nil =>
    intro hd tl e hd' tl' e' h mid ws ht x' hrun
    simp only [xtcheck, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    cases hrun
    exact ⟨ws, 0, 0, .nil _, rfl, ht⟩
  | cons o os ih =>
    intro hd tl e hd' tl' e' h mid ws ht x' hrun
    simp only [xtcheck, Option.bind_eq_some_iff] at h
    obtain ⟨⟨hd₁, tl₁, e₁⟩, h1, h2⟩ := h
    cases hrun with
    | cons first rest =>
      obtain ⟨ws₁, g, l, hstep, hb, ht₁⟩ := o.lift hd tl e hd₁ tl₁ e₁ h1 mid ws ht _ first
      rw [← hb] at rest
      obtain ⟨ws', g', l', hrun', hb', ht'⟩ := ih hd₁ tl₁ e₁ hd' tl' e' h2 mid ws₁ ht₁ x' rest
      exact ⟨ws', g + g', l + l', .cons hstep hrun', hb', ht'⟩

/-! ## The check for a word whose targets are all known -/

/-- The check of an elementary operation on a word whose targets are all known. -/
def XOp.tcheck0 (o : XOp) (s : List Bool × Bool) : Option (List Bool × Bool) :=
  (o.tcheck (s.1, [], s.2)).map (fun r => (r.1 ++ r.2.1.reverse, r.2.2))

/-- The check of a list of elementary operations on a word whose targets are all known. -/
def xtcheck0 : List XOp → List Bool × Bool → Option (List Bool × Bool)
  | [], s => some s
  | o :: os, s => (o.tcheck0 s).bind (xtcheck0 os)

/-- A word run of elementary operations on a word whose targets are all known and fit is an
annotated run. -/
theorem xlift0 (os : List XOp) : ∀ (ts : List Bool) (e : Bool) (ts' : List Bool) (e' : Bool),
    xtcheck0 os (ts, e) = some (ts', e') → ∀ (ws : List Wire), wtargets ws = ts →
    ∀ (x' : List Bool), ORun (os.map XOp.plain) (wbits ws) x' →
    ∃ ws' g l, XRun os (ws, e) (ws', e') g l ∧ wbits ws' = x' ∧ wtargets ws' = ts' := by
  induction os with
  | nil =>
    intro ts e ts' e' h ws ht x' hrun
    simp only [xtcheck0, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases hrun
    exact ⟨ws, 0, 0, .nil _, rfl, ht⟩
  | cons o os ih =>
    intro ts e ts' e' h ws ht x' hrun
    simp only [xtcheck0, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ts₁, e₁⟩, h1, h2⟩ := h
    simp only [XOp.tcheck0, Option.map_eq_some_iff, Prod.mk.injEq] at h1
    obtain ⟨⟨hd₁, tl₁, e₁'⟩, h1, rfl, rfl⟩ := h1
    cases hrun with
    | cons first rest =>
      obtain ⟨ws₁, g, l, hstep, hb, ht₁⟩ :=
        o.lift ts [] e hd₁ tl₁ e₁' h1 [] ws (by rw [ht]; simp) _ first
      rw [← hb] at rest
      obtain ⟨ws', g', l', hrun', hb', ht'⟩ :=
        ih (hd₁ ++ tl₁.reverse) e₁' ts' e' h2 ws₁ (by rw [ht₁]; simp) x' rest
      exact ⟨ws', g + g', l + l', .cons hstep hrun', hb', ht'⟩

/-- The check of an annotated operation. A join needs the accounting bit `0` and outputs of
the length of their targets. A cut needs the accounting bit `0`, known targets of the piece
that fit its list and are used up by it, and four targets `0` after the piece. -/
def AOp.tcheck : AOp → List Bool × List Bool × Bool → Option (List Bool × List Bool × Bool)
  | .elem o, s => o.tcheck s
  | .join C τ _, (hd, tl, e) =>
      if e = false ∧ (reach C [[]]).all (fun t => t.length == τ.length) = true then
        some (hd, τ.reverse ++ ([false, false, false, false] ++ tl), false)
      else none
  | .cut τ n, (hd, tl, e) =>
      if e = false ∧ n + 4 ≤ hd.length ∧
          (hd.drop n).take 4 = [false, false, false, false] then
        match xtcheck0 τ (hd.take n, false) with
        | some ([], false) => some (hd.drop (n + 4), tl, false)
        | _ => none
      else none

/-- The check of a list of annotated operations. -/
def atcheck : List AOp → List Bool × List Bool × Bool → Option (List Bool × List Bool × Bool)
  | [], s => some s
  | o :: os, s => (o.tcheck s).bind (atcheck os)

theorem AOp.lift (o : AOp) (hd tl : List Bool) (e : Bool) (hd' tl' : List Bool) (e' : Bool)
    (h : o.tcheck (hd, tl, e) = some (hd', tl', e')) (mid : List Bool) (ws : List Wire)
    (ht : wtargets ws = hd ++ (mid ++ tl.reverse)) (x' : List Bool)
    (hrel : o.plain.Rel (wbits ws) x') :
    ∃ ws' g l, AOpStep o (ws, e) (ws', e') g l ∧ wbits ws' = x' ∧
      wtargets ws' = hd' ++ (mid ++ tl'.reverse) := by
  cases o with
  | elem o =>
    obtain ⟨ws', g, l, hstep, hb, ht'⟩ := o.lift hd tl e hd' tl' e' h mid ws ht x' hrel
    exact ⟨ws', g, l, .elem hstep, hb, ht'⟩
  | join C τ cands =>
    simp only [AOp.tcheck] at h
    by_cases hc : e = false ∧ (reach C [[]]).all (fun t => t.length == τ.length) = true
    · rw [ite_eq_left hc] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨rfl, hall⟩ := hc
      obtain ⟨t, hrun, rfl⟩ := hrel
      have hlen : t.length = τ.length := by
        have := List.all_eq_true.mp hall t ((mem_reach C [[]] t).mpr ⟨[], by simp, hrun⟩)
        simpa using this
      refine ⟨ws ++ (sp4 ++ t.zip τ), _, 0, .join C τ cands t ws hrun hlen, ?_, ?_⟩
      · rw [wbits_append, wbits_append, wbits_zip t τ hlen]; rfl
      · rw [wtargets_append, wtargets_append, wtargets_zip t τ hlen, ht]
        simp [wtargets, sp4, List.append_assoc]
    · rw [ite_eq_right hc] at h
      simp at h
  | cut τ n =>
    simp only [AOp.tcheck] at h
    by_cases hc : e = false ∧ n + 4 ≤ hd.length ∧
        (hd.drop n).take 4 = [false, false, false, false]
    · rw [ite_eq_left hc] at h
      obtain ⟨rfl, hlen, hfour⟩ := hc
      -- the check of the piece
      rcases hx : xtcheck0 τ (hd.take n, false) with _ | ⟨tsc, ec⟩
      · rw [hx] at h; simp at h
      · rw [hx] at h
        cases tsc with
        | cons c tsc => simp at h
        | nil =>
          cases ec with
          | true => simp at h
          | false =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨t, htn, hrun, hsplit⟩ := hrel
            -- split the wires like the word
            obtain ⟨wt, wrest, rfl, hbt, hbrest⟩ := split_bits ws t _ hsplit
            obtain ⟨w4, wx, rfl, hb4, hbx⟩ :=
              split_bits wrest [false, false, false, false] x' hbrest
            have hwt : wt.length = n := by rw [← wbits_length, hbt]; exact htn
            have hw4 : w4.length = 4 := by rw [← wbits_length, hb4]; rfl
            -- split the targets in the same way
            have hsplit_hd' : hd.drop n = (hd.drop n).take 4 ++ hd.drop (n + 4) := by
              have := List.take_append_drop 4 (hd.drop n)
              rw [List.drop_drop] at this
              exact this.symm
            rw [wtargets_append, wtargets_append] at ht
            have ht' : wtargets wt ++ (wtargets w4 ++ wtargets wx) =
                hd.take n ++
                  ((hd.drop n).take 4 ++ (hd.drop (n + 4) ++ (mid ++ tl.reverse))) := by
              rw [ht]
              conv => lhs; rw [← List.take_append_drop n hd, hsplit_hd']
              simp [List.append_assoc]
            have hl1 : (wtargets wt).length = (hd.take n).length := by
              rw [wtargets_length, hwt, List.length_take]; omega
            obtain ⟨e1, e2⟩ := List.append_inj ht' hl1
            have hl2 : (wtargets w4).length = ((hd.drop n).take 4).length := by
              rw [wtargets_length, hw4, hfour]; rfl
            obtain ⟨e3, e4⟩ := List.append_inj e2 hl2
            have hw4eq : w4 = sp4 := by
              have := eq_wdiag w4 [false, false, false, false] hb4 (by rw [e3, hfour])
              rw [this]; rfl
            subst hw4eq
            -- the run of the piece
            rw [← hbt] at hrun
            obtain ⟨wc, g, l, hxrun, hbc, _⟩ :=
              xlift0 τ (hd.take n) false [] false hx wt e1 [] hrun
            have hwc : wc = [] := by
              have : wc.length = 0 := by rw [← wbits_length, hbc]; rfl
              exact List.eq_nil_of_length_eq_zero this
            subst hwc
            exact ⟨wx, g, l, .cut τ n wt wx g l hwt hxrun, hbx, e4⟩
    · rw [ite_eq_right hc] at h
      simp at h

/-- **Lifting.** A word run of the plain operations whose targets fit is an annotated run with
the same bits. -/
theorem alift (os : List AOp) : ∀ (hd tl : List Bool) (e : Bool) (hd' tl' : List Bool)
    (e' : Bool), atcheck os (hd, tl, e) = some (hd', tl', e') → ∀ (mid : List Bool)
    (ws : List Wire), wtargets ws = hd ++ (mid ++ tl.reverse) → ∀ (x' : List Bool),
    GRun (os.map AOp.plain) (wbits ws) x' →
    ∃ ws' g l, ARun os (ws, e) (ws', e') g l ∧ wbits ws' = x' ∧
      wtargets ws' = hd' ++ (mid ++ tl'.reverse) := by
  induction os with
  | nil =>
    intro hd tl e hd' tl' e' h mid ws ht x' hrun
    simp only [atcheck, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    cases hrun
    exact ⟨ws, 0, 0, .nil _, rfl, ht⟩
  | cons o os ih =>
    intro hd tl e hd' tl' e' h mid ws ht x' hrun
    simp only [atcheck, Option.bind_eq_some_iff] at h
    obtain ⟨⟨hd₁, tl₁, e₁⟩, h1, h2⟩ := h
    cases hrun with
    | cons first rest =>
      obtain ⟨ws₁, g, l, hstep, hb, ht₁⟩ := o.lift hd tl e hd₁ tl₁ e₁ h1 mid ws ht _ first
      rw [← hb] at rest
      obtain ⟨ws', g', l', hrun', hb', ht'⟩ := ih hd₁ tl₁ e₁ hd' tl' e' h2 mid ws₁ ht₁ x' rest
      exact ⟨ws', g + g', l + l', .cons hstep hrun', hb', ht'⟩

/-! ## The leftmost wire -/

theorem XStep.first {o : XOp} {s s' : List Wire × Bool} {g l : Nat} (h : XStep o s s' g l)
    (x : Wire) (ws : List Wire) (hs : s.1 = x :: ws) :
    x.d = false ∨ ∃ ws', s'.1 = x :: ws' := by
  cases h with
  | swGood b pre w post e hb hbrk =>
    right
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hs
      exact ⟨wflip post, by simp [hs.1]⟩
    | cons p pre =>
      simp only [List.cons_append, List.cons.injEq] at hs
      exact ⟨pre ++ w :: wflip post, by simp [hs.1]⟩
  | swBad b pre w post e hb hbrk =>
    right
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hs
      exact ⟨wflip post, by simp [hs.1]⟩
    | cons p pre =>
      simp only [List.cons_append, List.cons.injEq] at hs
      exact ⟨pre ++ w :: wflip post, by simp [hs.1]⟩
  | endL p ws₀ e =>
    cases p with
    | nil => right; exact ⟨ws, by simpa [wdiag] using hs⟩
    | cons c p =>
      left
      simp only [wdiag, List.map_cons, List.cons_append, List.cons.injEq] at hs
      rw [← hs.1]
      simp [Wire.d]
  | endR q ws₀ =>
    cases ws₀ with
    | nil =>
      left
      simp only [List.nil_append, List.cons.injEq] at hs
      rw [← hs.1]
      simp [Wire.d]
    | cons y ws₀ =>
      right
      simp only [List.cons_append, List.cons.injEq] at hs
      exact ⟨ws₀, by simp [hs.1]⟩
  | keep new ws₀ e h => right; exact ⟨ws ++ new, by simp only at hs ⊢; rw [hs]; rfl⟩
  | flip w ws₀ e h => right; exact ⟨ws ++ [w], by simp only at hs ⊢; rw [hs]; rfl⟩
  | obs w₁ w₂ ws₀ e h₁ h₂ => right; exact ⟨ws ++ [w₁, w₂], by simp only at hs ⊢; rw [hs]; rfl⟩

/-- In a run of elementary operations, the leftmost wire stays the leftmost wire with its bit,
or it has the difference `0`. -/
theorem XRun.first {os : List XOp} {s s' : List Wire × Bool} {g l : Nat}
    (h : XRun os s s' g l) : ∀ (x : Wire) (ws : List Wire), s.1 = x :: ws →
      x.d = false ∨ ∃ ws', s'.1 = x :: ws' := by
  induction h with
  | nil s => intro x ws hs; exact Or.inr ⟨ws, hs⟩
  | cons first _ ih =>
    intro x ws hs
    rcases first.first x ws hs with h | ⟨ws₁, h⟩
    · exact Or.inl h
    · exact ih x ws₁ h

theorem AOpStep.first {o : AOp} {s s' : List Wire × Bool} {g l : Nat} (h : AOpStep o s s' g l)
    (x : Wire) (ws : List Wire) (hs : s.1 = x :: ws) :
    x.d = false ∨ ∃ ws', s'.1 = x :: ws' := by
  cases h with
  | elem h => exact h.first x ws hs
  | join C τ cands t ws₀ ht hlen =>
    right
    exact ⟨ws ++ (sp4 ++ t.zip τ), by simp only at hs ⊢; rw [hs]; rfl⟩
  | cut τ n t ws₀ g l hn hrun =>
    left
    cases t with
    | nil =>
      simp only [List.nil_append, sp4, List.cons_append, List.cons.injEq] at hs
      rw [← hs.1]; rfl
    | cons y t =>
      simp only [List.cons_append, List.cons.injEq] at hs
      rcases hrun.first y t rfl with h | ⟨ws', h⟩
      · rw [← hs.1]; exact h
      · simp at h

/-- **The leftmost wire.** In a run, the leftmost wire stays the leftmost wire with its bit, or
it has the difference `0`. -/
theorem ARun.first {os : List AOp} {s s' : List Wire × Bool} {g l : Nat}
    (h : ARun os s s' g l) : ∀ (x : Wire) (ws : List Wire), s.1 = x :: ws →
      x.d = false ∨ ∃ ws', s'.1 = x :: ws' := by
  induction h with
  | nil s => intro x ws hs; exact Or.inr ⟨ws, hs⟩
  | cons first _ ih =>
    intro x ws hs
    rcases first.first x ws hs with h | ⟨ws₁, h⟩
    · exact Or.inl h
    · exact ih x ws₁ h

end Tiling
