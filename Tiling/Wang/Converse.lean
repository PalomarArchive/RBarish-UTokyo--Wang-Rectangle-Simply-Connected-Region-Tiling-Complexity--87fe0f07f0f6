module

public import Tiling.Wang.Program
import Lean.Elab.Tactic.Omega

/-!
# From a word run to a run on items

A word run of the operations of a program from the single wire `0` to the single wire `0` is
lifted to an annotated run. Its count is `0` at both ends, and for a program whose items have
the right kinds the least gains of the gadgets add up to the number of their switches.
Therefore the run is efficient, and so are its parts. An efficient run of a gadget on a word
of blocks ends with the word of blocks that the step prescribes; hence the word run follows a
run of the program on items.
-/

@[expose] public section

namespace Tiling

/-! ## Inversion of annotated runs -/

theorem arun_nil_inv {s s' : List Wire × Bool} {g l : Nat} (h : ARun [] s s' g l) : s' = s := by
  cases h; rfl

theorem arun_cons_inv {o : AOp} {os : List AOp} {s s'' : List Wire × Bool} {G L : Nat}
    (h : ARun (o :: os) s s'' G L) :
    ∃ s' g l g' l', AOpStep o s s' g l ∧ ARun os s' s'' g' l' := by
  cases h with
  | cons first rest => exact ⟨_, _, _, _, _, first, rest⟩

theorem astep_join_inv {C : List Op} {τ : List Bool} {cands : List (List Bool)}
    {s s' : List Wire × Bool} {g l : Nat} (h : AOpStep (.join C τ cands) s s' g l) :
    ∃ t, ORun C [] t ∧ t.length = τ.length ∧ s' = (s.1 ++ (sp4 ++ t.zip τ), false) := by
  cases h with
  | join C τ cands t ws ht hlen => exact ⟨t, ht, hlen, rfl⟩

theorem astep_keep_inv {new : List Wire} {s s' : List Wire × Bool} {g l : Nat}
    (h : AOpStep (.elem (.keep new)) s s' g l) : s' = (s.1 ++ new, s.2) := by
  cases h with
  | elem hx =>
    cases hx with
    | keep new ws e h => rfl

theorem astep_endL_inv {p : List Bool} {s s' : List Wire × Bool} {g l : Nat}
    (h : AOpStep (.elem (.endL p)) s s' g l) : s.1 = wdiag p ++ s'.1 ∧ s'.2 = s.2 := by
  cases h with
  | elem hx =>
    cases hx with
    | endL p ws e => exact ⟨rfl, rfl⟩

theorem astep_cut_inv {τ : List XOp} {n : Nat} {s s' : List Wire × Bool} {g l : Nat}
    (h : AOpStep (.cut τ n) s s' g l) :
    ∃ t, t.length = n ∧ s.1 = t ++ (sp4 ++ s'.1) ∧ s'.2 = false ∧
      ORun (τ.map XOp.plain) (wbits t) [] := by
  cases h with
  | cut τ n t ws g l hn hrun => exact ⟨t, hn, rfl, rfl, hrun.plain⟩

/-- Every run of the appending gadget appends a block. -/
theorem arun_gApp {ws : List Wire} {s' : List Wire × Bool} {g l : Nat}
    (h : ARun gApp (ws, false) s' g l) : ∃ x, s' = (ws ++ blockW x, false) := by
  have h' : ARun [AOp.join sourcePatch tb4 [sig false, sig true], AOp.elem (.keep sp4)]
      (ws, false) s' g l := h
  obtain ⟨s₁, _, _, _, _, h1, hrest⟩ := arun_cons_inv h'
  obtain ⟨t, ht, _, rfl⟩ := astep_join_inv h1
  obtain ⟨s₂, _, _, _, _, h2, hrest⟩ := arun_cons_inv hrest
  have e2 := astep_keep_inv h2
  have e3 := arun_nil_inv hrest
  rw [e3, e2]
  rcases source_outputs t ((mem_reach _ _ _).mpr ⟨[], by simp, ht⟩) with rfl | rfl
  · exact ⟨false, by simp [blockW, List.append_assoc]⟩
  · exact ⟨true, by simp [blockW, List.append_assoc]⟩

/-- Every run of a match gadget removes the piece, and the list of the gadget has a run on the
bits of the piece. -/
theorem arun_gMatch {long b : Bool} {pre rest : List Wire} {s₁ : List Wire × Bool} {g l : Nat}
    (hlen : pre.length = pieceLen long)
    (h : ARun (gMatch long b) (sp4 ++ (pre ++ (sp4 ++ rest)), false) s₁ g l) :
    s₁ = (rest, false) ∧ ORun ((tauMatch long b).map XOp.plain) (wbits pre) [] := by
  have h' : ARun [AOp.elem (.endL [false, false, false, false]),
      AOp.cut (tauMatch long b) (pieceLen long)] (sp4 ++ (pre ++ (sp4 ++ rest)), false) s₁ g l := h
  obtain ⟨sa, _, _, _, _, h1, hrest⟩ := arun_cons_inv h'
  obtain ⟨e1, e2⟩ := astep_endL_inv h1
  obtain ⟨sb, _, _, _, _, h2, hrest⟩ := arun_cons_inv hrest
  obtain ⟨t, ht, e3, e4, hrun⟩ := astep_cut_inv h2
  have e5 := arun_nil_inv hrest
  rw [e5]
  have e1' : pre ++ (sp4 ++ rest) = sa.1 := List.append_cancel_left (as := sp4) e1
  rw [← e1'] at e3
  obtain ⟨e6, e7⟩ := List.append_inj e3 (by rw [hlen, ht])
  have e8 : rest = sb.1 := List.append_cancel_left e7
  subst e6
  exact ⟨Prod.ext e8.symm e4, hrun⟩

/-! ## Targets and lifting -/

/-- The targets of a word of blocks whose items have the kinds `sh`. -/
def shapeT (sh : List Bool) : List Bool := sh.flatMap (fun k => if k then tP else tB)

theorem shapeT_append (a b : List Bool) : shapeT (a ++ b) = shapeT a ++ shapeT b := by
  simp [shapeT]

theorem shapeT_cons_false (sh : List Bool) : shapeT (false :: sh) = tB ++ shapeT sh := by
  simp [shapeT]

theorem shapeT_cons_true (sh : List Bool) : shapeT (true :: sh) = tP ++ shapeT sh := by
  simp [shapeT]

theorem shapeT_nil : shapeT [] = [] := rfl

theorem wtargets_cleanW (s : List Item) : wtargets (cleanW s) = shapeT (s.map Item.kind) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [cleanW_cons, wtargets_append, ih]
    cases i with
    | one x =>
      rw [List.map_cons, show Item.kind (.one x) = false from rfl, shapeT_cons_false]
      exact congrArg (· ++ _) (wtargets_blockW x)
    | two x =>
      rw [List.map_cons, show Item.kind (.two x) = true from rfl, shapeT_cons_true]
      exact congrArg (· ++ _) (wtargets_pblockW x)

/-- A word run of a gadget whose targets fit is an annotated run: the gadget uses up the
targets `hd` at the left end and leaves the targets `tl` at the right end. -/
theorem lift_gadget (G : List AOp) (hd tl : List Bool)
    (hchk : atcheck G (hd, [], false) = some ([], tl.reverse, false))
    (mid : List Bool) (ws : List Wire) (ht : wtargets ws = hd ++ mid) (x' : List Bool)
    (hrun : GRun (G.map AOp.plain) (wbits ws) x') :
    ∃ ws' g l, ARun G (ws, false) (ws', false) g l ∧ wbits ws' = x' ∧
      wtargets ws' = mid ++ tl := by
  obtain ⟨ws', g, l, h1, h2, h3⟩ :=
    alift G hd [] false [] tl.reverse false hchk mid ws (by rw [ht]; simp) x' hrun
  exact ⟨ws', g, l, h1, h2, by rw [h3]; simp⟩

theorem lift_step (σ : MStep) (sh sh' : List Bool) (hs : SRule σ sh sh') (ws : List Wire)
    (ht : wtargets ws = shapeT sh) (x' : List Bool)
    (hrun : GRun (σ.ops.map AOp.plain) (wbits ws) x') :
    ∃ ws' g l, ARun σ.ops (ws, false) (ws', false) g l ∧ wbits ws' = x' ∧
      wtargets ws' = shapeT sh' := by
  cases hs with
  | app sh =>
    obtain ⟨ws', g, l, h1, h2, h3⟩ :=
      lift_gadget gApp [] tB atcheck_gApp (shapeT sh) ws (by simpa using ht) x' hrun
    exact ⟨ws', g, l, h1, h2, by rw [h3, shapeT_append, shapeT_cons_false, shapeT_nil]; simp⟩
  | rot sh =>
    obtain ⟨ws', g, l, h1, h2, h3⟩ :=
      lift_gadget gRot tB tB atcheck_gRot (shapeT sh) ws (by rw [ht, shapeT_cons_false]) x' hrun
    exact ⟨ws', g, l, h1, h2, by rw [h3, shapeT_append, shapeT_cons_false, shapeT_nil]; simp⟩
  | rot2 sh =>
    obtain ⟨ws', g, l, h1, h2, h3⟩ :=
      lift_gadget gRotPair tP (tB ++ tB) atcheck_gRotPair (shapeT sh) ws
        (by rw [ht, shapeT_cons_true]) x' hrun
    exact ⟨ws', g, l, h1, h2, by
      rw [h3, shapeT_append, shapeT_cons_false, shapeT_cons_false, shapeT_nil]; simp⟩
  | dup sh =>
    obtain ⟨ws', g, l, h1, h2, h3⟩ :=
      lift_gadget gDup tB tP atcheck_gDup (shapeT sh) ws (by rw [ht, shapeT_cons_false]) x' hrun
    exact ⟨ws', g, l, h1, h2, by rw [h3, shapeT_append, shapeT_cons_true, shapeT_nil]; simp⟩
  | matTwo b _ =>
    obtain ⟨ws', g, l, h1, h2, h3⟩ :=
      lift_gadget (gMatch false b) (tB ++ tB) [] (atcheck_gMatch_two b) (shapeT sh') ws
        (by rw [ht, shapeT_cons_false, shapeT_cons_false, List.append_assoc]) x' hrun
    exact ⟨ws', g, l, h1, h2, by rw [h3]; simp⟩
  | matThree b _ =>
    obtain ⟨ws', g, l, h1, h2, h3⟩ :=
      lift_gadget (gMatch true b) (tB ++ (tB ++ tB)) [] (atcheck_gMatch_three b) (shapeT sh') ws
        (by rw [ht, shapeT_cons_false, shapeT_cons_false, shapeT_cons_false]
            simp only [List.append_assoc]) x' hrun
    exact ⟨ws', g, l, h1, h2, by rw [h3]; simp⟩

theorem lift_body (P : List MStep) : ∀ (sh sh' : List Bool), SRuns P sh sh' →
    ∀ (ws : List Wire), wtargets ws = shapeT sh → ∀ (x' : List Bool),
    GRun ((bodyOps P).map AOp.plain) (wbits ws) x' →
    ∃ ws' g l, ARun (bodyOps P) (ws, false) (ws', false) g l ∧ wbits ws' = x' ∧
      wtargets ws' = shapeT sh' := by
  induction P with
  | nil =>
    intro sh sh' hs ws ht x' hrun
    cases hs
    cases hrun
    exact ⟨ws, 0, 0, .nil _, rfl, ht⟩
  | cons σ P ih =>
    intro sh sh' hs ws ht x' hrun
    cases hs with
    | cons first rest =>
      rw [bodyOps_cons, map_plain_append, grun_append_iff] at hrun
      obtain ⟨y, hr1, hr2⟩ := hrun
      obtain ⟨ws₁, g, l, h1, h2, h3⟩ := lift_step σ _ _ first ws ht y hr1
      rw [← h2] at hr2
      obtain ⟨ws', g', l', h1', h2', h3'⟩ := ih _ _ rest ws₁ h3 x' hr2
      rw [bodyOps_cons]
      exact ⟨ws', g + g', l + l', h1.append h1', h2', h3'⟩

set_option maxRecDepth 100000 in
theorem atcheck_start : atcheck startOps ([false], [], false) = some ([], tB.reverse, false) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem atcheck_endApp :
    atcheck endAppOps ([], [], false) = some ([], (tB ++ [false]).reverse, false) := by
  decide +kernel

/-- **Lifting a complete run.** A word run of the operations of a program whose items have
the right kinds is an annotated run between single wires with the target `0`. -/
theorem lift_prog (P : List MStep) (hP : SRuns P [false] [false])
    (hrun : GRun ((progOps P).map AOp.plain) [false] [false]) :
    ∃ g l, ARun (progOps P) ([(false, false)], false) ([(false, false)], false) g l := by
  unfold progOps endOps at hrun ⊢
  rw [map_plain_append, map_plain_append, map_plain_append, grun_append_iff] at hrun
  obtain ⟨y₁, hr1, hrun⟩ := hrun
  rw [grun_append_iff] at hrun
  obtain ⟨y₂, hr2, hrun⟩ := hrun
  rw [grun_append_iff] at hrun
  obtain ⟨y₃, hr3, hr4⟩ := hrun
  obtain ⟨ws₁, g₁, l₁, h1, hb1, ht1⟩ :=
    lift_gadget startOps [false] tB atcheck_start [] [(false, false)] rfl y₁ hr1
  rw [← hb1] at hr2
  obtain ⟨ws₂, g₂, l₂, h2, hb2, ht2⟩ :=
    lift_body P [false] [false] hP ws₁ (by rw [ht1]; rfl) y₂ hr2
  rw [← hb2] at hr3
  obtain ⟨ws₃, g₃, l₃, h3, hb3, ht3⟩ :=
    lift_gadget endAppOps [] (tB ++ [false]) atcheck_endApp tB ws₂ (by rw [ht2]; rfl) y₃ hr3
  rw [← hb3] at hr4
  obtain ⟨ws₄, g₄, l₄, h4, hb4, ht4⟩ :=
    lift_gadget (gMatch false true) (tB ++ tB) [] (atcheck_gMatch_two true) [false] ws₃
      (by rw [ht3]; simp) [false] hr4
  have hws₄ : ws₄ = [(false, false)] := eq_wdiag ws₄ [false] hb4 (by rw [ht4]; rfl)
  subst hws₄
  exact ⟨_, _, h1.append (h2.append (h3.append h4))⟩

/-! ## The least gains add up to the number of switches -/

/-- The number of stored bits of a string of items with the kinds `sh`. -/
def letters (sh : List Bool) : Nat := (sh.map (fun k => if k then 2 else 1)).sum

theorem letters_append (a b : List Bool) : letters (a ++ b) = letters a + letters b := by
  simp [letters]

theorem count_step (σ : MStep) (sh sh' : List Bool) (hs : SRule σ sh sh') :
    agmin σ.ops + 2 * letters sh = answ σ.ops + 2 * letters sh' := by
  cases hs with
  | app sh =>
    show agmin gApp + _ = answ gApp + _
    rw [agmin_gApp, answ_gApp, letters_append]
    simp [letters]; omega
  | rot sh =>
    show agmin gRot + _ = answ gRot + _
    rw [agmin_gRot, answ_gRot, letters_append]
    simp [letters]; omega
  | rot2 sh =>
    show agmin gRotPair + _ = answ gRotPair + _
    rw [agmin_gRotPair, answ_gRotPair, letters_append]
    simp [letters]; omega
  | dup sh =>
    show agmin gDup + _ = answ gDup + _
    rw [agmin_gDup, answ_gDup, letters_append]
    simp [letters]; omega
  | matTwo b sh =>
    have := agmin_gMatch false b
    show agmin (gMatch false b) + _ = answ (gMatch false b) + _
    simp [letters] at this ⊢; omega
  | matThree b sh =>
    have := agmin_gMatch true b
    show agmin (gMatch true b) + _ = answ (gMatch true b) + _
    simp [letters] at this ⊢; omega

theorem count_body (P : List MStep) : ∀ (sh sh' : List Bool), SRuns P sh sh' →
    agmin (bodyOps P) + 2 * letters sh = answ (bodyOps P) + 2 * letters sh' := by
  induction P with
  | nil =>
    intro sh sh' hs
    cases hs
    rfl
  | cons σ P ih =>
    intro sh sh' hs
    cases hs with
    | cons first rest =>
      have h1 := count_step σ _ _ first
      have h2 := ih _ _ rest
      rw [bodyOps_cons, agmin_append, answ_append]
      omega

theorem count_prog (P : List MStep) (hP : SRuns P [false] [false]) :
    agmin (progOps P) = answ (progOps P) := by
  have h := count_body P _ _ hP
  have hm := agmin_gMatch false true
  unfold progOps endOps endAppOps startOps
  simp only [agmin_append, answ_append, agmin_gApp, answ_gApp]
  have e1 : agmin [AOp.elem (.endL [false])] = 0 := rfl
  have e2 : answ [AOp.elem (.endL [false])] = 0 := rfl
  have e3 : agmin [AOp.elem (.keep [(false, false)])] = 0 := rfl
  have e4 : answ [AOp.elem (.keep [(false, false)])] = 0 := rfl
  rw [e1, e2, e3, e4]
  simp at hm
  omega

/-- **A complete run is efficient.** -/
theorem eff_prog (P : List MStep) (hP : SRuns P [false] [false])
    (hrun : GRun ((progOps P).map AOp.plain) [false] [false]) :
    AEff (progOps P) ([(false, false)], false) ([(false, false)], false) := by
  obtain ⟨g, l, h⟩ := lift_prog P hP hrun
  have hpot := h.pot_eq
  have hb := h.bounds
  have hc := count_prog P hP
  have hg : g = agmin (progOps P) := by simp only at hpot; omega
  have hl : l = answ (progOps P) := by simp only at hpot; omega
  subst hg hl
  exact h

/-! ## Efficient runs follow the program -/

theorem map_kind_cons_false {s : List Item} {sh : List Bool}
    (h : s.map Item.kind = false :: sh) : ∃ x s', s = .one x :: s' ∧ s'.map Item.kind = sh := by
  cases s with
  | nil => simp at h
  | cons i s' =>
    cases i with
    | one x => exact ⟨x, s', rfl, by simpa [Item.kind] using h⟩
    | two x => simp [Item.kind] at h

theorem map_kind_cons_true {s : List Item} {sh : List Bool}
    (h : s.map Item.kind = true :: sh) : ∃ x s', s = .two x :: s' ∧ s'.map Item.kind = sh := by
  cases s with
  | nil => simp at h
  | cons i s' =>
    cases i with
    | one x => simp [Item.kind] at h
    | two x => exact ⟨x, s', rfl, by simpa [Item.kind] using h⟩

theorem wbits_pieceTwo (g₁ g₂ : Bool) :
    wbits ((sig g₁).zip tb4 ++ (sp4 ++ (sp4 ++ (sig g₂).zip tb4))) = pieceTwo g₁ g₂ := by
  cases g₁ <;> cases g₂ <;> rfl

theorem wbits_pieceThree (g₁ g₂ g₃ : Bool) :
    wbits ((sig g₁).zip tb4 ++ (sp4 ++ (sp4 ++ ((sig g₂).zip tb4 ++
      (sp4 ++ (sp4 ++ (sig g₃).zip tb4)))))) = pieceThree g₁ g₂ g₃ := by
  cases g₁ <;> cases g₂ <;> cases g₃ <;> rfl

/-- **An efficient run of a gadget follows its step.** -/
theorem step_fwd (σ : MStep) (s : List Item) (sh' : List Bool)
    (hs : SRule σ (s.map Item.kind) sh') (s₁ : List Wire × Bool)
    (h : AEff σ.ops (cleanW s, false) s₁) :
    ∃ u, IRule σ s u ∧ s₁ = (cleanW u, false) ∧ u.map Item.kind = sh' := by
  generalize hk : s.map Item.kind = sh at hs
  cases hs with
  | app sh =>
    obtain ⟨x, hx⟩ := arun_gApp h
    refine ⟨s ++ [.one x], .app s x, ?_, by simp [hk, Item.kind]⟩
    rw [hx, cleanW_append]
    simp [cleanW, Item.wires]
  | rot sh =>
    obtain ⟨x, s', rfl, hk'⟩ := map_kind_cons_false hk
    rw [cleanW_cons] at h
    have := gadget_sound gRot (fun o ho => (gRot_cand o ho).1) (blockW x) (blockW x)
      (fun m hm => (search_gRot x m hm).2) (cleanW s') (calm_cleanW s') s₁ h
    refine ⟨s' ++ [.one x], .rot x s', ?_, by simp [hk', Item.kind]⟩
    rw [this, cleanW_append]
    simp [cleanW, Item.wires]
  | rot2 sh =>
    obtain ⟨x, s', rfl, hk'⟩ := map_kind_cons_true hk
    rw [cleanW_cons] at h
    have := gadget_sound gRotPair (fun o ho => (gRotPair_cand o ho).1) (pblockW x)
      (blockW x ++ blockW x) (fun m hm => (search_gRotPair x m hm).2) (cleanW s')
      (calm_cleanW s') s₁ h
    refine ⟨s' ++ [.one x, .one x], .rot2 x s', ?_, by simp [hk', Item.kind]⟩
    rw [this, cleanW_append]
    simp [cleanW, Item.wires]
  | dup sh =>
    obtain ⟨x, s', rfl, hk'⟩ := map_kind_cons_false hk
    rw [cleanW_cons] at h
    have := gadget_sound gDup (fun o ho => (gDup_cand o ho).1) (blockW x) (pblockW x)
      (fun m hm => (search_gDup x m hm).2) (cleanW s') (calm_cleanW s') s₁ h
    refine ⟨s' ++ [.two x], .dup x s', ?_, by simp [hk', Item.kind]⟩
    rw [this, cleanW_append]
    simp [cleanW, Item.wires]
  | matTwo b sh =>
    obtain ⟨g₁, s', rfl, hk'⟩ := map_kind_cons_false hk
    obtain ⟨g₂, s'', rfl, hk''⟩ := map_kind_cons_false hk'
    have hsplit : cleanW (.one g₁ :: .one g₂ :: s'') =
        sp4 ++ (((sig g₁).zip tb4 ++ (sp4 ++ (sp4 ++ (sig g₂).zip tb4))) ++
          (sp4 ++ cleanW s'')) := by
      simp only [cleanW_cons, Item.wires, blockW, List.append_assoc]
    rw [hsplit] at h
    obtain ⟨e1, hrun⟩ := arun_gMatch (long := false) (by cases g₁ <;> cases g₂ <;> rfl) h
    rw [wbits_pieceTwo] at hrun
    have hb := (match_two b g₁ g₂).mp ((mem_reach _ _ _).mpr ⟨_, List.mem_singleton.mpr rfl, hrun⟩)
    exact ⟨s'', .matTwo b g₁ g₂ s'' hb, e1, hk''⟩
  | matThree b sh =>
    obtain ⟨g₁, s', rfl, hk'⟩ := map_kind_cons_false hk
    obtain ⟨g₂, s'', rfl, hk''⟩ := map_kind_cons_false hk'
    obtain ⟨g₃, s₃, rfl, hk₃⟩ := map_kind_cons_false hk''
    have hsplit : cleanW (.one g₁ :: .one g₂ :: .one g₃ :: s₃) =
        sp4 ++ (((sig g₁).zip tb4 ++ (sp4 ++ (sp4 ++ ((sig g₂).zip tb4 ++
          (sp4 ++ (sp4 ++ (sig g₃).zip tb4)))))) ++ (sp4 ++ cleanW s₃)) := by
      simp only [cleanW_cons, Item.wires, blockW, List.append_assoc]
    rw [hsplit] at h
    obtain ⟨e1, hrun⟩ :=
      arun_gMatch (long := true) (by cases g₁ <;> cases g₂ <;> cases g₃ <;> rfl) h
    rw [wbits_pieceThree] at hrun
    have hb := (match_three b g₁ g₂ g₃).mp
      ((mem_reach _ _ _).mpr ⟨_, List.mem_singleton.mpr rfl, hrun⟩)
    exact ⟨s₃, .matThree b g₁ g₂ g₃ s₃ hb, e1, hk₃⟩

/-- **An efficient run of the operations of the steps follows a run of the program.** -/
theorem body_fwd (P : List MStep) : ∀ (s : List Item) (sh' : List Bool),
    SRuns P (s.map Item.kind) sh' → ∀ (rest : List AOp) (fin : List Wire × Bool),
    AEff (bodyOps P ++ rest) (cleanW s, false) fin →
    ∃ u, IRuns P s u ∧ u.map Item.kind = sh' ∧ AEff rest (cleanW u, false) fin := by
  induction P with
  | nil =>
    intro s sh' hs rest fin h
    generalize hk : s.map Item.kind = sh at hs
    cases hs
    exact ⟨s, .nil s, hk, h⟩
  | cons σ P ih =>
    intro s sh' hs rest fin h
    generalize hk : s.map Item.kind = sh at hs
    cases hs with
    | cons first hrest =>
      subst hk
      rw [bodyOps_cons, List.append_assoc] at h
      obtain ⟨s₁, h1, h2⟩ := AEff.append_inv h
      obtain ⟨u₁, hrule, rfl, hk₁⟩ := step_fwd σ s _ first s₁ h1
      rw [← hk₁] at hrest
      obtain ⟨u, hruns, hku, hfin⟩ := ih u₁ sh' hrest rest fin h2
      exact ⟨u, .cons hrule hruns, hku, hfin⟩

/-- **Word runs of the operations of a program and runs on items.** For a program whose items
have the right kinds, the operations have a word run from the single wire `0` to the single
wire `0` exactly if the program has a run from a single stored bit to a single stored bit. -/
theorem progOps_iff (P : List MStep) (hP : SRuns P [false] [false]) :
    GRun ((progOps P).map AOp.plain) [false] [false] ↔ ∃ x z, IRuns P [.one x] [.one z] := by
  constructor
  · intro hrun
    have heff := eff_prog P hP hrun
    unfold progOps at heff
    obtain ⟨s₁, h1, h2⟩ := AEff.append_inv heff
    unfold startOps at h1
    obtain ⟨s₀, h1a, h1b⟩ := AEff.append_inv h1
    obtain ⟨x, rfl⟩ := arun_gApp h1a
    obtain ⟨s', _, _, _, _, hstep, hnil⟩ := arun_cons_inv h1b
    obtain ⟨e1, e2⟩ := astep_endL_inv hstep
    have e3 := arun_nil_inv hnil
    subst e3
    have hs₁ : s₁ = (cleanW [.one x], false) := by
      refine Prod.ext ?_ e2
      have : ([(false, false)] : List Wire) ++ blockW x = wdiag [false] ++ s₁.1 := e1
      have h' := List.append_cancel_left (as := [(false, false)]) this
      rw [← h']
      simp [cleanW, Item.wires]
    subst hs₁
    obtain ⟨u, hruns, hk, _⟩ := body_fwd P [.one x] [false] hP endOps _ h2
    obtain ⟨z, u', rfl, hk'⟩ := map_kind_cons_false hk
    have hu' : u' = [] := by simpa using hk'
    subst hu'
    exact ⟨x, z, hruns⟩
  · rintro ⟨x, z, h⟩
    exact progOps_real P x z h

end Tiling
