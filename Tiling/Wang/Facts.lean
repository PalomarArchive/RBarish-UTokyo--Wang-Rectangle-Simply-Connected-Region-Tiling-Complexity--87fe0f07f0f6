module

public import Tiling.Wang.Gadgets
import Lean.Elab.Tactic.Omega

/-!
# Facts about the gadgets, found by evaluation

The outputs of the three patches, the least gains and the numbers of switches of the gadgets,
the targets, the efficient runs of the gadgets that move a stored bit, and the runs of the
lists of the match gadgets on the pieces that consist of stored bits.
-/

@[expose] public section

namespace Tiling

/-! ## The patches -/

set_option maxRecDepth 100000 in
/-- The outputs of the first patch are the two stored bits. -/
theorem source_outputs : ∀ t ∈ reach sourcePatch [[]], t = sig false ∨ t = sig true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem source_sig : ∀ x : Bool, sig x ∈ reach sourcePatch [[]] := by decide +kernel

set_option maxRecDepth 100000 in
theorem source_minCost : minCost sourcePatch tb4 = 2 := by decide +kernel

set_option maxRecDepth 100000 in
/-- The outputs of the second patch. -/
theorem move_outputs : ∀ t ∈ reach movePatch [[]], t ∈ moveCands := by decide +kernel

set_option maxRecDepth 100000 in
theorem move_cands : ∀ t ∈ moveCands, t ∈ reach movePatch [[]] ∧ t.length = tm4.length := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem move_minCost : minCost movePatch tm4 = 2 := by decide +kernel

set_option maxRecDepth 100000 in
/-- The outputs of the third patch: all have nine letters, and those of least cost are the two
candidates. -/
theorem copy_outputs : ∀ t ∈ reach copyPatch [[]],
    t.length = tc9.length ∧ (cost tc9 t = 4 → t ∈ copyCands) := by decide +kernel

set_option maxRecDepth 100000 in
theorem copy_cands : ∀ t ∈ copyCands, t ∈ reach copyPatch [[]] := by decide +kernel

set_option maxRecDepth 100000 in
theorem copy_minCost : minCost copyPatch tc9 = 4 := by decide +kernel

/-! ## The joins -/

theorem candOK_move (cands : List (List Bool)) (h : cands = moveCands) :
    (AOp.join movePatch tm4 cands).candOK := by
  subst h
  intro t ht _
  exact move_outputs t ((mem_reach movePatch [[]] t).mpr ⟨[], by simp, ht⟩)

theorem candOK_copy : (AOp.join copyPatch tc9 copyCands).candOK := by
  intro t ht hcost
  rw [copy_minCost] at hcost
  exact (copy_outputs t ((mem_reach copyPatch [[]] t).mpr ⟨[], by simp, ht⟩)).2 hcost

theorem candReal_move : (AOp.join movePatch tm4 moveCands).candReal := by
  intro t ht
  obtain ⟨h1, h2⟩ := move_cands t ht
  obtain ⟨x, hx, hrun⟩ := (mem_reach movePatch [[]] t).mp h1
  simp only [List.mem_singleton] at hx
  subst hx
  exact ⟨hrun, h2⟩

theorem candReal_copy : (AOp.join copyPatch tc9 copyCands).candReal := by
  intro t ht
  have h1 := copy_cands t ht
  obtain ⟨x, hx, hrun⟩ := (mem_reach copyPatch [[]] t).mp h1
  simp only [List.mem_singleton] at hx
  subst hx
  exact ⟨hrun, (copy_outputs t h1).1⟩

theorem gCore_candOK (C : List Op) (τ : List Bool) (cands : List (List Bool)) (mid : List Bool)
    (h : (AOp.join C τ cands).candOK) : ∀ o, o ∈ gCore C τ cands mid → o.candOK := by
  intro o ho
  simp only [gCore, List.mem_cons, List.mem_nil_iff, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h
  all_goals exact True.intro

theorem gCore_candReal (C : List Op) (τ : List Bool) (cands : List (List Bool))
    (mid : List Bool) (h : (AOp.join C τ cands).candReal) :
    ∀ o, o ∈ gCore C τ cands mid → o.candReal := by
  intro o ho
  simp only [gCore, List.mem_cons, List.mem_nil_iff, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h
  all_goals exact True.intro

theorem gRot_cand : ∀ o, o ∈ gRot → o.candOK ∧ o.candReal := by
  intro o ho
  simp only [gRot, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at ho
  rcases ho with rfl | ho | rfl
  · exact ⟨True.intro, True.intro⟩
  · exact ⟨gCore_candOK _ _ _ _ (candOK_move _ rfl) o ho,
      gCore_candReal _ _ _ _ candReal_move o ho⟩
  · exact ⟨True.intro, True.intro⟩

theorem gDup_cand : ∀ o, o ∈ gDup → o.candOK ∧ o.candReal := by
  intro o ho
  simp only [gDup, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at ho
  rcases ho with rfl | ho | rfl
  · exact ⟨True.intro, True.intro⟩
  · exact ⟨gCore_candOK _ _ _ _ candOK_copy o ho, gCore_candReal _ _ _ _ candReal_copy o ho⟩
  · exact ⟨True.intro, True.intro⟩

/-- The two gadgets that take a pair apart, one after the other. -/
def gRotPair : List AOp := gRotFst ++ gRotSnd

theorem gRotPair_cand : ∀ o, o ∈ gRotPair → o.candOK ∧ o.candReal := by
  intro o ho
  simp only [gRotPair, gRotFst, gRotSnd, List.mem_cons, List.mem_append, List.mem_nil_iff,
    or_false] at ho
  rcases ho with (rfl | ho) | ho | rfl
  · exact ⟨True.intro, True.intro⟩
  · exact ⟨gCore_candOK _ _ _ _ (candOK_move _ rfl) o ho,
      gCore_candReal _ _ _ _ candReal_move o ho⟩
  · exact ⟨gCore_candOK _ _ _ _ (candOK_move _ rfl) o ho,
      gCore_candReal _ _ _ _ candReal_move o ho⟩
  · exact ⟨True.intro, True.intro⟩

/-! ## Least gains and numbers of switches -/

theorem agmin_gApp : agmin gApp = 2 := by
  simp [agmin, gApp, AOp.gmin, XOp.gmin, source_minCost]

theorem answ_gApp : answ gApp = 0 := by decide

theorem agmin_gRot : agmin gRot = 3 := by
  simp [agmin, gRot, gCore, AOp.gmin, XOp.gmin, move_minCost]

theorem answ_gRot : answ gRot = 3 := by decide

theorem agmin_gDup : agmin gDup = 5 := by
  simp [agmin, gDup, gCore, AOp.gmin, XOp.gmin, copy_minCost]

theorem answ_gDup : answ gDup = 3 := by decide

theorem agmin_gRotPair : agmin gRotPair = 6 := by
  simp [agmin, gRotPair, gRotFst, gRotSnd, gCore, AOp.gmin, XOp.gmin, move_minCost]

theorem answ_gRotPair : answ gRotPair = 6 := by decide

theorem agmin_gMatch (long b : Bool) : agmin (gMatch long b) + (if long then 6 else 4) =
    answ (gMatch long b) := by
  cases long <;> cases b <;> decide

/-! ## The targets -/

/-- The targets of a block. -/
def tB : List Bool :=
  [false, false, false, false, false, false, true, true, false, false, false, false]

/-- The targets of a block with a stored pair. -/
def tP : List Bool :=
  [false, false, false, false, false, false, true, true, false, false, true, true, true,
    false, false, false, false]

theorem wtargets_blockW (x : Bool) : wtargets (blockW x) = tB := by cases x <;> rfl

theorem wtargets_pblockW (x : Bool) : wtargets (pblockW x) = tP := by cases x <;> rfl

set_option maxRecDepth 100000 in
theorem atcheck_gApp : atcheck gApp ([], [], false) = some ([], tB.reverse, false) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem atcheck_gRot : atcheck gRot (tB, [], false) = some ([], tB.reverse, false) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem atcheck_gDup : atcheck gDup (tB, [], false) = some ([], tP.reverse, false) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem atcheck_gRotPair :
    atcheck gRotPair (tP, [], false) = some ([], (tB ++ tB).reverse, false) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem atcheck_gMatch_two : ∀ b : Bool,
    atcheck (gMatch false b) (tB ++ tB, [], false) = some ([], [], false) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem atcheck_gMatch_three : ∀ b : Bool,
    atcheck (gMatch true b) (tB ++ (tB ++ tB), [], false) = some ([], [], false) := by
  decide +kernel

/-! ## The efficient runs of the gadgets that move a stored bit -/

/-- The state of the search before a gadget: the head `H`, the middle part, and no tail. -/
def aInit (H : List Wire) (m : Mid) : AState := ⟨true, H, m, [], false⟩

/-- The state of the search after a gadget: no head, the middle part, and the tail `T`. -/
def aFinal (T : List Wire) (m : Mid) : AState := ⟨true, [], m, T, false⟩

set_option maxRecDepth 100000 in
theorem search_gRot : ∀ x : Bool, ∀ m ∈ [Mid.emp, Mid.calm],
    aFinal (blockW x) m ∈ areach gRot [aInit (blockW x) m] ∧
      ∀ a' ∈ areach gRot [aInit (blockW x) m], a' = aFinal (blockW x) m := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem search_gDup : ∀ x : Bool, ∀ m ∈ [Mid.emp, Mid.calm],
    aFinal (pblockW x) m ∈ areach gDup [aInit (blockW x) m] ∧
      ∀ a' ∈ areach gDup [aInit (blockW x) m], a' = aFinal (pblockW x) m := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem search_gRotPair : ∀ x : Bool, ∀ m ∈ [Mid.emp, Mid.calm],
    aFinal (blockW x ++ blockW x) m ∈ areach gRotPair [aInit (pblockW x) m] ∧
      ∀ a' ∈ areach gRotPair [aInit (pblockW x) m], a' = aFinal (blockW x ++ blockW x) m := by
  decide +kernel

/-- **Efficient runs of a gadget.** If the search from the head `H` finds only the tail `T`,
every efficient run of the gadget on `H` followed by a calm word `r` ends with `r` followed
by `T`. -/
theorem gadget_sound (G : List AOp) (hG : ∀ o, o ∈ G → o.candOK) (H T : List Wire)
    (hfact : ∀ m ∈ [Mid.emp, Mid.calm], ∀ a' ∈ areach G [aInit H m], a' = aFinal T m)
    (r : List Wire) (hc : Calm r) (s' : List Wire × Bool)
    (h : AEff G (H ++ r, false) s') : s' = (r ++ T, false) := by
  by_cases hr : r = []
  · subst hr
    have hrep : Rep [] (aInit H .emp) (H ++ [], false) :=
      Or.inr ⟨[], ⟨rfl, rfl⟩, by simp [aInit], rfl⟩
    obtain ⟨a', hmem, hrep'⟩ := areach_sound [] hc G hG _ _ _ hrep h
    have := hfact .emp (by simp) a' hmem
    subst this
    rcases hrep' with h0 | ⟨M, hM, h1, h2⟩
    · simp [aFinal] at h0
    · obtain ⟨_, rfl⟩ := hM
      exact Prod.ext (by simpa [aFinal] using h1) (by simpa [aFinal] using h2)
  · have hrep : Rep r (aInit H .calm) (H ++ r, false) :=
      Or.inr ⟨r, ⟨hr, rfl⟩, by simp [aInit], rfl⟩
    obtain ⟨a', hmem, hrep'⟩ := areach_sound r hc G hG _ _ _ hrep h
    have := hfact .calm (by simp) a' hmem
    subst this
    rcases hrep' with h0 | ⟨M, hM, h1, h2⟩
    · simp [aFinal] at h0
    · obtain ⟨_, rfl⟩ := hM
      exact Prod.ext (by simpa [aFinal] using h1) (by simpa [aFinal] using h2)

/-- **Runs of a gadget.** If the search from the head `H` finds the tail `T`, the gadget has a
word run from `H` followed by a calm word `r` to `r` followed by `T`. -/
theorem gadget_real (G : List AOp) (hG : ∀ o, o ∈ G → o.candReal) (H T : List Wire)
    (hfact : ∀ m ∈ [Mid.emp, Mid.calm], aFinal T m ∈ areach G [aInit H m])
    (r : List Wire) (hc : Calm r) :
    GRun (G.map AOp.plain) (wbits (H ++ r)) (wbits (r ++ T)) := by
  by_cases hr : r = []
  · subst hr
    have := areach_real [] hc G hG (aInit H .emp) (aFinal T .emp) (hfact .emp (by simp))
      rfl rfl rfl
    simpa [conc, aInit, aFinal, midL] using this.2
  · have := areach_real r hc G hG (aInit H .calm) (aFinal T .calm) (hfact .calm (by simp))
      rfl rfl hr
    simpa [conc, aInit, aFinal, midL] using this.2

/-! ## The match gadgets -/

/-- The bits of the piece that a match gadget for two blocks cuts off. -/
def pieceTwo (g₁ g₂ : Bool) : List Bool := sig g₁ ++ (List.replicate 8 false ++ sig g₂)

/-- The bits of the piece that a match gadget for three blocks cuts off. -/
def pieceThree (g₁ g₂ g₃ : Bool) : List Bool :=
  sig g₁ ++ (List.replicate 8 false ++ (sig g₂ ++ (List.replicate 8 false ++ sig g₃)))

set_option maxRecDepth 100000 in
/-- The list of a match gadget for two blocks has a run on a piece exactly if one of the two
stored bits is the bit of the gadget. -/
theorem match_two : ∀ b g₁ g₂ : Bool,
    ([] ∈ reach ((tauMatch false b).map XOp.plain) [pieceTwo g₁ g₂]) ↔ (g₁ = b ∨ g₂ = b) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The list of a match gadget for three blocks has a run on a piece exactly if one of the
three stored bits is the bit of the gadget. The sixteen cases are decided separately, which
keeps each evaluation by the kernel small. -/
theorem match_three : ∀ b g₁ g₂ g₃ : Bool,
    ([] ∈ reach ((tauMatch true b).map XOp.plain) [pieceThree g₁ g₂ g₃]) ↔
      (g₁ = b ∨ g₂ = b ∨ g₃ = b) := by
  intro b g₁ g₂ g₃
  cases b <;> cases g₁ <;> cases g₂ <;> cases g₃ <;> decide +kernel

end Tiling
