module

public import Tiling.Wang.Facts
import Lean.Elab.Tactic.Omega

/-!
# Programs on blocks

A macro program acts on a string of items: stored bits and stored pairs. Its steps append a
stored bit of free value, move the stored bit at the left end to the right end, move it there
as a pair, take the pair at the left end apart, or delete two or three stored bits one of
which has a prescribed value. Every step has a gadget, and the operations of a program are the
operations of its gadgets between a start and an end.

This file defines the programs, their runs on items, the words of blocks that stand for
strings of items, and the operations of a program. It shows that the gadgets have word runs
that follow the runs on items.
-/

@[expose] public section

namespace Tiling

/-- A step of a macro program. -/
inductive MStep where
  | app
  | rot
  | rot2
  | dup
  | mat (long : Bool) (b : Bool)

/-- An item: a stored bit, or a stored pair of two copies of a bit. -/
inductive Item where
  | one (x : Bool)
  | two (x : Bool)

/-- `IRule σ s u`: the step `σ` can turn the string of items `s` into `u`. -/
inductive IRule : MStep → List Item → List Item → Prop where
  | app (s : List Item) (x : Bool) : IRule .app s (s ++ [.one x])
  | rot (x : Bool) (s : List Item) : IRule .rot (.one x :: s) (s ++ [.one x])
  | rot2 (x : Bool) (s : List Item) : IRule .rot2 (.two x :: s) (s ++ [.one x, .one x])
  | dup (x : Bool) (s : List Item) : IRule .dup (.one x :: s) (s ++ [.two x])
  | matTwo (b g₁ g₂ : Bool) (s : List Item) (h : g₁ = b ∨ g₂ = b) :
      IRule (.mat false b) (.one g₁ :: .one g₂ :: s) s
  | matThree (b g₁ g₂ g₃ : Bool) (s : List Item) (h : g₁ = b ∨ g₂ = b ∨ g₃ = b) :
      IRule (.mat true b) (.one g₁ :: .one g₂ :: .one g₃ :: s) s

/-- A run of a macro program on strings of items. -/
inductive IRuns : List MStep → List Item → List Item → Prop where
  | nil (s : List Item) : IRuns [] s s
  | cons {σ : MStep} {P : List MStep} {s u t : List Item}
      (first : IRule σ s u) (rest : IRuns P u t) : IRuns (σ :: P) s t

/-- The kind of an item: `false` for a stored bit and `true` for a stored pair. -/
def Item.kind : Item → Bool
  | .one _ => false
  | .two _ => true

/-- The effect of a step on the kinds of the items. -/
inductive SRule : MStep → List Bool → List Bool → Prop where
  | app (sh : List Bool) : SRule .app sh (sh ++ [false])
  | rot (sh : List Bool) : SRule .rot (false :: sh) (sh ++ [false])
  | rot2 (sh : List Bool) : SRule .rot2 (true :: sh) (sh ++ [false, false])
  | dup (sh : List Bool) : SRule .dup (false :: sh) (sh ++ [true])
  | matTwo (b : Bool) (sh : List Bool) : SRule (.mat false b) (false :: false :: sh) sh
  | matThree (b : Bool) (sh : List Bool) :
      SRule (.mat true b) (false :: false :: false :: sh) sh

/-- The effect of a program on the kinds of the items. -/
inductive SRuns : List MStep → List Bool → List Bool → Prop where
  | nil (sh : List Bool) : SRuns [] sh sh
  | cons {σ : MStep} {P : List MStep} {sh sh' sh'' : List Bool}
      (first : SRule σ sh sh') (rest : SRuns P sh' sh'') : SRuns (σ :: P) sh sh''

/-! ## Words of blocks -/

/-- The wires of an item. -/
def Item.wires : Item → List Wire
  | .one x => blockW x
  | .two x => pblockW x

/-- The word of blocks of a string of items. -/
def cleanW (s : List Item) : List Wire := s.flatMap Item.wires

theorem cleanW_append (a b : List Item) : cleanW (a ++ b) = cleanW a ++ cleanW b := by
  simp [cleanW]

theorem cleanW_cons (i : Item) (s : List Item) : cleanW (i :: s) = i.wires ++ cleanW s := by
  simp [cleanW]

theorem cleanW_nil : cleanW [] = [] := rfl

theorem brkZero_cons_zero (t : Bool) (rest : List Wire) :
    brkZero ((false, t) :: rest) = brkZero rest := by
  cases rest with
  | nil => rfl
  | cons v r => simp [brkZero]

theorem brkZero_wires (i : Item) (rest : List Wire) :
    brkZero (i.wires ++ rest) = brkZero rest := by
  cases i with
  | one x =>
    cases x <;>
      simp [Item.wires, blockW, sig, tb4, sp4, brkZero_cons_zero, brkZero, Wire.d]
  | two x =>
    cases x <;>
      simp [Item.wires, pblockW, pi9, tp9, sp4, brkZero_cons_zero, brkZero, Wire.d]

theorem lastZero_append (a b : List Wire) (hb : b ≠ []) : lastZero (a ++ b) = lastZero b := by
  induction a with
  | nil => rfl
  | cons w a ih =>
    cases h : a ++ b with
    | nil =>
      have : b = [] := by
        cases a with
        | nil => simpa using h
        | cons _ _ => simp at h
      exact absurd this hb
    | cons v r =>
      rw [List.cons_append, h]
      simp only [lastZero]
      rw [← h]
      exact ih

theorem lastZero_wires (i : Item) : lastZero i.wires = true := by
  cases i with
  | one x => cases x <;> rfl
  | two x => cases x <;> rfl

theorem wires_ne_nil (i : Item) : i.wires ≠ [] := by
  cases i with
  | one x => cases x <;> simp [Item.wires, blockW, sp4]
  | two x => cases x <;> simp [Item.wires, pblockW, sp4]

theorem nextD_wires (i : Item) (rest : List Wire) (e : Bool) :
    nextD (i.wires ++ rest) e = false := by
  cases i with
  | one x => cases x <;> rfl
  | two x => cases x <;> rfl

/-- **Words of blocks are calm.** -/
theorem calm_cleanW (s : List Item) : Calm (cleanW s) := by
  refine ⟨?_, ?_, ?_⟩
  · induction s with
    | nil => rfl
    | cons i s ih => rw [cleanW_cons, brkZero_wires]; exact ih
  · cases s with
    | nil => rfl
    | cons i s => rw [cleanW_cons]; exact nextD_wires i _ _
  · induction s with
    | nil => rfl
    | cons i s ih =>
      rw [cleanW_cons]
      cases s with
      | nil => rw [cleanW_nil, List.append_nil]; exact lastZero_wires i
      | cons j s =>
        rw [lastZero_append]
        · exact ih
        · rw [cleanW_cons]
          intro h
          exact wires_ne_nil j (List.append_eq_nil_iff.mp h).1

/-! ## The operations of a program -/

/-- The gadget of a step. -/
def MStep.ops : MStep → List AOp
  | .app => gApp
  | .rot => gRot
  | .rot2 => gRotPair
  | .dup => gDup
  | .mat long b => gMatch long b

/-- The operations of the steps of a program. -/
def bodyOps (P : List MStep) : List AOp := P.flatMap MStep.ops

/-- The start: a first block is appended to the single wire of the beginning, which ends. -/
def startOps : List AOp := gApp ++ [.elem (.endL [false])]

/-- The first part of the end: a last block is appended, and the single wire of the end
starts. -/
def endAppOps : List AOp := gApp ++ [.elem (.keep [(false, false)])]

/-- The end: the block that is left and a last block are removed by a match gadget for the
bit `1`. -/
def endOps : List AOp := endAppOps ++ gMatch false true

/-- The operations of a program whose first step, an appending step, is left out. -/
def progOps (P : List MStep) : List AOp := startOps ++ (bodyOps P ++ endOps)

theorem bodyOps_cons (σ : MStep) (P : List MStep) : bodyOps (σ :: P) = σ.ops ++ bodyOps P := by
  simp [bodyOps]

/-! ## Word runs that follow the runs on items -/

theorem sig_run (x : Bool) : ORun sourcePatch [] (sig x) := by
  obtain ⟨y, hy, hrun⟩ := (mem_reach sourcePatch [[]] (sig x)).mp (source_sig x)
  simp only [List.mem_singleton] at hy
  subst hy
  exact hrun

theorem wbits_blockW (x : Bool) :
    wbits (blockW x) = [false, false, false, false] ++ (sig x ++ [false, false, false, false]) := by
  cases x <;> rfl

/-- The appending gadget has a run that appends a block with any stored bit. -/
theorem gApp_real (w : List Bool) (x : Bool) :
    GRun (gApp.map AOp.plain) w (w ++ wbits (blockW x)) := by
  refine .cons (y := w ++ ([false, false, false, false] ++ sig x)) ⟨sig x, sig_run x, rfl⟩ ?_
  refine .cons (y := w ++ wbits (blockW x)) ?_ (.nil _)
  show w ++ wbits (blockW x) = (w ++ ([false, false, false, false] ++ sig x)) ++ wbits sp4
  rw [wbits_blockW]
  simp [wbits, sp4]

theorem length_sig (x : Bool) : (sig x).length = 4 := by cases x <;> rfl

/-- The match gadget for two blocks has a run if one of the stored bits is its bit. -/
theorem gMatch_two_real (b g₁ g₂ : Bool) (h : g₁ = b ∨ g₂ = b) (w : List Bool) :
    GRun ((gMatch false b).map AOp.plain) (wbits (blockW g₁) ++ (wbits (blockW g₂) ++ w)) w := by
  obtain ⟨y, hy, hrun⟩ := (mem_reach _ _ _).mp ((match_two b g₁ g₂).mpr h)
  simp only [List.mem_singleton] at hy
  subst hy
  refine .cons (y := pieceTwo g₁ g₂ ++ ([false, false, false, false] ++ w)) ?_ ?_
  · show wbits (blockW g₁) ++ (wbits (blockW g₂) ++ w) =
      [false, false, false, false] ++ (pieceTwo g₁ g₂ ++ ([false, false, false, false] ++ w))
    rw [wbits_blockW, wbits_blockW]
    simp [pieceTwo, List.replicate]
  · refine .cons (y := w) ⟨pieceTwo g₁ g₂, ?_, hrun, rfl⟩ (.nil _)
    simp [pieceTwo, length_sig, pieceLen]

/-- The match gadget for three blocks has a run if one of the stored bits is its bit. -/
theorem gMatch_three_real (b g₁ g₂ g₃ : Bool) (h : g₁ = b ∨ g₂ = b ∨ g₃ = b) (w : List Bool) :
    GRun ((gMatch true b).map AOp.plain)
      (wbits (blockW g₁) ++ (wbits (blockW g₂) ++ (wbits (blockW g₃) ++ w))) w := by
  obtain ⟨y, hy, hrun⟩ := (mem_reach _ _ _).mp ((match_three b g₁ g₂ g₃).mpr h)
  simp only [List.mem_singleton] at hy
  subst hy
  refine .cons (y := pieceThree g₁ g₂ g₃ ++ ([false, false, false, false] ++ w)) ?_ ?_
  · show wbits (blockW g₁) ++ (wbits (blockW g₂) ++ (wbits (blockW g₃) ++ w)) =
      [false, false, false, false] ++
        (pieceThree g₁ g₂ g₃ ++ ([false, false, false, false] ++ w))
    rw [wbits_blockW, wbits_blockW, wbits_blockW]
    simp [pieceThree, List.replicate]
  · refine .cons (y := w) ⟨pieceThree g₁ g₂ g₃, ?_, hrun, rfl⟩ (.nil _)
    simp [pieceThree, length_sig, pieceLen]

/-- **The gadget of a step follows the step.** -/
theorem step_real (σ : MStep) (s u : List Item) (h : IRule σ s u) :
    GRun (σ.ops.map AOp.plain) (wbits (cleanW s)) (wbits (cleanW u)) := by
  cases h with
  | app s x =>
    rw [cleanW_append, wbits_append]
    have : cleanW [.one x] = blockW x := by simp [cleanW, Item.wires]
    rw [this]
    exact gApp_real _ x
  | rot x s =>
    rw [cleanW_append, cleanW_cons]
    have : cleanW [.one x] = blockW x := by simp [cleanW, Item.wires]
    rw [this]
    exact gadget_real gRot (fun o ho => (gRot_cand o ho).2) (blockW x) (blockW x)
      (fun m hm => (search_gRot x m hm).1) (cleanW s) (calm_cleanW s)
  | rot2 x s =>
    rw [cleanW_append, cleanW_cons]
    have : cleanW [.one x, .one x] = blockW x ++ blockW x := by simp [cleanW, Item.wires]
    rw [this]
    exact gadget_real gRotPair (fun o ho => (gRotPair_cand o ho).2) (pblockW x)
      (blockW x ++ blockW x) (fun m hm => (search_gRotPair x m hm).1) (cleanW s)
      (calm_cleanW s)
  | dup x s =>
    rw [cleanW_append, cleanW_cons]
    have : cleanW [.two x] = pblockW x := by simp [cleanW, Item.wires]
    rw [this]
    exact gadget_real gDup (fun o ho => (gDup_cand o ho).2) (blockW x) (pblockW x)
      (fun m hm => (search_gDup x m hm).1) (cleanW s) (calm_cleanW s)
  | matTwo b g₁ g₂ s h =>
    rw [cleanW_cons, cleanW_cons, wbits_append, wbits_append]
    exact gMatch_two_real b g₁ g₂ h _
  | matThree b g₁ g₂ g₃ s h =>
    rw [cleanW_cons, cleanW_cons, cleanW_cons, wbits_append, wbits_append, wbits_append]
    exact gMatch_three_real b g₁ g₂ g₃ h _

theorem map_plain_append (a b : List AOp) :
    (a ++ b).map AOp.plain = a.map AOp.plain ++ b.map AOp.plain := List.map_append

/-- The operations of the steps of a program follow a run of the program. -/
theorem body_real (P : List MStep) (s u : List Item) (h : IRuns P s u) :
    GRun ((bodyOps P).map AOp.plain) (wbits (cleanW s)) (wbits (cleanW u)) := by
  induction h with
  | nil s => exact .nil _
  | cons first _ ih =>
    rw [bodyOps_cons, map_plain_append]
    exact (step_real _ _ _ first).append ih

/-- The start has a run from the single wire to a block with any stored bit. -/
theorem start_real (x : Bool) :
    GRun (startOps.map AOp.plain) [false] (wbits (cleanW [.one x])) := by
  unfold startOps
  rw [map_plain_append]
  refine (gApp_real [false] x).append ?_
  refine .cons (y := wbits (cleanW [.one x])) ?_ (.nil _)
  show [false] ++ wbits (blockW x) = [false] ++ wbits (cleanW [.one x])
  simp [cleanW, Item.wires]

/-- The end has a run from a single block to the single wire. -/
theorem end_real (z : Bool) :
    GRun (endOps.map AOp.plain) (wbits (cleanW [.one z])) [false] := by
  unfold endOps endAppOps
  rw [map_plain_append, map_plain_append]
  have h1 : cleanW [.one z] = blockW z := by simp [cleanW, Item.wires]
  rw [h1]
  refine ((gApp_real (wbits (blockW z)) true).append ?_).append
    (gMatch_two_real true z true (Or.inr rfl) [false])
  refine .cons (y := wbits (blockW z) ++ (wbits (blockW true) ++ [false])) ?_ (.nil _)
  show wbits (blockW z) ++ (wbits (blockW true) ++ [false]) =
    (wbits (blockW z) ++ wbits (blockW true)) ++ wbits [(false, false)]
  simp [wbits]

/-- **From a run on items to a word run.** -/
theorem progOps_real (P : List MStep) (x z : Bool) (h : IRuns P [.one x] [.one z]) :
    GRun ((progOps P).map AOp.plain) [false] [false] := by
  unfold progOps
  rw [map_plain_append, map_plain_append]
  exact (start_real x).append ((body_real P _ _ h).append (end_real z))

end Tiling
