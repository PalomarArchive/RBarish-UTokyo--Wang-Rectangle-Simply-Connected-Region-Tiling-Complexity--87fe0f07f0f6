module

public import Tiling.Rect2.MachGSpec
public import Tiling.Rect2.MachBarP
import Lean.Elab.Tactic.Omega

/-!
# The rounds of the general case and the decision

The machine copies the cells of the input `u` of length `n` into a data part of length
`L = (n + 1)² + 2 (m + n + r + s) + 4`, followed by `27` empty windows, and applies the round
`genStepW` exactly `(n + 1)² + 1` times. It rejects if the flag of the final word is set or a
cell is left (`GenRej`).

On sets a round replaces the set `D` by its rest `RestG` (the cells that are not removed) and
sets the flag if it rejects a nonempty set (`RejectG`). The correctness of the decision follows
from three facts on one round (`RoundOK`): a tiling of the rest gives a tiling of `D` if the
round does not reject; if `D` has a tiling and a connected complement (and `L` bounds its points),
the round does not reject, the rest has a tiling and a connected complement; and a round that does
not reject removes a cell of a nonempty set (`genInP_of`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-- The cells left by a round. -/
def RestG (m n r s : Nat) (D : Cell → Prop) (L : Nat) (c : Cell) : Prop :=
  D c ∧ ¬ RemSetG m n r s D L c

/-- A round rejects a nonempty set. -/
def RejectG (m n r s : Nat) (D : Cell → Prop) (L : Nat) : Prop :=
  RejG m n r s D L ∧ ∃ c, D c

/-- **The facts on one round** that the decision needs, for every finite set of cells inside
`[1, L)²` with `L` large enough. -/
def RoundOK (m n r s : Nat) : Prop :=
  ∀ (D : Cell → Prop) (L : Nat), IsFinite D →
    (∀ c, D c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) → 4 ≤ L →
    2 * (m + n + r + s) ≤ L →
    (¬ RejectG m n r s D L → Tileable (genSizes m n r s) (RestG m n r s D L) →
      Tileable (genSizes m n r s) D) ∧
    (Connected (fun c => ¬ D c) →
      (∀ γ : List Cell, γ.Nodup → (∀ p ∈ γ, IsPoint D p.1 p.2) → γ.length ≤ L) →
      Tileable (genSizes m n r s) D →
      ¬ RejectG m n r s D L ∧ Tileable (genSizes m n r s) (RestG m n r s D L) ∧
        Connected (fun c => ¬ RestG m n r s D L c)) ∧
    (¬ RejectG m n r s D L → (∃ c, D c) → ∃ c, D c ∧ ¬ RestG m n r s D L c)

theorem length_genStepW' (m n r s : Nat) (w : Word) : (genStepW m n r s w).length = w.length := by
  unfold genStepW genWinW copyW frontCW frontFW frontW winFix
  simp only [length_resetW, length_growFix]

/-- **One round on the data part.** -/
theorem genStepW_rest {m n r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 2 ≤ r) (hn : 2 ≤ n)
    {v : Word} {L : Nat} (hlaid : Laid 27 L v) (hL : 4 ≤ L) (hbig : 2 * (m + n + r + s) ≤ L) :
    Laid 27 L (genStepW m n r s v) ∧
    (∀ c, dataCells (genStepW m n r s v) L c ↔ RestG m n r s (dataCells v L) L c) ∧
    ((genStepW m n r s v)[1]? = some true ↔
      v[1]? = some true ∨ RejectG m n r s (dataCells v L) L) := by
  obtain ⟨hl', hcells, hflag⟩ := genStepW_spec hm hs hr hn hlaid hL hbig
  refine ⟨hl', fun c => ?_, hflag⟩
  by_cases hc : 1 ≤ c.1 ∧ 1 ≤ c.2
  · obtain ⟨x, y, rfl⟩ : ∃ x y : Nat, c = ((x : Int), (y : Int)) :=
      ⟨c.1.toNat, c.2.toNat, Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩
    have e1 := inSW_data (w := genStepW m n r s v) (L := L) (by rw [hl'.1]; omega) x y
    have e2 := inSW_data (w := v) (L := L) (by rw [hlaid.1]; omega) x y
    show _ ↔ dataCells v L ((x : Int), (y : Int)) ∧
      ¬ RemSetG m n r s (dataCells v L) L ((x : Int), (y : Int))
    rw [← e1, ← e2, hcells x y]
  · constructor
    · intro h
      exact absurd (posCells_wordCells _ c h) hc
    · intro h
      exact absurd (posCells_wordCells _ c h.1) hc

/-! ## The rounds -/

/-- The length of the data part for an input of length `n`. -/
def genM (m n r s : Nat) : NumExpr 1 :=
  .add (.mul (.add (.var 0) (.const 1)) (.add (.var 0) (.const 1)))
    (.const (2 * (m + n + r + s) + 4))

/-- The length of the data part for the input `u`. -/
def genL (m n r s : Nat) (u : Word) : Nat := (genM m n r s).eval (fun _ => u.length)

theorem genL_eq (m n r s : Nat) (u : Word) :
    genL m n r s u = (u.length + 1) * (u.length + 1) + (2 * (m + n + r + s) + 4) := rfl

theorem four_le_genL (m n r s : Nat) (u : Word) : 4 ≤ genL m n r s u := by
  rw [genL_eq]; omega

theorem big_le_genL (m n r s : Nat) (u : Word) : 2 * (m + n + r + s) ≤ genL m n r s u := by
  rw [genL_eq]; omega

/-- The word after `k` rounds on the input `u`. -/
noncomputable def genState (m n r s : Nat) (u : Word) (k : Nat) : Word :=
  iter (genStepW m n r s) k (initW 27 (genM m n r s) u)

/-- The set of cells after `k` rounds. -/
noncomputable def genSet (m n r s : Nat) (u : Word) (k : Nat) : Cell → Prop :=
  dataCells (genState m n r s u k) (genL m n r s u)

/-- The flag after `k` rounds: some round has rejected. -/
noncomputable def genFlag (m n r s : Nat) (u : Word) (k : Nat) : Prop :=
  (genState m n r s u k)[1]? = some true

theorem genState_succ (m n r s : Nat) (u : Word) (k : Nat) :
    genState m n r s u (k + 1) = genStepW m n r s (genState m n r s u k) := iter_succ' _ _ _

theorem isFinite_genSet (m n r s : Nat) (u : Word) (k : Nat) : IsFinite (genSet m n r s u k) :=
  isFinite_wordCells _

theorem posCells_genSet (m n r s : Nat) (u : Word) (k : Nat) : PosCells (genSet m n r s u k) :=
  posCells_wordCells _

theorem genSet_zero (m n r s : Nat) (u : Word) : genSet m n r s u 0 = wordCells u :=
  dataCells_initW 27 (genM m n r s) u (by
    show u.length ≤ (u.length + 1) * (u.length + 1) + (2 * (m + n + r + s) + 4)
    have := Nat.le_mul_self (u.length + 1)
    omega)

theorem genFlag_zero (m n r s : Nat) (u : Word) : ¬ genFlag m n r s u 0 :=
  initW_flag 27 (genM m n r s) u

theorem laid_genState {m n r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 2 ≤ r) (hn : 2 ≤ n)
    (u : Word) (k : Nat) : Laid 27 (genL m n r s u) (genState m n r s u k) := by
  induction k with
  | zero => exact laid_initW 27 (genM m n r s) u
  | succ k ih =>
    rw [genState_succ]
    exact (genStepW_rest hm hs hr hn ih (four_le_genL m n r s u) (big_le_genL m n r s u)).1

/-- **One round.** -/
theorem genStep_facts {m n r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 2 ≤ r) (hn : 2 ≤ n)
    (u : Word) (k : Nat) :
    (∀ c, genSet m n r s u (k + 1) c ↔ RestG m n r s (genSet m n r s u k) (genL m n r s u) c) ∧
    (genFlag m n r s u (k + 1) ↔
      genFlag m n r s u k ∨ RejectG m n r s (genSet m n r s u k) (genL m n r s u)) := by
  have h := genStepW_rest hm hs hr hn (laid_genState hm hs hr hn u k) (four_le_genL m n r s u)
    (big_le_genL m n r s u)
  unfold genSet genFlag
  rw [genState_succ]
  exact ⟨h.2.1, h.2.2⟩

/-- The sets stay inside the set of the input. -/
theorem genSet_sub {m n r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 2 ≤ r) (hn : 2 ≤ n)
    (u : Word) (k : Nat) : ∀ c, genSet m n r s u k c → wordCells u c := by
  induction k with
  | zero =>
    intro c h
    rwa [genSet_zero] at h
  | succ k ih =>
    intro c h
    exact ih c (((genStep_facts hm hs hr hn u k).1 c).mp h).1

/-- The cells of the current sets lie in `[1, L)²`. -/
theorem genSet_bound {m n r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 2 ≤ r) (hn : 2 ≤ n)
    (u : Word) (k : Nat) : ∀ c, genSet m n r s u k c →
      1 ≤ c.1 ∧ c.1 < genL m n r s u ∧ 1 ≤ c.2 ∧ c.2 < genL m n r s u := by
  intro c hc
  have := wordCells_bound u c (genSet_sub hm hs hr hn u k c hc)
  have hsq := Nat.le_mul_self (u.length + 1)
  rw [genL_eq]
  omega

/-- The number `L` bounds the number of points of every current set. -/
theorem genSet_points {m n r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 2 ≤ r) (hn : 2 ≤ n)
    (u : Word) (k : Nat) (γ : List Cell) (hnd : γ.Nodup)
    (hγ : ∀ p ∈ γ, IsPoint (genSet m n r s u k) p.1 p.2) : γ.length ≤ genL m n r s u := by
  have h := length_points_le (n := u.length)
    (fun c hc => wordCells_bound u c (genSet_sub hm hs hr hn u k c hc)) γ hnd hγ
  rw [genL_eq]
  omega

section rounds

variable {m n r s : Nat} (hg : IsGenPair m n r s) (hok : RoundOK m n r s)
include hg hok

/-- **Soundness of the rounds.** -/
theorem genSet_sound (u : Word) (k : Nat) :
    ¬ genFlag m n r s u k → Tileable (genSizes m n r s) (genSet m n r s u k) →
      TileLang (genSizes m n r s) u := by
  obtain ⟨hm, hn, hr, hs, _, _⟩ := hg
  induction k with
  | zero =>
    intro _ h
    rw [genSet_zero] at h
    exact h
  | succ k ih =>
    intro hf h
    obtain ⟨hc, hfl⟩ := genStep_facts hm hs hr hn u k
    have hf' : ¬ genFlag m n r s u k := fun h' => hf (hfl.mpr (Or.inl h'))
    have hrej : ¬ RejectG m n r s (genSet m n r s u k) (genL m n r s u) :=
      fun h' => hf (hfl.mpr (Or.inr h'))
    exact ih hf' ((hok _ _ (isFinite_genSet m n r s u k) (genSet_bound hm hs hr hn u k)
      (four_le_genL m n r s u) (big_le_genL m n r s u)).1 hrej (h.congr hc))

/-- **Completeness of the rounds.** -/
theorem genSet_complete {u : Word} (hu : ComplConn u) (ht : TileLang (genSizes m n r s) u)
    (k : Nat) :
    ¬ genFlag m n r s u k ∧ Tileable (genSizes m n r s) (genSet m n r s u k) ∧
      Connected (fun c => ¬ genSet m n r s u k c) := by
  obtain ⟨hm, hn, hr, hs, _, _⟩ := hg
  induction k with
  | zero =>
    rw [genSet_zero]
    exact ⟨genFlag_zero m n r s u, ht, hu⟩
  | succ k ih =>
    obtain ⟨hf, htk, hck⟩ := ih
    obtain ⟨hc, hfl⟩ := genStep_facts hm hs hr hn u k
    obtain ⟨hrej, ht', hc'⟩ := (hok _ _ (isFinite_genSet m n r s u k)
      (genSet_bound hm hs hr hn u k) (four_le_genL m n r s u) (big_le_genL m n r s u)).2.1 hck
      (genSet_points hm hs hr hn u k) htk
    exact ⟨fun h => (hfl.mp h).elim hf hrej, ht'.congr (fun c => (hc c).symm),
      Topo.connected_congr (fun c => not_congr (hc c).symm) hc'⟩

/-- **Progress of the rounds.** -/
theorem genSet_progress (u : Word) (k : Nat) :
    ¬ genFlag m n r s u k → (∃ c, genSet m n r s u k c) →
      boxCount u.length (genSet m n r s u k) + k ≤ boxCount u.length (wordCells u) := by
  obtain ⟨hm, hn, hr, hs, _, _⟩ := hg
  induction k with
  | zero =>
    intro _ _
    rw [genSet_zero]
    omega
  | succ k ih =>
    intro hf hne
    obtain ⟨hc, hfl⟩ := genStep_facts hm hs hr hn u k
    have hf' : ¬ genFlag m n r s u k := fun h => hf (hfl.mpr (Or.inl h))
    have hrej : ¬ RejectG m n r s (genSet m n r s u k) (genL m n r s u) :=
      fun h => hf (hfl.mpr (Or.inr h))
    have hsub : ∀ c, genSet m n r s u (k + 1) c → genSet m n r s u k c :=
      fun c h => ((hc c).mp h).1
    have hne' : ∃ c, genSet m n r s u k c := by
      obtain ⟨c, h⟩ := hne
      exact ⟨c, hsub c h⟩
    obtain ⟨c, hck, hnot⟩ := (hok _ _ (isFinite_genSet m n r s u k)
      (genSet_bound hm hs hr hn u k) (four_le_genL m n r s u) (big_le_genL m n r s u)).2.2
      hrej hne'
    have hle := ih hf' hne'
    have hbox : InBox u.length c := by
      have := wordCells_bound u c (genSet_sub hm hs hr hn u k c hck)
      unfold InBox
      omega
    have hlt := boxCount_lt hsub hbox hck (fun h => hnot ((hc c).mp h))
    omega

end rounds

/-! ## The decision -/

/-- The test of the final word: the flag is set, or the data part has a cell. -/
def genRejF : Fm 2 :=
  Fm.exLen (winM 27) (.var 1)
    (.or (Fm.one (.const 1))
      (Fm.ex2 (.add (.var 0) (.const 1)) (inSF (.var 2) (.var 1) (.var 0))))

theorem eval_genRejF {w : Word} {L : Nat} (hlen : w.length = L + 27 * quads L) :
    genRejF.eval w (extend 0 (fun _ => w.length)) ↔
      w[1]? = some true ∨ ∃ x, x < L + 1 ∧ ∃ y, y < L + 1 ∧ InSW w L x y := by
  unfold genRejF
  rw [Fm.eval_exLen (monoSize_winM 27) _ _ _ _
    (by simp only [NumExpr.eval, extend_at_one]; exact hlen)]
  simp only [Fm.eval_or, Fm.eval_one, Fm.eval_ex2, eval_inSF, NumExpr.eval, extend_zero,
    extend_at_one, extend_at_two]

/-- The word after the last round. -/
noncomputable def genFinal (m n r s : Nat) (u : Word) : Word :=
  genState m n r s u (barR.eval (fun _ => u.length))

theorem polyTime_genFinal (m n r s : Nat) : PolyTime (genFinal m n r s) :=
  polyTime_iter_initW 27 (genM m n r s) barR (polyTime_genStepW m n r s)
    (length_genStepW' m n r s)

/-- The machine rejects the input `u`: after the last round the flag is set or a cell is
left. -/
def GenRej (m n r s : Nat) (u : Word) : Prop :=
  genRejF.eval (genFinal m n r s u) (extend 0 (fun _ => (genFinal m n r s u).length))

theorem inP_genRej (m n r s : Nat) : InP (GenRej m n r s) :=
  inP_of_formula_comp (polyTime_genFinal m n r s) genRejF (fun _ => Iff.rfl)

theorem genRej_iff {m n r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 2 ≤ r) (hn : 2 ≤ n)
    (u : Word) :
    GenRej m n r s u ↔ genFlag m n r s u (barR.eval (fun _ => u.length)) ∨
      ∃ c, genSet m n r s u (barR.eval (fun _ => u.length)) c := by
  have hlaid := laid_genState hm hs hr hn u (barR.eval (fun _ => u.length))
  have hlen : (genFinal m n r s u).length = genL m n r s u + 27 * quads (genL m n r s u) :=
    hlaid.1
  have hle : genL m n r s u ≤ (genState m n r s u (barR.eval (fun _ => u.length))).length := by
    rw [hlaid.1]
    omega
  unfold GenRej
  rw [eval_genRejF hlen]
  constructor
  · rintro (h | ⟨x, _, y, _, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, (inSW_data hle x y).mp h⟩
  · rintro (h | ⟨c, hc⟩)
    · exact Or.inl h
    · obtain ⟨x, y, rfl, _, _, hx, hy⟩ :=
        (readsSet_data hle).bound (posCells_genSet m n r s u _) hc
      exact Or.inr ⟨x, by omega, y, by omega, (inSW_data hle x y).mpr hc⟩

/-- **The general case in polynomial time, from the facts on one round.** -/
theorem genInP_of (h : ∀ m n r s, IsGenPair m n r s → RoundOK m n r s) : GenInP := by
  intro m n r s hg
  have hok := h m n r s hg
  obtain ⟨hm, hn, hr, hs, _, _⟩ := id hg
  refine ⟨fun u => ¬ GenRej m n r s u, InP.compl (inP_genRej m n r s), fun u hu => ?_⟩
  show ¬ GenRej m n r s u ↔ TileLang (genSizes m n r s) u
  rw [genRej_iff hm hs hr hn u]
  constructor
  · intro h'
    exact genSet_sound hg hok u _ (fun hf => h' (Or.inl hf))
      (tileable_of_empty _ _ (fun c hc => h' (Or.inr ⟨c, hc⟩)))
  · intro ht
    obtain ⟨hf, _, _⟩ := genSet_complete hg hok hu ht (barR.eval (fun _ => u.length))
    rintro (h' | hne)
    · exact hf h'
    · have h1 := genSet_progress hg hok u _ hf hne
      have h2 := boxCount_le u.length (wordCells u)
      rw [barR_eval] at h1
      omega

end Tiling.Rect2
