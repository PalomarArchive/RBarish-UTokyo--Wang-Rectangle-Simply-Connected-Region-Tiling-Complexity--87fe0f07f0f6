module

public import Tiling.Wang4.HtAssemble
public import Tiling.Topo.Remove
import Lean.Elab.Tactic.Omega

/-!
# The palette `{1, 2, 4, 9}`: cells with south frame color `1`

A cell whose south side is a boundary edge of frame color `1` (a *forced* cell) carries the
tile `0010` in every tiling: its other sides have the color `0`. Removing the forced cells and
giving the color `0` to the sides that face them (`Free`, `freeFrame`) gives an equivalent
instance (`exists_tiling_iff_free`), provided that the frame has the color `0` on the other
boundary sides of the forced cells (`ForcedOK`). In the new instance no south side on the
boundary has the frame color `1`.

The set of the free cells need not be connected, but its complement is connected (every forced
cell is adjacent to a cell outside the region), so its components are regions
(`isRegion_component`). The heights of the components (`exists_rowOK`) combine to heights of
the free cells (`exists_rowOK_free`): every cell uses the heights of its component, chosen
through the first cell of the component in a list.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo

/-- A forced cell: its south side is a boundary edge of frame color `1`. -/
def Forced (S : Cell → Prop) (frame : Cell → Side → Nat) (c : Cell) : Prop :=
  S c ∧ ¬ S (c.1, c.2 + 1) ∧ frame c .south = 1

/-- The free cells: the cells of `S` that are not forced. -/
def Free (S : Cell → Prop) (frame : Cell → Side → Nat) (c : Cell) : Prop :=
  S c ∧ ¬ Forced S frame c

open Classical in
/-- The frame of the free cells: the color `0` on the sides that face forced cells. -/
noncomputable def freeFrame (S : Cell → Prop) (frame : Cell → Side → Nat) (c : Cell)
    (d : Side) : Nat :=
  if Forced S frame (neighbor c d) then 0 else frame c d

/-- The frame has the color `0` on the boundary sides of the forced cells other than the south
sides. -/
def ForcedOK (S : Cell → Prop) (frame : Cell → Side → Nat) : Prop :=
  ∀ c, Forced S frame c → ∀ d, d ≠ .south → ¬ S (neighbor c d) → frame c d = 0

section

variable {S : Cell → Prop} {frame : Cell → Side → Nat}

theorem not_forced_north {c : Cell} (hc : S c) : ¬ Forced S frame (neighbor c .north) := by
  rintro ⟨-, h, -⟩
  simp only [neighbor, Int.sub_add_cancel] at h
  exact h hc

theorem freeFrame_of_forced {c : Cell} {d : Side} (h : Forced S frame (neighbor c d)) :
    freeFrame S frame c d = 0 := by
  unfold freeFrame
  rw [ite_eq_left h]

theorem freeFrame_of_not_forced {c : Cell} {d : Side} (h : ¬ Forced S frame (neighbor c d)) :
    freeFrame S frame c d = frame c d := by
  unfold freeFrame
  rw [ite_eq_right h]

/-- The colors of a forced cell in a tiling. -/
theorem forced_color {tile : Cell → WangTile}
    (ht : IsWangTiling (paletteTiles [1, 2, 4, 9]) S frame tile) {c : Cell}
    (hf : Forced S frame c) (d : Side) : (tile c).color d = if d = .south then 1 else 0 := by
  have hs := tiling_frame ht hf.1 .south (by simp only [neighbor]; exact hf.2.1)
  rw [hf.2.2] at hs
  have f := tile_facts ht hf.1
  simp only [WangTile.color] at hs
  cases d <;> simp only [WangTile.color, reduceCtorEq, ↓reduceIte] <;> omega

/-- **Removing the forced cells.** A region has a tiling by `{1, 2, 4, 9}` exactly if the frame
has the color `0` on the boundary sides of the forced cells other than their south sides and
the free cells have a tiling with the frame `freeFrame`. -/
theorem exists_tiling_iff_free :
    (∃ tile, IsWangTiling (paletteTiles [1, 2, 4, 9]) S frame tile) ↔
      ForcedOK S frame ∧
        ∃ tile, IsWangTiling (paletteTiles [1, 2, 4, 9]) (Free S frame) (freeFrame S frame) tile
    := by
  constructor
  · rintro ⟨tile, ht⟩
    refine ⟨fun c hf d hd hn => ?_, tile, fun c hc => ⟨(ht c hc.1).1, fun d => ⟨fun hn => ?_,
      fun hn => ?_⟩⟩⟩
    · rw [← tiling_frame ht hf.1 d hn, forced_color ht hf d, ite_eq_right hd]
    · exact tiling_agree ht hc.1 d hn.1
    · by_cases hS : S (neighbor c d)
      · have hf : Forced S frame (neighbor c d) := Classical.byContradiction fun h => hn ⟨hS, h⟩
        rw [freeFrame_of_forced hf, tiling_agree ht hc.1 d hS, forced_color ht hf]
        have hd : d.opposite ≠ .south := by
          intro h
          cases d <;> simp only [Side.opposite, reduceCtorEq] at h
          exact not_forced_north hc.1 hf
        rw [ite_eq_right hd]
      · rw [freeFrame_of_not_forced (fun h => hS h.1)]
        exact tiling_frame ht hc.1 d hS
  · rintro ⟨hok, tile, ht⟩
    classical
    let M : WangTile := ⟨0, 0, 1, 0⟩
    have hM : ∀ d, M.color d = if d = .south then 1 else 0 := by
      intro d; cases d <;> rfl
    refine ⟨fun c => if Forced S frame c then M else tile c, fun c hc => ?_⟩
    by_cases hf : Forced S frame c
    · simp only [hf, ↓reduceIte]
      refine ⟨by decide, fun d => ⟨fun hn => ?_, fun hn => ?_⟩⟩
      · have hd : d ≠ .south := by
          rintro rfl
          exact hf.2.1 hn
        by_cases hfn : Forced S frame (neighbor c d)
        · simp only [hfn, ↓reduceIte, hM, ite_eq_right hd]
          have hd' : d.opposite ≠ .south := by
            intro h
            cases d <;> simp only [Side.opposite, reduceCtorEq] at h
            exact not_forced_north hc hfn
          rw [ite_eq_right hd']
        · simp only [hfn, ↓reduceIte, hM, ite_eq_right hd]
          have hfree : Free S frame (neighbor c d) := ⟨hn, hfn⟩
          have hcf : Forced S frame (neighbor (neighbor c d) d.opposite) := by
            rw [neighbor_neighbor_opposite]; exact hf
          rw [tiling_frame ht hfree d.opposite (fun h => h.2 hcf), freeFrame_of_forced hcf]
      · rw [hM]
        by_cases hd : d = .south
        · subst hd
          rw [ite_eq_left rfl, hf.2.2]
        · rw [ite_eq_right hd, hok c hf d hd hn]
    · have hfree : Free S frame c := ⟨hc, hf⟩
      simp only [hf, ↓reduceIte]
      refine ⟨(ht c hfree).1, fun d => ⟨fun hn => ?_, fun hn => ?_⟩⟩
      · by_cases hfn : Forced S frame (neighbor c d)
        · simp only [hfn, ↓reduceIte, hM]
          rw [tiling_frame ht hfree d (fun h => h.2 hfn), freeFrame_of_forced hfn]
          have hd' : d.opposite ≠ .south := by
            intro h
            cases d <;> simp only [Side.opposite, reduceCtorEq] at h
            exact not_forced_north hc hfn
          rw [ite_eq_right hd']
        · simp only [hfn, ↓reduceIte]
          exact tiling_agree ht hfree d ⟨hn, hfn⟩
      · rw [tiling_frame ht hfree d (fun h => hn h.1), freeFrame_of_not_forced (fun h => hn h.1)]

/-- The complement of the free cells of a region is connected. -/
theorem connected_compl_free (hR : IsRegion S) : Connected (fun c => ¬ Free S frame c) := by
  have hout : ∀ x, ¬ Free S frame x → ∃ x', ¬ S x' ∧ Joined (fun c => ¬ Free S frame c) x x' := by
    intro x hx
    by_cases hS : S x
    · have hf : Forced S frame x := Classical.byContradiction fun h => hx ⟨hS, h⟩
      refine ⟨(x.1, x.2 + 1), hf.2.1, Joined.single ?_ (fun h => hf.2.1 h.1)⟩
      unfold Adjacent
      omega
    · exact ⟨x, hS, .refl x⟩
  intro a b ha hb
  obtain ⟨a', ha', haa'⟩ := hout a ha
  obtain ⟨b', hb', hbb'⟩ := hout b hb
  have h1 : Joined (fun c => ¬ Free S frame c) a' b' :=
    (hR.2.2.2 a' b' ha' hb').mono (fun c hc h => hc h.1)
  exact (haa'.trans h1).trans (hbb'.symm hb)

theorem rowCellOK_congr {S' : Cell → Prop} {fr : Cell → Side → Nat} {g g' : Cell → Int}
    {c : Cell} (h1 : g (c.1 - 1, c.2) = g' (c.1 - 1, c.2)) (h2 : g c = g' c)
    (h3 : S' (c.1, c.2 + 1) →
      g (c.1 - 1, c.2 + 1) = g' (c.1 - 1, c.2 + 1) ∧ g (c.1, c.2 + 1) = g' (c.1, c.2 + 1))
    (h : RowCellOK S' fr g c) : RowCellOK S' fr g' c := by
  obtain ⟨⟨a1, a2, a3⟩, a4, a5, a6, a7, a8⟩ := h
  refine ⟨⟨?_, ?_, fun hb => ?_⟩, fun hn => ?_, fun hn => ?_, fun hn hf => ?_, fun hn => ?_,
    fun hn => ?_⟩
  · rw [← h1, ← h2]; exact a1
  · rw [← h1, ← h2]; exact a2
  · rw [← h1]; rw [← h1, ← h2] at hb; exact a3 hb
  · rw [← h1]; exact a4 hn
  · rw [← h2]; exact a5 hn
  · rw [← h1]; exact a6 hn hf
  · rw [← h1, ← h2]; exact a7 hn
  · obtain ⟨e1, e2⟩ := h3 hn
    rw [← h1, ← h2, ← e1, ← e2]
    exact a8 hn

theorem rowCellOK_component {S' : Cell → Prop} {fr : Cell → Side → Nat} {g : Cell → Int}
    {r c : Cell} (hc : Component S' r c) :
    RowCellOK (Component S' r) fr g c ↔ RowCellOK S' fr g c := by
  have hiff : ∀ d, Adjacent c d → (Component S' r d ↔ S' d) := fun d hd =>
    ⟨fun h => h.mem, fun h => hc.adjacent hd h⟩
  have a1 := hiff (c.1 - 1, c.2) (by unfold Adjacent; omega)
  have a2 := hiff (c.1 + 1, c.2) (by unfold Adjacent; omega)
  have a3 := hiff (c.1, c.2 - 1) (by unfold Adjacent; omega)
  have a4 := hiff (c.1, c.2 + 1) (by unfold Adjacent; omega)
  unfold RowCellOK
  rw [a1, a2, a3, a4]

/-- **Heights of the free cells.** If the free cells of the region `S`, whose cells are those
of the list `L`, have a tiling with the frame `freeFrame`, there are heights with values in `[0, 2 |L| + 3]` that satisfy the conditions at
every free cell. -/
theorem exists_rowOK_free (hR : IsRegion S) (L : List Cell) (hL : ∀ c, S c ↔ c ∈ L)
    {tile : Cell → WangTile}
    (ht : IsWangTiling (paletteTiles [1, 2, 4, 9]) (Free S frame) (freeFrame S frame) tile) :
    ∃ g : Cell → Int, (∀ c, Free S frame c → RowCellOK (Free S frame) (freeFrame S frame) g c) ∧
      ∀ c, Free S frame c → 0 ≤ g (c.1 - 1, c.2) ∧ g (c.1 - 1, c.2) ≤ 2 * L.length + 3 ∧
        0 ≤ g c ∧ g c ≤ 2 * L.length + 3 := by
  classical
  let S' := Free S frame
  let fr := freeFrame S frame
  have hfin : ∃ cells : List Cell, ∀ c, S' c → c ∈ cells := ⟨L, fun c hc => (hL c).mp hc.1⟩
  have hcompl : Connected (fun c => ¬ S' c) := connected_compl_free hR
  -- heights for the component of every cell
  have hcomp : ∀ r, ∃ g : Cell → Int, S' r →
      (∀ c, Component S' r c → RowCellOK (Component S' r) fr g c) ∧
      ∀ c, Component S' r c → 0 ≤ g (c.1 - 1, c.2) ∧ g (c.1 - 1, c.2) ≤ 2 * L.length + 3 ∧
        0 ≤ g c ∧ g c ≤ 2 * L.length + 3 := by
    intro r
    by_cases hr : S' r
    · let C := Component S' r
      have hC : IsRegion C := isRegion_component hfin hcompl hr
      let LC := L.filter fun c => decide (C c)
      have hLC : ∀ c, C c ↔ c ∈ LC := by
        intro c
        simp only [LC, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => ⟨(hL c).mp h.mem.1, h⟩, fun h => h.2⟩
      have hlen : LC.length ≤ L.length := List.length_filter_le _ _
      have htC : IsWangTiling (paletteTiles [1, 2, 4, 9]) C fr tile := by
        intro c hc
        refine ⟨(ht c hc.mem).1, fun d => ⟨fun hn => ?_, fun hn => ?_⟩⟩
        · exact tiling_agree ht hc.mem d hn.mem
        · have hn' : ¬ S' (neighbor c d) := fun h => hn (hc.adjacent (by
            obtain ⟨x, y⟩ := c
            cases d <;> simp only [neighbor] <;> unfold Adjacent <;> omega) h)
          exact tiling_frame ht hc.mem d hn'
      have hnf : ∀ c, C c → ¬ C (c.1, c.2 + 1) → fr c .south ≠ 1 := by
        intro c hc hn
        have hn' : ¬ S' (c.1, c.2 + 1) := fun h => hn (hc.adjacent (by unfold Adjacent; omega) h)
        by_cases hf : Forced S frame (neighbor c .south)
        · simp only [fr, freeFrame_of_forced hf]
          omega
        · simp only [fr, freeFrame_of_not_forced hf]
          intro h1
          have hS : ¬ S (c.1, c.2 + 1) := by
            intro hS
            exact hn' ⟨hS, by simp only [neighbor] at hf; exact hf⟩
          exact hc.mem.2 ⟨hc.mem.1, hS, h1⟩
      obtain ⟨g, hg, hgb⟩ := exists_rowOK hC hnf LC hLC htC
      exact ⟨g, fun _ => ⟨hg, fun c hc => by have := hgb c hc; omega⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hr⟩
  -- a representative of every component: its first cell in the list
  let rep : Cell → Cell := fun c => (L.find? fun d => decide (Component S' c d)).getD c
  have hrep : ∀ c, S' c → Component S' c (rep c) := by
    intro c hc
    simp only [rep]
    cases hfind : L.find? (fun d => decide (Component S' c d)) with
    | none =>
      have := List.find?_eq_none.mp hfind c ((hL c).mp hc.1)
      simp only [decide_eq_true_eq] at this
      exact absurd (component_self hc) this
    | some d =>
      have := List.find?_some hfind
      simp only [decide_eq_true_eq] at this
      exact this
  have hrep_eq : ∀ c c', Component S' c c' → rep c = rep c' := by
    intro c c' h
    have hfun : (fun d => decide (Component S' c d)) = (fun d => decide (Component S' c' d)) := by
      funext d
      apply decide_eq_decide.mpr
      exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
    simp only [rep, hfun]
    cases hfind : L.find? (fun d => decide (Component S' c' d)) with
    | none =>
      have h1 := List.find?_eq_none.mp hfind c' ((hL c').mp h.mem.1)
      simp only [decide_eq_true_eq] at h1
      exact absurd (component_self h.mem) h1
    | some d => rfl
  let gs : Cell → Cell → Int := fun r => Classical.choose (hcomp r)
  have hgs : ∀ r, S' r → (∀ c, Component S' r c → RowCellOK (Component S' r) fr (gs r) c) ∧
      ∀ c, Component S' r c → 0 ≤ gs r (c.1 - 1, c.2) ∧ gs r (c.1 - 1, c.2) ≤ 2 * L.length + 3 ∧
        0 ≤ gs r c ∧ gs r c ≤ 2 * L.length + 3 := fun r => Classical.choose_spec (hcomp r)
  let G : Cell → Int := fun v =>
    if S' v then gs (rep v) v else if S' (v.1 + 1, v.2) then gs (rep (v.1 + 1, v.2)) v else 0
  -- the heights at the cuts of a free cell are those of its component
  have hG : ∀ c, S' c → G (c.1 - 1, c.2) = gs (rep c) (c.1 - 1, c.2) ∧ G c = gs (rep c) c ∧
      (S' (c.1, c.2 + 1) → G (c.1 - 1, c.2 + 1) = gs (rep c) (c.1 - 1, c.2 + 1) ∧
        G (c.1, c.2 + 1) = gs (rep c) (c.1, c.2 + 1)) := by
    intro c hc
    have hadj : ∀ d, Adjacent c d → S' d → rep d = rep c := fun d hd hS =>
      (hrep_eq c d ((component_self hc).adjacent hd hS)).symm
    refine ⟨?_, ?_, fun hb => ⟨?_, ?_⟩⟩
    · simp only [G]
      by_cases h1 : S' (c.1 - 1, c.2)
      · rw [ite_eq_left h1, hadj _ (by unfold Adjacent; omega) h1]
      · rw [ite_eq_right h1]
        simp only [Int.sub_add_cancel]
        rw [ite_eq_left hc]
    · simp only [G]
      rw [ite_eq_left hc]
    · have hb' : rep (c.1, c.2 + 1) = rep c := hadj _ (by unfold Adjacent; omega) hb
      simp only [G]
      by_cases h1 : S' (c.1 - 1, c.2 + 1)
      · rw [ite_eq_left h1]
        have : rep (c.1 - 1, c.2 + 1) = rep (c.1, c.2 + 1) :=
          (hrep_eq _ _ ((component_self hb).adjacent (by unfold Adjacent; omega) h1)).symm
        rw [this, hb']
      · rw [ite_eq_right h1]
        simp only [Int.sub_add_cancel]
        rw [ite_eq_left hb, hb']
    · have hb' : rep (c.1, c.2 + 1) = rep c := hadj _ (by unfold Adjacent; omega) hb
      simp only [G]
      rw [ite_eq_left hb, hb']
  refine ⟨G, fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := hG c hc
    have hcr : Component S' (rep c) c := (hrep c hc).symm
    have hok := (hgs (rep c) hcr.1).1 c hcr
    rw [rowCellOK_component hcr] at hok
    exact rowCellOK_congr e1.symm e2.symm (fun hb => ⟨(e3 hb).1.symm, (e3 hb).2.symm⟩) hok
  · obtain ⟨e1, e2, -⟩ := hG c hc
    have hcr : Component S' (rep c) c := (hrep c hc).symm
    have := (hgs (rep c) hcr.1).2 c hcr
    rw [e1, e2]
    exact this

end

end Tiling.Wang4
