module

public import Tiling.Rect2.MachStage
import Lean.Elab.Tactic.Omega

/-!
# Tilings by one rectangle: anchors of row pieces and column pieces

Let `a, b > 0`. Every maximal run of cells of a set `S` in a row is cut, from its west end, into
pieces of length `a` (the last piece may be shorter); `AX a S px c` says that the cell `c` lies in
the piece that starts at the column `px`. In the same way every maximal run in a column is cut
from its south end into pieces of length `b`, and `AY b S py c` says that `c` lies in the piece
that starts at the row `py` (`AY` is `AX` for the transposed set).

In a tiling of `S` by translates of the rectangle `a × b`, the tile that contains a cell `c` has
the lower left cell `(px, py)` with `AX a S px c` and `AY b S py c` (`AX.tile`, `AY.tile`): a
row run is the disjoint union of the rows of its tiles. Hence (`tileable_one_iff_anchorOK`) a
finite set of cells with positive coordinates has a tiling exactly if for every cell `c` the
rectangle at the anchor `(px, py)` of `c` lies in `S` and all its cells have the same anchor
(`AnchorOK`). In a tiling `B` the tiles are exactly the rectangles at the cells that are their
own anchor (`mem_tiling_one_iff`). These conditions are monotone inductive definitions and
first-order tests, so that they are computed by one stage in polynomial time.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-! ## Row pieces -/

/-- `AX a S px c`: the cell `c` lies in the piece of its row run that starts at the column
`px`, where row runs are cut into pieces of length `a` from their west end. -/
inductive AX (a : Nat) (S : Cell → Prop) : Int → Cell → Prop
  /-- A cell without a west neighbor in `S` starts a piece. -/
  | start {c : Cell} : S c → ¬ S (c.1 - 1, c.2) → AX a S c.1 c
  /-- The east neighbor of a cell continues the piece if the piece is shorter than `a`. -/
  | cont {px : Int} {c : Cell} : AX a S px c → S (c.1 + 1, c.2) → c.1 + 1 < px + a →
      AX a S px (c.1 + 1, c.2)
  /-- The east neighbor of the last cell of a full piece starts a new piece. -/
  | next {px : Int} {c : Cell} : AX a S px c → S (c.1 + 1, c.2) → c.1 + 1 = px + a →
      AX a S (c.1 + 1) (c.1 + 1, c.2)

namespace AX

variable {a : Nat} {S : Cell → Prop}

theorem mem {px : Int} {c : Cell} (h : AX a S px c) : S c := by
  induction h with
  | start hS _ => exact hS
  | cont _ hS _ _ => exact hS
  | next _ hS _ _ => exact hS

theorem range (ha : 0 < a) {px : Int} {c : Cell} (h : AX a S px c) : px ≤ c.1 ∧ c.1 < px + a := by
  induction h with
  | start => omega
  | cont _ _ hlt ih => dsimp only; omega
  | next _ _ heq _ => dsimp only; omega

/-- The cell that starts the piece belongs to `S`. -/
theorem start_mem {px : Int} {c : Cell} (h : AX a S px c) : S (px, c.2) := by
  induction h with
  | start hS _ => exact hS
  | cont _ _ _ ih => exact ih
  | next _ hS _ _ => exact hS

theorem west_eq {c c' : Cell} (h : (c'.1 + 1, c'.2) = c) : (c.1 - 1, c.2) = c' := by
  rw [← h]
  exact Prod.ext (by dsimp only; omega) rfl

/-- **The piece of a cell is unique.** -/
theorem unique {px : Int} {c : Cell} (h : AX a S px c) :
    ∀ {px' : Int} {c' : Cell}, AX a S px' c' → c' = c → px' = px := by
  induction h with
  | @start c hS hnS =>
    intro px' c' h' hc'
    cases h' with
    | start => rw [hc']
    | @cont _ c'' h'' _ _ => exact absurd (by rw [west_eq hc']; exact h''.mem) hnS
    | @next _ c'' h'' _ _ => exact absurd (by rw [west_eq hc']; exact h''.mem) hnS
  | @cont px c h hS hlt ih =>
    intro px' c' h' hc'
    have e : ∀ {c'' : Cell}, (c''.1 + 1, c''.2) = c' → c'' = c := fun he => by
      rw [hc'] at he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      dsimp only at h1 h2
      exact Prod.ext (by omega) h2
    cases h' with
    | start hS' hnS' =>
      rw [hc'] at hnS'
      have e1 : (((c.1 + 1, c.2) : Cell).1 - 1, ((c.1 + 1, c.2) : Cell).2) = c :=
        Prod.ext (by dsimp only; omega) rfl
      rw [e1] at hnS'
      exact absurd h.mem hnS'
    | cont h'' _ _ => exact ih h'' (e rfl)
    | next h'' _ heq =>
      have := ih h'' (e rfl)
      have e' := e rfl
      subst this e'
      omega
  | @next px c h hS heq ih =>
    intro px' c' h' hc'
    have e : ∀ {c'' : Cell}, (c''.1 + 1, c''.2) = c' → c'' = c := fun he => by
      rw [hc'] at he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      dsimp only at h1 h2
      exact Prod.ext (by omega) h2
    cases h' with
    | start hS' hnS' =>
      rw [hc'] at hnS'
      have e1 : (((c.1 + 1, c.2) : Cell).1 - 1, ((c.1 + 1, c.2) : Cell).2) = c :=
        Prod.ext (by dsimp only; omega) rfl
      rw [e1] at hnS'
      exact absurd h.mem hnS'
    | cont h'' _ hlt =>
      have := ih h'' (e rfl)
      have e' := e rfl
      subst this e'
      omega
    | next h'' _ _ =>
      have e' := e rfl
      subst e'
      rfl

/-- **Every cell lies in a piece**, for sets whose cells have positive first coordinates. -/
theorem exists_of (ha : 0 < a) (hpos : ∀ c, S c → 1 ≤ c.1) :
    ∀ (k : Nat) (c : Cell), c.1.toNat ≤ k → S c → ∃ px, AX a S px c := by
  intro k
  induction k with
  | zero =>
    intro c hk hc
    have := hpos c hc
    omega
  | succ k ih =>
    intro c hk hc
    by_cases hw : S (c.1 - 1, c.2)
    · have h1 := hpos _ hw
      dsimp only at h1
      obtain ⟨px, hpx⟩ := ih (c.1 - 1, c.2) (by dsimp only; omega) hw
      have hr := hpx.range ha
      dsimp only at hr
      have hc' : ((c.1 - 1 + 1, c.2) : Cell) = c := Prod.ext (by dsimp only; omega) rfl
      by_cases hlt : c.1 - 1 + 1 < px + a
      · have := AX.cont hpx (by dsimp only; rw [hc']; exact hc) hlt
        rw [hc'] at this
        exact ⟨px, this⟩
      · have := AX.next hpx (by dsimp only; rw [hc']; exact hc) (by dsimp only; omega)
        rw [hc'] at this
        exact ⟨_, this⟩
    · exact ⟨c.1, AX.start hc hw⟩

theorem exists_pos (ha : 0 < a) (hpos : ∀ c, S c → 1 ≤ c.1) {c : Cell} (hc : S c) :
    ∃ px, AX a S px c :=
  exists_of ha hpos c.1.toNat c (Nat.le_refl _) hc

/-- **The tile of a cell starts its piece.** In a tiling of `S` by the rectangle `a × b`, the
tile that contains a cell `c` with `AX a S px c` has the first coordinate `px`. -/
theorem tile {b : Nat} {placed : List (Nat × Nat × Cell)} (hT : IsRectTiling [(a, b)] S placed)
    {px : Int} {c : Cell} (h : AX a S px c) :
    ∀ t, t ∈ placed → Covers t c → t.2.2.1 = px := by
  have hsz : ∀ t, t ∈ placed → t.1 = a ∧ t.2.1 = b := fun t ht => by
    have := List.mem_singleton.mp (tiling_size hT ht)
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  induction h with
  | @start c hS hnS =>
    intro t ht hct
    have hs := hsz t ht
    unfold Covers InRect at hct
    apply Classical.byContradiction
    intro hne
    apply hnS
    exact tiling_mem hT ht (by unfold Covers InRect; dsimp only; omega)
  | @cont px c h' hS hlt ih =>
    intro t ht hct
    obtain ⟨t0, ht0, hc0⟩ := tiling_cover hT h'.mem
    have e0 := ih t0 ht0 hc0
    have hs0 := hsz t0 ht0
    have hc1 : Covers t0 (c.1 + 1, c.2) := by
      unfold Covers InRect at hc0 ⊢; dsimp only; omega
    rw [tiling_eq_of_covers hT ht ht0 hct hc1]
    exact e0
  | @next px c h' hS heq ih =>
    intro t ht hct
    obtain ⟨t0, ht0, hc0⟩ := tiling_cover hT h'.mem
    have e0 := ih t0 ht0 hc0
    have hs0 := hsz t0 ht0
    have hs := hsz t ht
    unfold Covers InRect at hct hc0
    dsimp only at hct hc0 ⊢
    apply Classical.byContradiction
    intro hne
    have hcov : Covers t c := by unfold Covers InRect; omega
    have := tiling_eq_of_covers hT ht ht0 hcov (by unfold Covers InRect; omega)
    subst this
    omega

end AX

/-! ## Column pieces -/

/-- `AY b S py c`: the cell `c` lies in the piece of its column run that starts at the row
`py`, where column runs are cut into pieces of length `b` from their south end. -/
def AY (b : Nat) (S : Cell → Prop) (py : Int) (c : Cell) : Prop :=
  AX b (Topo.transpose S) py (c.2, c.1)

/-- A tile with its coordinates exchanged. -/
def trT (t : Nat × Nat × Cell) : Nat × Nat × Cell := (t.2.1, t.1, (t.2.2.2, t.2.2.1))

theorem covers_trT (t : Nat × Nat × Cell) (c : Cell) : Covers (trT t) (c.2, c.1) ↔ Covers t c := by
  unfold Covers InRect trT; dsimp only; omega

/-- The transposed tiling. -/
theorem isRectTiling_transpose {sizes : List (Nat × Nat)} {S : Cell → Prop}
    {placed : List (Nat × Nat × Cell)} (h : IsRectTiling sizes S placed) :
    IsRectTiling (trSizes sizes) (Topo.transpose S) (placed.map trT) := by
  refine ⟨fun t ht => ?_, ?_, fun c => ?_⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact List.mem_map.mpr ⟨_, tiling_size h ht', rfl⟩
  · refine List.pairwise_map.mpr (h.2.1.imp (fun {t t'} hdis c hc => hdis (c.2, c.1) ⟨?_, ?_⟩))
    · have := hc.1; unfold trT InRect at this; unfold InRect; dsimp only at this ⊢; omega
    · have := hc.2; unfold trT InRect at this; unfold InRect; dsimp only at this ⊢; omega
  · unfold Topo.transpose
    rw [h.2.2 (c.2, c.1)]
    constructor
    · rintro ⟨t, ht, hc⟩
      refine ⟨_, List.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
      unfold trT InRect at *; dsimp only at *; omega
    · rintro ⟨t', ht', hc⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
      refine ⟨t, ht, ?_⟩
      unfold trT InRect at *; dsimp only at *; omega

namespace AY

variable {b : Nat} {S : Cell → Prop}

theorem start {c : Cell} (hS : S c) (hn : ¬ S (c.1, c.2 - 1)) : AY b S c.2 c :=
  AX.start (S := Topo.transpose S) (c := (c.2, c.1)) hS hn

theorem cont {py : Int} {c : Cell} (h : AY b S py c) (hS : S (c.1, c.2 + 1))
    (hlt : c.2 + 1 < py + b) : AY b S py (c.1, c.2 + 1) :=
  AX.cont (S := Topo.transpose S) (show AX b (Topo.transpose S) py (c.2, c.1) from h) hS hlt

theorem next {py : Int} {c : Cell} (h : AY b S py c) (hS : S (c.1, c.2 + 1))
    (heq : c.2 + 1 = py + b) : AY b S (c.2 + 1) (c.1, c.2 + 1) :=
  AX.next (S := Topo.transpose S) (show AX b (Topo.transpose S) py (c.2, c.1) from h) hS heq

theorem mem {py : Int} {c : Cell} (h : AY b S py c) : S c := by
  have := AX.mem (show AX b (Topo.transpose S) py (c.2, c.1) from h)
  exact this

theorem range (hb : 0 < b) {py : Int} {c : Cell} (h : AY b S py c) : py ≤ c.2 ∧ c.2 < py + b :=
  AX.range hb (show AX b (Topo.transpose S) py (c.2, c.1) from h)

theorem start_mem {py : Int} {c : Cell} (h : AY b S py c) : S (c.1, py) := by
  have := AX.start_mem (show AX b (Topo.transpose S) py (c.2, c.1) from h)
  exact this

theorem unique {py py' : Int} {c : Cell} (h : AY b S py c) (h' : AY b S py' c) : py' = py :=
  AX.unique (show AX b (Topo.transpose S) py (c.2, c.1) from h)
    (show AX b (Topo.transpose S) py' (c.2, c.1) from h') rfl

theorem exists_pos (hb : 0 < b) (hpos : ∀ c, S c → 1 ≤ c.2) {c : Cell} (hc : S c) :
    ∃ py, AY b S py c :=
  AX.exists_pos hb (fun c' hc' => hpos (c'.2, c'.1) hc') (c := (c.2, c.1)) hc

theorem tile {a : Nat} {placed : List (Nat × Nat × Cell)} (hT : IsRectTiling [(a, b)] S placed)
    {py : Int} {c : Cell} (h : AY b S py c) : ∀ t, t ∈ placed → Covers t c → t.2.2.2 = py := by
  intro t ht hct
  have hT' := isRectTiling_transpose hT
  have := AX.tile hT' h (trT t) (List.mem_map.mpr ⟨t, ht, rfl⟩) ((covers_trT t c).mpr hct)
  exact this

end AY

/-! ## The anchors -/

/-- The test of a cell: its anchor `(px, py)` is defined, and the rectangle `a × b` at the anchor
lies in `S` and consists of cells with the same anchor. -/
def AnchorOK (a b : Nat) (S : Cell → Prop) (c : Cell) : Prop :=
  ∃ px py : Int, AX a S px c ∧ AY b S py c ∧ ∀ i j : Nat, i < a → j < b →
    S (px + i, py + j) ∧ AX a S px (px + i, py + j) ∧ AY b S py (px + i, py + j)

/-- The cells of a set with positive coordinates. -/
def PosCells (S : Cell → Prop) : Prop := ∀ c, S c → 1 ≤ c.1 ∧ 1 ≤ c.2

theorem posCells_wordCells (u : List Bool) : PosCells (wordCells u) := fun c hc => by
  have := wordCells_bound u c hc
  omega

/-- **Tilings by one rectangle.** A finite set of cells with positive coordinates has a tiling
by the rectangle `a × b` exactly if every cell passes the test of anchors. -/
theorem tileable_one_iff_anchorOK {a b : Nat} (ha : 0 < a) (hb : 0 < b) {S : Cell → Prop}
    (hpos : PosCells S) (hfin : IsFinite S) :
    Tileable [(a, b)] S ↔ ∀ c, S c → AnchorOK a b S c := by
  classical
  constructor
  · rintro ⟨placed, hT⟩ c hc
    obtain ⟨px, hpx⟩ := AX.exists_pos ha (fun c h => (hpos c h).1) hc
    obtain ⟨py, hpy⟩ := AY.exists_pos hb (fun c h => (hpos c h).2) hc
    obtain ⟨t, ht, hct⟩ := tiling_cover hT hc
    have e1 := AX.tile hT hpx t ht hct
    have e2 := AY.tile hT hpy t ht hct
    have hs := List.mem_singleton.mp (tiling_size hT ht)
    have s1 : t.1 = a := congrArg Prod.fst hs
    have s2 : t.2.1 = b := congrArg Prod.snd hs
    refine ⟨px, py, hpx, hpy, fun i j hi hj => ?_⟩
    have hcov : Covers t (px + i, py + j) := by
      unfold Covers InRect; dsimp only; omega
    have hS := tiling_mem hT ht hcov
    obtain ⟨px', hpx'⟩ := AX.exists_pos ha (fun c h => (hpos c h).1) hS
    obtain ⟨py', hpy'⟩ := AY.exists_pos hb (fun c h => (hpos c h).2) hS
    have e3 := AX.tile hT hpx' t ht hcov
    have e4 := AY.tile hT hpy' t ht hcov
    refine ⟨hS, ?_, ?_⟩
    · have e : px' = px := by omega
      rw [e] at hpx'
      exact hpx'
    · have e : py' = py := by omega
      rw [e] at hpy'
      exact hpy'
  · intro hall
    obtain ⟨cells, hcells⟩ := hfin
    let anch : Cell → Cell := fun c =>
      if h : AnchorOK a b S c then (Classical.choose h, Classical.choose (Classical.choose_spec h))
      else c
    have hanch : ∀ c, S c → AX a S (anch c).1 c ∧ AY b S (anch c).2 c ∧ ∀ i j : Nat, i < a →
        j < b → S ((anch c).1 + i, (anch c).2 + j) ∧ AX a S (anch c).1 ((anch c).1 + i,
          (anch c).2 + j) ∧ AY b S (anch c).2 ((anch c).1 + i, (anch c).2 + j) := by
      intro c hc
      have h := hall c hc
      have e : anch c = (Classical.choose h, Classical.choose (Classical.choose_spec h)) := by
        show (if h : AnchorOK a b S c then _ else c) = _
        rw [dite_eq_left h]
      rw [e]
      exact Classical.choose_spec (Classical.choose_spec h)
    -- the cells of a rectangle at an anchor
    have hin : ∀ c d, S c → Covers (a, b, anch c) d → S d ∧ AX a S (anch c).1 d ∧
        AY b S (anch c).2 d := by
      intro c d hc hd
      unfold Covers InRect at hd
      dsimp only at hd
      have := (hanch c hc).2.2 (d.1 - (anch c).1).toNat (d.2 - (anch c).2).toNat
        (by omega) (by omega)
      rwa [show (((anch c).1 + (((d.1 - (anch c).1).toNat : Nat) : Int),
        (anch c).2 + (((d.2 - (anch c).2).toNat : Nat) : Int)) : Cell) = d from
          Prod.ext (by dsimp only; omega) (by dsimp only; omega)] at this
    have hmem : ∀ t, t ∈ dedup ((cells.filter (fun c => decide (S c))).map
        (fun c => (a, b, anch c))) ↔ ∃ c, S c ∧ t = (a, b, anch c) := by
      intro t
      rw [mem_dedup, List.mem_map]
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c, of_decide_eq_true (List.mem_filter.mp hc).2, rfl⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c, List.mem_filter.mpr ⟨hcells c hc, decide_eq_true hc⟩, rfl⟩
    refine ⟨dedup ((cells.filter (fun c => decide (S c))).map (fun c => (a, b, anch c))),
      fun t ht => ?_, ?_, fun d => ?_⟩
    · obtain ⟨c, _, rfl⟩ := (hmem t).mp ht
      exact List.mem_singleton.mpr rfl
    · refine List.Pairwise.imp_of_mem (fun {t t'} ht ht' hne d hd => hne ?_) (nodup_dedup _)
      obtain ⟨c, hc, rfl⟩ := (hmem t).mp ht
      obtain ⟨c', hc', rfl⟩ := (hmem t').mp ht'
      obtain ⟨_, h1, h2⟩ := hin c d hc hd.1
      obtain ⟨_, h1', h2'⟩ := hin c' d hc' hd.2
      have e1 := AX.unique h1 h1' rfl
      have e2 := AY.unique h2 h2'
      rw [show anch c' = anch c from Prod.ext e1 e2]
    · constructor
      · intro hd
        refine ⟨(a, b, anch d), (hmem _).mpr ⟨d, hd, rfl⟩, ?_⟩
        have r1 := AX.range ha (hanch d hd).1
        have r2 := AY.range hb (hanch d hd).2.1
        unfold InRect; dsimp only; omega
      · rintro ⟨t, ht, hdt⟩
        obtain ⟨c, hc, rfl⟩ := (hmem t).mp ht
        exact (hin c d hc hdt).1

/-- **The tiles of a tiling by one rectangle** are the rectangles at the cells that are their
own anchor. -/
theorem mem_tiling_one_iff {a b : Nat} (ha : 0 < a) (hb : 0 < b) {S : Cell → Prop}
    (hpos : PosCells S) {B : List (Nat × Nat × Cell)} (hB : IsRectTiling [(a, b)] S B) (q : Cell) :
    (a, b, q) ∈ B ↔ S q ∧ AX a S q.1 q ∧ AY b S q.2 q := by
  constructor
  · intro hq
    have hcov : Covers (a, b, q) q := by unfold Covers InRect; dsimp only; omega
    have hS := tiling_mem hB hq hcov
    obtain ⟨px, hpx⟩ := AX.exists_pos ha (fun c h => (hpos c h).1) hS
    obtain ⟨py, hpy⟩ := AY.exists_pos hb (fun c h => (hpos c h).2) hS
    have e1 := AX.tile hB hpx _ hq hcov
    have e2 := AY.tile hB hpy _ hq hcov
    dsimp only at e1 e2
    rw [e1, e2]
    exact ⟨hS, hpx, hpy⟩
  · rintro ⟨hS, h1, h2⟩
    obtain ⟨t, ht, hct⟩ := tiling_cover hB hS
    have e1 := AX.tile hB h1 t ht hct
    have e2 := AY.tile hB h2 t ht hct
    have hs := List.mem_singleton.mp (tiling_size hB ht)
    have s1 : t.1 = a := congrArg Prod.fst hs
    have s2 : t.2.1 = b := congrArg Prod.snd hs
    rw [show ((a, b, q) : Nat × Nat × Cell) = t from
      Prod.ext s1.symm (Prod.ext s2.symm (Prod.ext e1.symm e2.symm))]
    exact ht

end Tiling.Rect2
