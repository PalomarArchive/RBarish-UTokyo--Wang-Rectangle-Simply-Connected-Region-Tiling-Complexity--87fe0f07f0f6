module

public import Tiling.Rect2.BarSlabW
public import Tiling.Rect2.LabelExist
import Lean.Elab.Tactic.Omega

/-!
# A bar and a second rectangle: one round of the procedure

The procedure for the bar `m × 1` and the slab `r × s` (`m, s ≥ 2`, `r ≥ 1`, `gcd(m, r) = 1`)
works on a region `D` as follows. If `D` has a short row, it removes the row
(`tileable_short_row`). Otherwise it computes the labels `β` of the boundary points from a
boundary point `o` (`BLabels`), chooses a boundary point `v` of the greatest height, and removes
the tile selected at `v` (`selTile`), which is determined by the last syllable of `β v` and by
the side of `v` on which the cells of `D` lie.

`tileable_iff_selected`: a region without short rows has a tiling exactly if the selected tile
is defined, lies in the region, and the rest has a tiling. The direction from left to right
combines the existence of labels (`exists_ltiling`), their agreement with `β` on the boundary
(`LTiling.fits_of_blabels`), the existence of a preferred labeled tiling (`exists_preferred`),
and the selected bar or slab (`SelectHyp.bar_north`, `bar_south`, `slab_east`, `slab_west`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

variable {m r s : Nat} {D : Cell → Prop}

/-- **Preferred labeled tilings exist** if some labeled tiling fits the boundary labels. -/
theorem exists_preferred {β : Cell → FP m s} {pts : List Cell}
    (h : ∃ T : LTiling m r s D, T.Fits β) : ∃ T : LTiling m r s D, T.Preferred β pts := by
  obtain ⟨T₀, hT₀⟩ := h
  obtain ⟨W, hW, hW'⟩ := exists_first
    (fun n => ¬ ∃ T : LTiling m r s D, T.Fits β ∧ weight T.lam pts = n)
    ⟨weight T₀.lam pts, fun hn => hn ⟨T₀, hT₀, rfl⟩⟩
  obtain ⟨T₁, hT₁, hW₁⟩ := Classical.not_not.mp hW
  obtain ⟨N, hN, hN'⟩ := exists_first
    (fun n => ¬ ∃ T : LTiling m r s D, T.Fits β ∧ weight T.lam pts = W ∧ nslabs s T.placed = n)
    ⟨nslabs s T₁.placed, fun hn => hn ⟨T₁, hT₁, hW₁, rfl⟩⟩
  obtain ⟨T, hT, hTW, hTN⟩ := Classical.not_not.mp hN
  refine ⟨T, hT, fun T' hT' => ?_⟩
  by_cases hlt : weight T.lam pts < weight T'.lam pts
  · exact Or.inl hlt
  · right
    have hge : W ≤ weight T'.lam pts := by
      apply Classical.byContradiction
      intro h
      exact hW' _ (by omega) ⟨T', hT', rfl⟩
    have heq : weight T'.lam pts = W := by omega
    refine ⟨by omega, ?_⟩
    apply Classical.byContradiction
    intro h
    exact hN' _ (by omega) ⟨T', hT', heq, rfl⟩

/-- **The selected tile** at a boundary point `(x, y)` with label `g`. If `g` ends with `H^e`,
it is the bar at `(x - e, y)` if the cell `(x, y)` belongs to the set (`inNE = true`), and the
bar at `(x - e, y - 1)` otherwise. If `g` ends with `V^e`, it is the slab at `(x, y - e)` if
the cell `(x, y)` belongs to the set, and the slab at `(x - r, y - e)` otherwise. -/
def selTile {m s : Nat} (r : Nat) (inNE : Bool) (x y : Int) (g : FP m s) :
    Option (Nat × Nat × Cell) :=
  match g.last with
  | some (true, e) => some (if inNE then (m, 1, (x - e, y)) else (m, 1, (x - e, y - 1)))
  | some (false, e) => some (if inNE then (r, s, (x, y - e)) else (r, s, (x - r, y - e)))
  | none => none

/-- **The selected tile belongs to a tiling.** Let `D` have no short row, let some labeled
tiling of `D` fit the boundary labels `β`, of height at most `M ≥ 1`, and let `(x, y)` be a
boundary point of height `M`. Then the tile selected at `(x, y)` is defined and belongs to some
tiling of `D`. -/
theorem select_tile (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r) (hmr : Nat.Coprime m r)
    {β : Cell → FP m s} {pts : List Cell} (hpts : PointList D pts) {M : Nat} (hM1 : 1 ≤ M)
    (hM : ∀ x y, IsBoundaryPoint D x y → (β (x, y)).len ≤ M)
    (hshort : ∀ x y w, 1 ≤ w → w < r → ¬ IsRow D x y (w * m))
    (hfit : ∃ T : LTiling m r s D, T.Fits β) {x y : Int} (hv : IsBoundaryPoint D x y)
    (hvM : (β (x, y)).len = M) (inNE : Bool) (hinNE : inNE = true ↔ D (x, y)) :
    ∃ Q, selTile r inNE x y (β (x, y)) = some Q ∧
      (∃ placed, IsRectTiling (barSizes m r s) D placed ∧ Q ∈ placed) ∧
      ∃ c c', Covers Q c ∧ ¬ D c' ∧ Adjacent c c' := by
  obtain ⟨T, hT⟩ := exists_preferred (pts := pts) hfit
  have H : SelectHyp T β pts M := ⟨hm, hs, hr, hmr, hpts, hM1, hM, hT, hshort⟩
  unfold selTile
  rcases hl : (β (x, y)).last with _ | ⟨k, e⟩
  · exfalso
    have : (β (x, y)).word = [] := by
      have h0 : (β (x, y)).word.head? = none := hl
      exact List.head?_eq_none_iff.mp h0
    have : (β (x, y)).len = 0 := by unfold FP.len; rw [this]; rfl
    omega
  · cases k
    · -- a label ending with a power of `V`
      obtain ⟨_, he0, he1, _, _⟩ := FP.of_last_V _ hl
      obtain ⟨c1, c2⟩ := H.cells_V hv hvM hl
      by_cases hN : D (x, y)
      · rw [show inNE = true from hinNE.mpr hN]
        refine ⟨_, rfl, H.slab_east hv hvM hl hN, (x, y), (x - 1, y), ?_, ?_, ?_⟩
        · show Covers (r, s, (x, y - (e : Int))) (x, y)
          unfold Covers InRect; dsimp only; omega
        · intro hW
          exact hv.2 ⟨hN, hW, c2.mp hW, c1.mp hN⟩
        · unfold Adjacent; dsimp only; omega
      · have hf : inNE = false := by
          cases inNE
          · rfl
          · exact absurd (hinNE.mp rfl) hN
        rw [hf]
        have hW : D (x - 1, y) := by
          rcases hv.1 with h | h | h | h
          · exact absurd h hN
          · exact h
          · exact c2.mpr h
          · exact absurd (c1.mpr h) hN
        refine ⟨_, rfl, H.slab_west hv hvM hl hW, (x - 1, y), (x, y), ?_, hN, ?_⟩
        · show Covers (r, s, (x - (r : Int), y - (e : Int))) (x - 1, y)
          unfold Covers InRect; dsimp only; omega
        · unfold Adjacent; dsimp only; omega
    · -- a label ending with a power of `H`
      obtain ⟨_, he0, he1, _, _⟩ := FP.of_last_H _ hl
      obtain ⟨c1, c2⟩ := H.cells_H hv hvM hl
      by_cases hN : D (x, y)
      · rw [show inNE = true from hinNE.mpr hN]
        refine ⟨_, rfl, ⟨T.placed, T.tiling, H.bar_north hv hvM hl hN⟩, (x, y), (x, y - 1),
          ?_, ?_, ?_⟩
        · show Covers (m, 1, (x - (e : Int), y)) (x, y)
          unfold Covers InRect; dsimp only; omega
        · intro hS
          exact hv.2 ⟨hN, c1.mp hN, c2.mp hS, hS⟩
        · unfold Adjacent; dsimp only; omega
      · have hf : inNE = false := by
          cases inNE
          · rfl
          · exact absurd (hinNE.mp rfl) hN
        rw [hf]
        have hS : D (x, y - 1) := by
          rcases hv.1 with h | h | h | h
          · exact absurd h hN
          · exact absurd (c1.mpr h) hN
          · exact c2.mpr h
          · exact h
        refine ⟨_, rfl, ⟨T.placed, T.tiling, H.bar_south hv hvM hl hS⟩, (x, y - 1), (x, y),
          ?_, hN, ?_⟩
        · show Covers (m, 1, (x - (e : Int), y - 1)) (x, y - 1)
          unfold Covers InRect; dsimp only; omega
        · unfold Adjacent; dsimp only; omega

/-- Boundary labels computed from a boundary point `o`: every boundary point `p` is reached
from `o` by a walk along boundary edges, with labels that start with `1` at `o`, change by
`bmove` along every edge, and end with `β p`. -/
def BLabels {m s : Nat} (D : Cell → Prop) (o : Cell) (β : Cell → FP m s) : Prop :=
  ∀ x y, IsBoundaryPoint D x y → ∃ l : List (Cell × FP m s), l.head? = some (o, FP.one) ∧
    l.getLast? = some ((x, y), β (x, y)) ∧
    ∀ st, st ∈ Topo.steps l → Topo.BEdge D st.1.1 st.2.1 ∧ st.2.2 = bmove st.1.1 st.2.1 st.1.2

/-- A labeled tiling with the label `1` at `o` fits boundary labels computed from `o`. -/
theorem LTiling.fits_of_blabels (T : LTiling m r s D) {o : Cell} {β : Cell → FP m s}
    (hβ : BLabels D o β) (hT : T.lam o = FP.one) : T.Fits β := by
  intro x y hp
  obtain ⟨l, h1, h2, h3⟩ := hβ x y hp
  have key : ∀ (l : List (Cell × FP m s)) (a b : Cell × FP m s), l.head? = some a →
      l.getLast? = some b →
      (∀ st, st ∈ Topo.steps l → Topo.BEdge D st.1.1 st.2.1 ∧
        st.2.2 = bmove st.1.1 st.2.1 st.1.2) →
      T.lam a.1 = a.2 → T.lam b.1 = b.2 := by
    intro l
    induction l with
    | nil => intro a b ha; simp at ha
    | cons c l ih =>
      intro a b ha hb hst hab
      simp only [List.head?_cons, Option.some.injEq] at ha
      subst ha
      cases l with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hb
        subst hb
        exact hab
      | cons d l =>
        have hcd := hst (c, d) (by rw [Topo.steps_cons_cons]; exact List.mem_cons_self)
        have hd : T.lam d.1 = d.2 := by rw [T.lam_bEdge hcd.1, hab, ← hcd.2]
        exact ih d b rfl (by rw [List.getLast?_cons_cons] at hb; exact hb)
          (fun st hs => hst st (by rw [Topo.steps_cons_cons]; exact List.mem_cons_of_mem _ hs)) hd
  exact key l (o, FP.one) ((x, y), β (x, y)) h1 h2 h3 hT

/-- A step along a boundary edge from the identity gives an element with one syllable. -/
theorem len_bmove_one (hm : 2 ≤ m) (hs : 2 ≤ s) (p q : Cell) :
    (bmove p q (FP.one : FP m s)).len = 1 := by
  have hm1 : ¬ (m : Int) ∣ 1 := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
  have hm1' : ¬ (m : Int) ∣ -1 := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
  have hs1 : ¬ (s : Int) ∣ 1 := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
  have hs1' : ¬ (s : Int) ∣ -1 := not_dvd_of_abs_lt (by omega) (by omega) (by omega)
  unfold bmove
  split
  · rw [FP.len_hz _ (FP.not_ends_one true) (by omega) hm1]; rfl
  · split
    · rw [FP.len_vz _ (FP.not_ends_one false) (by omega) hs1]; rfl
    · split
      · rw [FP.len_hz _ (FP.not_ends_one true) (by omega) hm1']; rfl
      · rw [FP.len_vz _ (FP.not_ends_one false) (by omega) hs1']; rfl

/-- The cells of a tile with positive sides. -/
theorem selTile_size {inNE : Bool} {x y : Int} {g : FP m s} {Q : Nat × Nat × Cell}
    (h : selTile r inNE x y g = some Q) : (Q.1, Q.2.1) ∈ barSizes m r s := by
  unfold selTile at h
  split at h
  · cases h
    cases inNE
    · exact List.mem_cons_self
    · exact List.mem_cons_self
  · cases h
    cases inNE
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  · cases h

/-- **One round with a selected tile.** Let `D` be a region without short rows, let `β` be
boundary labels computed from a boundary point `o`, and let `(x, y)` be a boundary point of the
greatest height. Then `D` has a tiling exactly if the selected tile is defined, lies in `D`,
and the rest of `D` has a tiling. -/
theorem tileable_iff_selected (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r) (hmr : Nat.Coprime m r)
    (hD : IsRegion D) {pts : List Cell} (hpts : PointList D pts)
    (hshort : ∀ x y w, 1 ≤ w → w < r → ¬ IsRow D x y (w * m)) {o : Cell}
    (ho : IsBoundaryPoint D o.1 o.2) {β : Cell → FP m s} (hβ : BLabels D o β) {x y : Int}
    (hv : IsBoundaryPoint D x y)
    (hmax : ∀ x' y', IsBoundaryPoint D x' y' → (β (x', y')).len ≤ (β (x, y)).len)
    (inNE : Bool) (hinNE : inNE = true ↔ D (x, y)) :
    Tileable (barSizes m r s) D ↔ ∃ Q, selTile r inNE x y (β (x, y)) = some Q ∧
      (∀ c, Covers Q c → D c) ∧ Tileable (barSizes m r s) (fun c => D c ∧ ¬ Covers Q c) := by
  classical
  constructor
  · rintro ⟨placed, hT⟩
    obtain ⟨T, _, hT1⟩ := exists_ltiling hD hT hm hs o
    have hfit := T.fits_of_blabels hβ hT1
    -- the greatest height is at least one
    have hM1 : 1 ≤ (β (x, y)).len := by
      obtain ⟨q, hq⟩ := Topo.exists_bEdge_out (isBoundaryPoint_iff.mp ho)
      have hqb : IsBoundaryPoint D q.1 q.2 := isBoundaryPoint_iff.mpr (Topo.BEdge.right hq)
      have h2 := hfit q.1 q.2 hqb
      rw [show ((q.1, q.2) : Cell) = q from rfl] at h2
      have h3 := hmax q.1 q.2 hqb
      rw [show ((q.1, q.2) : Cell) = q from rfl, ← h2] at h3
      have : (T.lam q).len = 1 := by
        rw [T.lam_bEdge hq, show ((o.1, o.2) : Cell) = o from rfl, hT1, len_bmove_one hm hs]
      omega
    obtain ⟨Q, hQ, ⟨placed', hT', hQm⟩, _⟩ := select_tile hm hs hr hmr hpts hM1 hmax hshort
      ⟨T, hfit⟩ hv rfl inNE hinNE
    refine ⟨Q, hQ, fun c hc => tiling_mem hT' hQm hc, ⟨_, tiling_diff hT'
      (fun t => decide (t = Q)) (fun c => ⟨fun hc => ⟨Q, hQm, by simp, hc⟩, ?_⟩)⟩⟩
    rintro ⟨t, _, ht, hc⟩
    rw [of_decide_eq_true ht] at hc
    exact hc
  · rintro ⟨Q, hQ, hQD, ⟨placed, hT⟩⟩
    refine ⟨Q :: placed, tiling_cons hT (selTile_size hQ) (fun c hc hc' => hc'.2 hc)
      (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)⟩
    · by_cases h : Covers Q c
      · exact Or.inl h
      · exact Or.inr ⟨hc, h⟩
    · rcases hc with hc | hc
      · exact hQD c hc
      · exact hc.1

end Tiling.Rect2
