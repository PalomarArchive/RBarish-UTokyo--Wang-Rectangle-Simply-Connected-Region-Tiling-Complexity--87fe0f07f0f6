module

public import Tiling.Rect2.BarAlgo
import Lean.Elab.Tactic.Omega

/-!
# A bar and a second rectangle: the decision procedure

`barDecide m r s fuel L` decides whether the set of the cells of the list `L` has a tiling by
the bar `m × 1` and the slab `r × s`. It takes the component `C` of the first cell, and
`barRound` either removes a short row of `C`, or computes the labels of the boundary points of
`C`, chooses a boundary point of the greatest height and removes the selected tile, provided
that it is defined and lies in `C`; otherwise it rejects. Then it continues with the remaining
cells.

* `barDecide_sound`: if the procedure accepts, the set has a tiling (for every list).
* `barDecide_complete`: if every component of the set is a region and the set has a tiling,
  the procedure accepts, provided that `m, s ≥ 2`, `r ≥ 1`, `gcd(m, r) = 1`, and the fuel is at
  least the length of the list. The removed set is connected and has a cell adjacent to a cell
  outside the component, so the components of the rest are regions again.
* `barDecide_correct`: for a region, `barDecide m r s L.length L = true` exactly if the region
  has a tiling. For `r = 1` this is the theorem of Kenyon and Kenyon on two bars.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

variable {m r s : Nat}

/-- **The facts on the selected tile that the procedure uses.** -/
theorem selected_facts (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r) (hmr : Nat.Coprime m r)
    {D : Cell → Prop} (hD : IsRegion D) {pts : List Cell} (hpts : PointList D pts)
    (hshort : ∀ x y w, 1 ≤ w → w < r → ¬ IsRow D x y (w * m)) {o : Cell}
    (ho : IsBoundaryPoint D o.1 o.2) {β : Cell → FP m s} (hβ : BLabels D o β) {x y : Int}
    (hv : IsBoundaryPoint D x y)
    (hmax : ∀ x' y', IsBoundaryPoint D x' y' → (β (x', y')).len ≤ (β (x, y)).len)
    (inNE : Bool) (hinNE : inNE = true ↔ D (x, y)) (htile : Tileable (barSizes m r s) D) :
    ∃ Q, selTile r inNE x y (β (x, y)) = some Q ∧ (∀ c, Covers Q c → D c) ∧
      Tileable (barSizes m r s) (fun c => D c ∧ ¬ Covers Q c) ∧
      ∃ c c', Covers Q c ∧ ¬ D c' ∧ Adjacent c c' := by
  classical
  obtain ⟨placed, hT⟩ := htile
  obtain ⟨T, _, hT1⟩ := exists_ltiling hD hT hm hs o
  have hfit := T.fits_of_blabels hβ hT1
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
  obtain ⟨Q, hQ, ⟨placed', hT', hQm⟩, htouch⟩ := select_tile hm hs hr hmr hpts hM1 hmax hshort
    ⟨T, hfit⟩ hv rfl inNE hinNE
  refine ⟨Q, hQ, fun c hc => tiling_mem hT' hQm hc, ⟨_, tiling_diff hT'
    (fun t => decide (t = Q)) (fun c => ⟨fun hc => ⟨Q, hQm, by simp, hc⟩, ?_⟩)⟩, htouch⟩
  rintro ⟨t, _, ht, hc⟩
  rw [of_decide_eq_true ht] at hc
  exact hc

/-! ### One round -/

/-- The boundary point of the greatest height (computed from `o`). -/
def vmaxL (m s : Nat) (C : List Cell) (o : Cell) (B : List Cell) : Cell :=
  argmaxL (betaL (m := m) (s := s) C o) B o

/-- The tile selected at the boundary point of the greatest height. -/
def selOf (m r s : Nat) (C : List Cell) (o : Cell) (B : List Cell) : Option (Nat × Nat × Cell) :=
  selTile r (decide (vmaxL m s C o B ∈ C)) (vmaxL m s C o B).1 (vmaxL m s C o B).2
    (betaL (m := m) (s := s) C o (vmaxL m s C o B))

/-- **One round** on a component `C`: the cells to remove, or `none` to reject. -/
def barRound (m r s : Nat) (C : List Cell) : Option (Cell → Bool) :=
  match shortRowL m r C with
  | some (x, y, w) => some (fun c => decide (rowSet x y (w * m) c))
  | none =>
    match bptsL C with
    | [] => none
    | o :: B =>
      match selOf m r s C o B with
      | none => none
      | some Q => if rectIn Q.1 Q.2.1 Q.2.2 C then some (fun c => decide (Covers Q c)) else none

/-- **The procedure.** -/
def barDecide (m r s : Nat) : Nat → List Cell → Bool
  | 0, L => L.isEmpty
  | _ + 1, [] => true
  | fuel + 1, c :: L =>
    match barRound m r s (compL (c :: L) c) with
    | none => false
    | some rem => barDecide m r s fuel ((c :: L).filter (fun d => !rem d))

/-- The bars of a row tile it. -/
theorem tileable_rowSet (x y : Int) (w : Nat) :
    Tileable (barSizes m r s) (rowSet x y (w * m)) :=
  ⟨rowTiles y x (List.replicate w m), tiling_congr (rowTiles_tiling _ y _
    (fun w' hw' => by rw [List.eq_of_mem_replicate hw']; exact List.mem_cons_self) x)
    (fun c => by rw [sum_replicate_nat]; exact Iff.rfl)⟩

theorem rowSet_mem {L : List Cell} {x y : Int} {ℓ : Nat} (h : IsRow (· ∈ L) x y ℓ) {c : Cell}
    (hc : rowSet x y ℓ c) : c ∈ L := by
  obtain ⟨h1, h2, h3⟩ := hc
  have := h.1 (c.1 - x).toNat (by omega)
  rwa [show (x + (((c.1 - x).toNat : Nat) : Int), y) = c by ext <;> dsimp only <;> omega] at this

/-- **Soundness of a round.** -/
theorem barRound_sound (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r) {C : List Cell}
    {rem : Cell → Bool} (h : barRound m r s C = some rem) :
    (∀ c, rem c = true → c ∈ C) ∧ (∃ c, c ∈ C ∧ rem c = true) ∧
      Tileable (barSizes m r s) (fun c => c ∈ C ∧ rem c = true) := by
  unfold barRound at h
  cases hsr : shortRowL m r C with
  | some t =>
    obtain ⟨x, y, w⟩ := t
    simp only [hsr] at h
    obtain rfl := Option.some.inj h
    obtain ⟨hw1, _, hrow⟩ := shortRowL_some hsr
    have hpos : 0 < w * m := Nat.mul_pos (by omega) (by omega)
    refine ⟨fun c hc => rowSet_mem hrow (of_decide_eq_true hc), ⟨(x, y), ?_, ?_⟩, ?_⟩
    · exact rowSet_mem hrow (by unfold rowSet; dsimp only; omega)
    · exact decide_eq_true (by unfold rowSet; dsimp only; omega)
    · exact (tileable_rowSet x y w).congr (fun c => ⟨fun hc => ⟨rowSet_mem hrow hc,
        decide_eq_true hc⟩, fun hc => of_decide_eq_true hc.2⟩)
  | none =>
    simp only [hsr] at h
    cases hb : bptsL C with
    | nil => simp only [hb] at h; cases h
    | cons o B =>
      simp only [hb] at h
      cases hQ : selOf m r s C o B with
      | none => simp only [hQ] at h; cases h
      | some Q =>
        simp only [hQ] at h
        by_cases hin : rectIn Q.1 Q.2.1 Q.2.2 C = true
        · rw [ite_eq_left hin] at h
          obtain rfl := Option.some.inj h
          have hsz := selTile_size hQ
          have hpos := tile_pos hm hs hr _ hsz
          refine ⟨fun c hc => (rectIn_iff _ _ _ _).mp hin c (of_decide_eq_true hc),
            ⟨Q.2.2, (rectIn_iff _ _ _ _).mp hin _ ?_, decide_eq_true ?_⟩, ⟨[Q], ?_⟩⟩
          · unfold InRect; dsimp only at hpos ⊢; omega
          · unfold Covers InRect; dsimp only at hpos ⊢; omega
          · refine tiling_cons (isRectTiling_nil _ _ (fun c hc => hc)) hsz (fun c _ h => h)
              (fun c => ⟨fun hc => Or.inl (of_decide_eq_true hc.2), fun hc => ?_⟩)
            rcases hc with hc | hc
            · exact ⟨(rectIn_iff _ _ _ _).mp hin c hc, decide_eq_true hc⟩
            · exact hc.elim
        · rw [ite_eq_right hin] at h
          cases h

/-- **Soundness of the procedure.** If the procedure accepts, the set has a tiling. -/
theorem barDecide_sound (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r) :
    ∀ (fuel : Nat) (L : List Cell), barDecide m r s fuel L = true →
      Tileable (barSizes m r s) (· ∈ L)
  | 0, L, h => by
    unfold barDecide at h
    have : L = [] := List.isEmpty_iff.mp h
    subst this
    exact tileable_of_empty _ _ (fun c hc => by simp at hc)
  | _ + 1, [], _ => tileable_of_empty _ _ (fun c hc => by simp at hc)
  | fuel + 1, c :: L, h => by
    unfold barDecide at h
    cases hR : barRound m r s (compL (c :: L) c) with
    | none => simp only [hR] at h; cases h
    | some rem =>
      simp only [hR] at h
      have ih := barDecide_sound hm hs hr fuel _ h
      obtain ⟨h1, _, h3⟩ := barRound_sound hm hs hr hR
      have hsub : ∀ d, d ∈ compL (c :: L) c → d ∈ c :: L := fun d hd =>
        comp_mem ((mem_compL List.mem_cons_self d).mp hd)
      refine Tileable.union h3 ih (fun d hd hd' => ?_) (fun d => ⟨fun hd => ?_, fun hd => ?_⟩)
      · have := (List.mem_filter.mp hd').2
        rw [hd.2] at this
        cases this
      · by_cases hrem : rem d = true
        · exact Or.inl ⟨h1 d hrem, hrem⟩
        · exact Or.inr (List.mem_filter.mpr ⟨hd, by simp [hrem]⟩)
      · rcases hd with hd | hd
        · exact hsub d hd.1
        · exact (List.mem_filter.mp hd).1

/-! ### Completeness -/

/-- The cells of a set outside one of its components have a tiling if the set has one. -/
theorem tileable_diff_comp {sizes : List (Nat × Nat)} {D : Cell → Prop}
    (h : Tileable sizes D) (c₀ : Cell) : Tileable sizes (fun x => D x ∧ ¬ comp D c₀ x) := by
  classical
  obtain ⟨placed, hp⟩ := h
  refine ⟨_, tiling_diff hp (fun t => decide (∃ x, Covers t x ∧ comp D c₀ x))
    (fun x => ⟨fun hx => ?_, fun ⟨t, ht, hP, hx⟩ => ?_⟩)⟩
  · obtain ⟨t, ht, hxt⟩ := tiling_cover hp (comp_mem hx)
    exact ⟨t, ht, decide_eq_true ⟨x, hxt, hx⟩, hxt⟩
  · obtain ⟨x', hx't, hx'⟩ := of_decide_eq_true hP
    exact comp_of_tile hp ht hx' hx't hx

/-- **Components after removing a part of a component.** Let every component of `D` be a
region, and let `R` be a connected part of the component `C` of `c₀` with a cell adjacent to a
cell outside `C`. Then every component of `D` minus `R` is a region. -/
theorem comp_diff_region {D R : Cell → Prop}
    (hreg : ∀ c, D c → IsRegion (comp D c)) {c₀ : Cell} (hc₀ : D c₀)
    (hRC : ∀ x, R x → comp D c₀ x) (hRconn : Connected R) {q o : Cell} (hq : R q)
    (ho : ¬ comp D c₀ o) (hqo : Adjacent q o) :
    ∀ d, D d ∧ ¬ R d → IsRegion (comp (fun x => D x ∧ ¬ R x) d) := by
  intro d hd
  by_cases hdC : comp D c₀ d
  · have heq : ∀ e, comp (fun x => D x ∧ ¬ R x) d e ↔
        comp (fun x => comp D c₀ x ∧ ¬ R x) d e := by
      intro e
      constructor
      · rintro ⟨_, hj⟩
        refine ⟨⟨hdC, hd.2⟩, ?_⟩
        induction hj with
        | refl => exact .refl _
        | @step e₁ e₂ _ adj mem ih =>
          have he₁ := ih.mem ⟨hdC, hd.2⟩
          exact .step ih adj ⟨comp_adj he₁.1 adj mem.1, mem.2⟩
      · rintro ⟨_, hj⟩
        exact ⟨hd, hj.mono (fun x hx => ⟨comp_mem hx.1, hx.2⟩)⟩
    have e : comp (fun x => D x ∧ ¬ R x) d = comp (fun x => comp D c₀ x ∧ ¬ R x) d :=
      funext fun e => propext (heq e)
    rw [e]
    exact isRegion_comp_diff (hreg c₀ hc₀) hRconn hq ho hqo ⟨hdC, hd.2⟩
  · have heq : ∀ e, comp (fun x => D x ∧ ¬ R x) d e ↔ comp D d e := by
      intro e
      constructor
      · rintro ⟨_, hj⟩
        exact ⟨hd.1, hj.mono (fun x hx => hx.1)⟩
      · rintro ⟨_, hj⟩
        refine ⟨hd, ?_⟩
        induction hj with
        | refl => exact .refl _
        | @step e₁ e₂ hj' adj mem ih =>
          have hnot : ¬ comp D c₀ e₂ := by
            intro h2
            exact hdC (comp_trans h2 (comp_symm ⟨hd.1, .step hj' adj mem⟩))
          exact .step ih adj ⟨mem, fun hR => hnot (hRC e₂ hR)⟩
    have e : comp (fun x => D x ∧ ¬ R x) d = comp D d := funext fun e => propext (heq e)
    rw [e]
    exact hreg d hd.1

/-- A rectangle is connected. -/
theorem connected_rect' (w h : Nat) (p : Cell) : Connected (InRect w h p) :=
  fun c d hc hd => joined_rect w h p c d hc hd

/-- **Completeness of a round** on a region with a tiling. -/
theorem barRound_complete (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r) (hmr : Nat.Coprime m r)
    {C : List Cell} (hreg : IsRegion (· ∈ C)) (htile : Tileable (barSizes m r s) (· ∈ C)) :
    ∃ rem, barRound m r s C = some rem ∧ (∀ c, rem c = true → c ∈ C) ∧
      (∃ c, c ∈ C ∧ rem c = true) ∧
      Tileable (barSizes m r s) (fun c => c ∈ C ∧ rem c = false) ∧
      Connected (fun c => rem c = true) ∧ ∃ c c', rem c = true ∧ c' ∉ C ∧ Adjacent c c' := by
  cases hsr : shortRowL m r C with
  | some t =>
    obtain ⟨x, y, w⟩ := t
    obtain ⟨hw1, hw2, hrow⟩ := shortRowL_some hsr
    have hpos : 0 < w * m := Nat.mul_pos (by omega) (by omega)
    refine ⟨fun c => decide (rowSet x y (w * m) c), by unfold barRound; simp only [hsr],
      fun c hc => rowSet_mem hrow (of_decide_eq_true hc),
      ⟨(x, y), rowSet_mem hrow (by unfold rowSet; dsimp only; omega),
        decide_eq_true (by unfold rowSet; dsimp only; omega)⟩, ?_, ?_,
      ⟨(x, y), (x - 1, y), decide_eq_true (by unfold rowSet; dsimp only; omega), hrow.2.1,
        by unfold Adjacent; dsimp only; omega⟩⟩
    · have hrem : ∀ c, ((fun c => decide (rowSet x y (w * m) c)) c = false) ↔
          ¬ rowSet x y (w * m) c := fun c => by simp
      exact ((tileable_short_row (by omega) hs hmr hw2 hrow).mp htile).congr
        (fun c => ⟨fun hc => ⟨hc.1, (hrem c).mpr hc.2⟩, fun hc => ⟨hc.1, (hrem c).mp hc.2⟩⟩)
    · intro c d hc hd
      have hiff : ∀ z, (fun c => decide (rowSet x y (w * m) c)) z = true ↔
          InRect (w * m) 1 (x, y) z := fun z => by
        show decide (rowSet x y (w * m) z) = true ↔ _
        rw [decide_eq_true_iff]; unfold rowSet InRect; dsimp only; omega
      exact (connected_rect' _ _ _ c d ((hiff c).mp hc) ((hiff d).mp hd)).mono
        (fun z hz => (hiff z).mpr hz)
  | none =>
    have hshort := shortRowL_none (by omega) hsr
    obtain ⟨p, hp⟩ := Topo.exists_boundaryPoint hreg
    have hpB : (p.1, p.2) ∈ bptsL C := (mem_bptsL C _).mpr (isBoundaryPoint_iff.mpr hp)
    cases hb : bptsL C with
    | nil => rw [hb] at hpB; simp at hpB
    | cons o B =>
      have ho : IsBoundaryPoint (· ∈ C) o.1 o.2 := (mem_bptsL C o).mp (by rw [hb]; exact
        List.mem_cons_self)
      have hβ := blabels_betaL (m := m) (s := s) hreg ho
      obtain ⟨hmaxl, hvmem⟩ := argmaxL_spec (betaL (m := m) (s := s) C o) B o
      have hv : IsBoundaryPoint (· ∈ C) (vmaxL m s C o B).1 (vmaxL m s C o B).2 :=
        (mem_bptsL C _).mp (by rw [hb]; exact hvmem)
      have hmax : ∀ x' y', IsBoundaryPoint (· ∈ C) x' y' →
          (betaL (m := m) (s := s) C o (x', y')).len ≤
            (betaL (m := m) (s := s) C o ((vmaxL m s C o B).1, (vmaxL m s C o B).2)).len := by
        intro x' y' h'
        have := hmaxl (x', y') (by rw [← hb]; exact (mem_bptsL C _).mpr h')
        exact this
      obtain ⟨Q, hQ, hQD, hQt, c, c', hc, hc', hadj⟩ := selected_facts hm hs hr hmr hreg
        (pointList_ptsL C) hshort ho hβ hv hmax (decide (vmaxL m s C o B ∈ C))
        decide_eq_true_iff htile
      have hQ' : selOf m r s C o B = some Q := hQ
      have hin : rectIn Q.1 Q.2.1 Q.2.2 C = true := (rectIn_iff _ _ _ _).mpr hQD
      have hsz := selTile_size hQ
      have hpos := tile_pos hm hs hr _ hsz
      refine ⟨fun c => decide (Covers Q c), ?_, fun c hc => hQD c (of_decide_eq_true hc),
        ⟨Q.2.2, hQD _ ?_, decide_eq_true ?_⟩, ?_, ?_, ⟨c, c', decide_eq_true hc, hc', hadj⟩⟩
      · unfold barRound
        simp only [hsr, hb, hQ']
        rw [ite_eq_left hin]
      · unfold Covers InRect; dsimp only at hpos ⊢; omega
      · unfold Covers InRect; dsimp only at hpos ⊢; omega
      · have hrem : ∀ c, ((fun c => decide (Covers Q c)) c = false) ↔ ¬ Covers Q c :=
          fun c => by simp
        exact hQt.congr (fun c => ⟨fun h => ⟨h.1, (hrem c).mpr h.2⟩,
          fun h => ⟨h.1, (hrem c).mp h.2⟩⟩)
      · intro c₁ c₂ h1 h2
        have hiff : ∀ z, (fun c => decide (Covers Q c)) z = true ↔ InRect Q.1 Q.2.1 Q.2.2 z :=
          fun z => decide_eq_true_iff
        exact (connected_rect' _ _ _ c₁ c₂ ((hiff c₁).mp h1) ((hiff c₂).mp h2)).mono
          (fun z hz => (hiff z).mpr hz)

/-- **Completeness of the procedure.** -/
theorem barDecide_complete (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r) (hmr : Nat.Coprime m r) :
    ∀ (fuel : Nat) (L : List Cell), L.length ≤ fuel →
      (∀ c, c ∈ L → IsRegion (comp (· ∈ L) c)) → Tileable (barSizes m r s) (· ∈ L) →
      barDecide m r s fuel L = true
  | 0, L, hlen, _, _ => by
    have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rfl
  | _ + 1, [], _, _, _ => rfl
  | fuel + 1, c :: L, hlen, hreg, htile => by
    have hC : ∀ d, d ∈ compL (c :: L) c ↔ comp (· ∈ c :: L) c d :=
      mem_compL List.mem_cons_self
    have hCeq : (fun d => d ∈ compL (c :: L) c) = comp (· ∈ c :: L) c :=
      funext fun d => propext (hC d)
    have hCreg : IsRegion (· ∈ compL (c :: L) c) := by
      rw [hCeq]; exact hreg c List.mem_cons_self
    have hCtile : Tileable (barSizes m r s) (· ∈ compL (c :: L) c) := by
      rw [hCeq]; exact tileable_comp htile c
    obtain ⟨rem, hrem, h1, ⟨d₀, hd₀, hd₀'⟩, h3, h4, ⟨q, o, hq, ho, hqo⟩⟩ :=
      barRound_complete hm hs hr hmr hCreg hCtile
    unfold barDecide
    simp only [hrem]
    have hD : ∀ d, d ∈ (c :: L).filter (fun d => !rem d) ↔ d ∈ c :: L ∧ ¬ rem d = true := by
      intro d
      rw [List.mem_filter]
      simp
    apply barDecide_complete hm hs hr hmr fuel _ ?_ ?_ ?_
    · -- the length decreases
      have := (List.length_filter_lt_length_iff_exists (p := fun d => !rem d)
        (l := c :: L)).mpr ⟨d₀, (hC d₀).mpr ((mem_compL List.mem_cons_self d₀).mp hd₀) |>
          fun h => comp_mem ((hC d₀).mp hd₀), by simp [hd₀']⟩
      simp only [List.length_cons] at hlen this
      omega
    · -- the components of the rest are regions
      intro d hd
      have hdD := (hD d).mp hd
      have heq : (fun x => x ∈ (c :: L).filter (fun d => !rem d)) =
          (fun x => x ∈ c :: L ∧ ¬ rem x = true) := funext fun x => propext (hD x)
      rw [heq]
      exact comp_diff_region hreg List.mem_cons_self
        (fun x hx => (hC x).mp (h1 x hx)) h4 hq (fun h => ho ((hC o).mpr h)) hqo d hdD
    · -- the rest has a tiling
      refine Tileable.union (tileable_diff_comp htile c)
        (h3.congr (fun x => Iff.rfl)) (fun x hx hx' => hx.2 ((hC x).mp hx'.1))
        (fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
      · obtain ⟨hx1, hx2⟩ := (hD x).mp hx
        by_cases hxC : comp (· ∈ c :: L) c x
        · exact Or.inr ⟨(hC x).mpr hxC, by simpa using hx2⟩
        · exact Or.inl ⟨hx1, hxC⟩
      · apply (hD x).mpr
        rcases hx with hx | hx
        · exact ⟨hx.1, fun h => hx.2 ((hC x).mp (h1 x h))⟩
        · exact ⟨comp_mem ((hC x).mp hx.1), by rw [hx.2]; decide⟩

/-- **The procedure for a bar and a second rectangle decides tileability of regions.** For the
bar `m × 1` and the rectangle `r × s` with `m, s ≥ 2`, `r ≥ 1` and `gcd(m, r) = 1`, a region
given as a list `L` of cells has a tiling exactly if `barDecide m r s L.length L = true`. -/
theorem barDecide_correct (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r) (hmr : Nat.Coprime m r)
    (L : List Cell) (hL : IsRegion (· ∈ L)) :
    barDecide m r s L.length L = true ↔ Tileable (barSizes m r s) (· ∈ L) := by
  refine ⟨barDecide_sound hm hs hr _ L, barDecide_complete hm hs hr hmr _ L (Nat.le_refl _)
    (fun c hc => ?_)⟩
  have e : comp (· ∈ L) c = (· ∈ L) := funext fun d => propext
    ⟨comp_mem, fun hd => ⟨hc, hL.2.2.1 c d hc hd⟩⟩
  rw [e]
  exact hL

end Tiling.Rect2
