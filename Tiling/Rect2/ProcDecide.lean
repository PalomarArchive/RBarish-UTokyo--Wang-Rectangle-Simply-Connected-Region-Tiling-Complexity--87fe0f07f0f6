module

public import Tiling.Rect2.ProcGenRound
public import Tiling.Rect2.WordDecide
import Lean.Elab.Tactic.Omega

/-!
# Two rectangles without a unit side: the decision procedure

`genDecide m n r s L` decides whether the set of the cells of the list `L` has a tiling by
`R = m × n` and `T = r × s`: it takes the component of the first cell, performs one round on it
(`genRound`), and either rejects or removes the chosen set and continues with the remaining cells
(`genLoop`, at most one round per cell).

* `genLoop_sound`: if the procedure accepts, the set has a tiling (for every list), since every
  removed set lies in its component and has a tiling (`genRound_remOK`);
* `genLoop_complete`: if every component of the set is a region and the set has a tiling, the
  procedure accepts. A round on a region with a tiling does not reject (`GenReject.not_tileable`),
  the rest of the component has a tiling (`GenStep.complete`), and since the removed set is
  connected and has a cell next to a cell outside the component, the components of the rest are
  regions.

`genCorrect : GenCorrect genDecide`, and hence the decision of tiling by at most two rectangles is
correct without hypotheses (`twoDecide_genDecide_correct`, `rectTiling_iff_genDecide`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

variable {m n r s : Nat}

theorem edgeOK_cases {C : Cell → Prop} {k : Nat} {x y : Int} (h : EdgeOK C k x y) :
    (k = 0 ∧ C (x, y - 1) ∧ ¬ C (x, y)) ∨ (k = 1 ∧ C (x, y) ∧ ¬ C (x, y - 1)) ∨
    (k = 2 ∧ C (x - 1, y) ∧ ¬ C (x, y)) ∨
    (k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ C (x, y) ∧ ¬ C (x - 1, y)) := by
  unfold EdgeOK at h
  by_cases h0 : k = 0
  · rw [ite_eq_left h0] at h; exact Or.inl ⟨h0, h⟩
  rw [ite_eq_right h0] at h
  by_cases h1 : k = 1
  · rw [ite_eq_left h1] at h; exact Or.inr (Or.inl ⟨h1, h⟩)
  rw [ite_eq_right h1] at h
  by_cases h2 : k = 2
  · rw [ite_eq_left h2] at h; exact Or.inr (Or.inr (Or.inl ⟨h2, h⟩))
  rw [ite_eq_right h2] at h
  exact Or.inr (Or.inr (Or.inr ⟨h0, h1, h2, h⟩))

/-- **A removed set of a round** lies in the list, has a tiling, is nonempty and connected, and has
a cell next to a cell outside the list. -/
theorem genRound_remOK (hg : IsGenPair m n r s) {C : List Cell} {X : Cell → Bool}
    (h : genRound m n r s C = some X) :
    RemOK (genSizes m n r s) (· ∈ C) (fun c => X c = true) := by
  unfold genRound at h
  cases hb : bptsL C with
  | nil => simp only [hb] at h; cases h
  | cons o B =>
    cases he : extEdges C with
    | nil => simp only [hb, he] at h; cases h
    | cons e₀ es =>
      simp only [hb, he] at h
      have hmem := (argmaxBy_spec (edgeHt (betaL (m := m) (s := s) C o)) es e₀).2
      rw [← he] at hmem
      generalize argmaxBy (edgeHt (betaL (m := m) (s := s) C o)) es e₀ = e at hmem h
      obtain ⟨k, x, y⟩ := e
      have hok := edgeOK_of_mem hmem
      rcases frameRound_some hg hok h with ⟨_, hN⟩ | ⟨_, hN⟩ | ⟨_, hN⟩ | ⟨_, _, _, hN⟩ <;>
        dsimp only at hN hok <;>
        rcases edgeOK_cases hok with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, _, _, h2⟩ <;>
        first
        | omega
        | exact NStep.sound hg h2 hN
        | exact remOK_rf (NStep.sound hg (by
            show ¬ (x, -(-y) - 1) ∈ C; rw [show -(-y) - 1 = y - 1 by omega]; exact h2) hN)
        | exact remOK_tr (NStep.sound hg.trans h2 hN)
        | exact remOK_tr (remOK_rf (NStep.sound hg.trans (by
            show ¬ (-(-x) - 1, y) ∈ C; rw [show -(-x) - 1 = x - 1 by omega]; exact h2) hN))

/-- The data of a round on a region: a boundary point with labels computed along the boundary, and
an exterior edge of maximal height. -/
theorem genRound_data {C : List Cell} (hC : IsRegion (· ∈ C)) :
    ∃ o B e₀ es, bptsL C = o :: B ∧ extEdges C = e₀ :: es ∧ IsBoundaryPoint (· ∈ C) o.1 o.2 ∧
      BLabels (· ∈ C) o (betaL (m := m) (s := s) C o) ∧
      BLabels (· ∈ C) o (betaL (m := r) (s := n) C o) ∧
      argmaxBy (edgeHt (betaL (m := m) (s := s) C o)) es e₀ ∈ extEdges C ∧
      MaxExt true (· ∈ C) (betaL (m := m) (s := s) C o)
        (edgeHt (betaL (m := m) (s := s) C o)
          (argmaxBy (edgeHt (betaL (m := m) (s := s) C o)) es e₀)) := by
  obtain ⟨p, hp⟩ := Topo.exists_boundaryPoint hC
  have hpB : (p.1, p.2) ∈ bptsL C := (mem_bptsL C _).mpr (isBoundaryPoint_iff.mpr hp)
  obtain ⟨x₀, y₀, hxy⟩ := exists_ext_pos true (fun _ : Cell => (FP.one : FP m s)) hC.2.1 hC.1
  have hne : ∃ e, e ∈ extEdges C := by
    rcases hxy with ⟨he, _⟩ | ⟨he, _⟩
    · rcases mem_extEdges_E he with h | h <;> exact ⟨_, h⟩
    · rcases mem_extEdges_N he with h | h <;> exact ⟨_, h⟩
  cases hb : bptsL C with
  | nil => rw [hb] at hpB; simp at hpB
  | cons o B =>
    cases he : extEdges C with
    | nil => rw [he] at hne; simp at hne
    | cons e₀ es =>
      have ho : IsBoundaryPoint (· ∈ C) o.1 o.2 :=
        (mem_bptsL C o).mp (by rw [hb]; exact List.mem_cons_self)
      obtain ⟨hmax, hmem⟩ := argmaxBy_spec (edgeHt (betaL (m := m) (s := s) C o)) es e₀
      refine ⟨o, B, e₀, es, rfl, rfl, ho, blabels_betaL hC ho, blabels_betaL hC ho,
        hmem, maxExt_of_argmax (fun e' h' => hmax e' (by rw [← he]; exact h'))⟩

/-- **A round on a region that removes a set follows `GenStep`.** -/
theorem genRound_some (hg : IsGenPair m n r s) {C : List Cell} (hC : IsRegion (· ∈ C))
    {X : Cell → Bool} (h : genRound m n r s C = some X) :
    GenStep m n r s (· ∈ C) (fun c => X c = true) := by
  obtain ⟨o, B, e₀, es, hb, he, ho, hβ₁, hβ₂, hmem, hM⟩ := genRound_data (m := m) (s := s)
    (r := r) (n := n) hC
  unfold genRound at h
  rw [hb, he] at h
  simp only at h
  generalize argmaxBy (edgeHt (betaL (m := m) (s := s) C o)) es e₀ = e at hmem h hM
  obtain ⟨k, x, y⟩ := e
  have hok := edgeOK_of_mem hmem
  refine ⟨o, betaL C o, betaL C o, x, y, ho, hβ₁, hβ₂, ?_⟩
  unfold edgeHt at hM
  rcases frameRound_some hg hok h with ⟨h0, hN⟩ | ⟨h0, hN⟩ | ⟨h0, hN⟩ | ⟨h0, h1, h2, hN⟩ <;>
    dsimp only at hN hok h0 hM <;>
    rcases edgeOK_cases hok with ⟨k0, c1, c2⟩ | ⟨k0, c1, c2⟩ | ⟨k0, c1, c2⟩ |
      ⟨k0, k1, k2, c1, c2⟩ <;>
    first
    | omega
    | exact Or.inl ⟨c1, c2, by rw [ite_eq_left (by omega)] at hM; exact hM, hN⟩
    | exact Or.inr (Or.inl ⟨c1, c2, by rw [ite_eq_left (by omega)] at hM; exact hM, hN⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨c1, c2, by rw [ite_eq_right (by omega)] at hM; exact hM, hN⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨c1, c2, by rw [ite_eq_right (by omega)] at hM; exact hM, hN⟩))

/-- **A round on a region that rejects follows `GenReject`.** -/
theorem genRound_none (hg : IsGenPair m n r s) {C : List Cell} (hC : IsRegion (· ∈ C))
    (h : genRound m n r s C = none) : GenReject m n r s (· ∈ C) := by
  obtain ⟨o, B, e₀, es, hb, he, ho, hβ₁, hβ₂, hmem, hM⟩ := genRound_data (m := m) (s := s)
    (r := r) (n := n) hC
  unfold genRound at h
  rw [hb, he] at h
  simp only at h
  generalize argmaxBy (edgeHt (betaL (m := m) (s := s) C o)) es e₀ = e at hmem h hM
  obtain ⟨k, x, y⟩ := e
  have hok := edgeOK_of_mem hmem
  refine ⟨o, betaL C o, betaL C o, x, y, ho, hβ₁, hβ₂, ?_⟩
  unfold edgeHt at hM
  rcases frameRound_none hg hok h with ⟨h0, hN⟩ | ⟨h0, hN⟩ | ⟨h0, hN⟩ | ⟨h0, h1, h2, hN⟩ <;>
    dsimp only at hN hok h0 hM <;>
    rcases edgeOK_cases hok with ⟨k0, c1, c2⟩ | ⟨k0, c1, c2⟩ | ⟨k0, c1, c2⟩ |
      ⟨k0, k1, k2, c1, c2⟩ <;>
    first
    | omega
    | exact Or.inl ⟨c1, c2, by rw [ite_eq_left (by omega)] at hM; exact hM, hN⟩
    | exact Or.inr (Or.inl ⟨c1, c2, by rw [ite_eq_left (by omega)] at hM; exact hM, hN⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨c1, c2, by rw [ite_eq_right (by omega)] at hM; exact hM, hN⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨c1, c2, by rw [ite_eq_right (by omega)] at hM; exact hM, hN⟩))

/-- **A round on a region with a tiling** removes a set (it does not reject), and the rest of the
region has a tiling. -/
theorem genRound_complete (hg : IsGenPair m n r s) {C : List Cell} (hC : IsRegion (· ∈ C))
    (htile : Tileable (genSizes m n r s) (· ∈ C)) :
    ∃ X, genRound m n r s C = some X ∧ RemOK (genSizes m n r s) (· ∈ C) (fun c => X c = true) ∧
      Tileable (genSizes m n r s) (fun c => c ∈ C ∧ ¬ X c = true) := by
  cases h : genRound m n r s C with
  | none => exact absurd htile ((genRound_none hg hC h).not_tileable hg hC)
  | some X => exact ⟨X, rfl, genRound_remOK hg h, (genRound_some hg hC h).complete hg hC htile⟩


/-- **The relational round covers all regions**: on a region, one round chooses a set to remove or
rejects. -/
theorem genStep_or_genReject (hg : IsGenPair m n r s) {C : List Cell} (hC : IsRegion (· ∈ C)) :
    (∃ X, GenStep m n r s (· ∈ C) X) ∨ GenReject m n r s (· ∈ C) := by
  cases h : genRound m n r s C with
  | none => exact Or.inr (genRound_none hg hC h)
  | some X => exact Or.inl ⟨_, genRound_some hg hC h⟩

/-! ### The procedure -/

/-- **The procedure with `fuel` rounds**: one round on the component of the first cell, then the
remaining cells. -/
def genLoop (m n r s : Nat) : Nat → List Cell → Bool
  | 0, L => L.isEmpty
  | _ + 1, [] => true
  | fuel + 1, c :: L =>
    match genRound m n r s (compL (c :: L) c) with
    | none => false
    | some X => genLoop m n r s fuel ((c :: L).filter (fun d => !X d))

/-- **The decision procedure for two rectangles whose four sides are at least two**: as many
rounds as there are cells. -/
def genDecide : GenDecide := fun m n r s L => genLoop m n r s L.length L

/-- **Soundness of the procedure.** If the procedure accepts, the set has a tiling. -/
theorem genLoop_sound (hg : IsGenPair m n r s) :
    ∀ (fuel : Nat) (L : List Cell), genLoop m n r s fuel L = true →
      Tileable (genSizes m n r s) (· ∈ L)
  | 0, L, h => by
    unfold genLoop at h
    have : L = [] := List.isEmpty_iff.mp h
    subst this
    exact tileable_of_empty _ _ (fun c hc => by simp at hc)
  | _ + 1, [], _ => tileable_of_empty _ _ (fun c hc => by simp at hc)
  | fuel + 1, c :: L, h => by
    unfold genLoop at h
    cases hR : genRound m n r s (compL (c :: L) c) with
    | none => simp only [hR] at h; cases h
    | some X =>
      simp only [hR] at h
      have ih := genLoop_sound hg fuel _ h
      obtain ⟨h1, h3, _⟩ := genRound_remOK hg hR
      have hsub : ∀ d, d ∈ compL (c :: L) c → d ∈ c :: L := fun d hd =>
        comp_mem ((mem_compL List.mem_cons_self d).mp hd)
      refine Tileable.union h3 ih (fun d hd hd' => ?_) (fun d => ⟨fun hd => ?_, fun hd => ?_⟩)
      · have := (List.mem_filter.mp hd').2
        rw [hd] at this
        cases this
      · by_cases hrem : X d = true
        · exact Or.inl hrem
        · exact Or.inr (List.mem_filter.mpr ⟨hd, by simp [hrem]⟩)
      · rcases hd with hd | hd
        · exact hsub d (h1 d hd)
        · exact (List.mem_filter.mp hd).1

/-- **Completeness of the procedure.** If every component of the set is a region and the set has
a tiling, the procedure accepts, provided that the fuel is at least the number of cells. -/
theorem genLoop_complete (hg : IsGenPair m n r s) :
    ∀ (fuel : Nat) (L : List Cell), L.length ≤ fuel →
      (∀ c, c ∈ L → IsRegion (comp (· ∈ L) c)) → Tileable (genSizes m n r s) (· ∈ L) →
      genLoop m n r s fuel L = true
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
    have hCtile : Tileable (genSizes m n r s) (· ∈ compL (c :: L) c) := by
      rw [hCeq]; exact tileable_comp htile c
    obtain ⟨X, hX, ⟨h1, _, ⟨d₀, hd₀'⟩, h4, ⟨q, o, hq, ho, hqo⟩⟩, h3⟩ :=
      genRound_complete hg hCreg hCtile
    unfold genLoop
    simp only [hX]
    have hD : ∀ d, d ∈ (c :: L).filter (fun d => !X d) ↔ d ∈ c :: L ∧ ¬ X d = true := by
      intro d
      rw [List.mem_filter]
      simp
    have hd₀ := h1 d₀ hd₀'
    apply genLoop_complete hg fuel _ ?_ ?_ ?_
    · -- the number of cells decreases
      have := (List.length_filter_lt_length_iff_exists (p := fun d => !X d)
        (l := c :: L)).mpr ⟨d₀, comp_mem ((hC d₀).mp hd₀), by simp [hd₀']⟩
      simp only [List.length_cons] at hlen this
      omega
    · -- the components of the rest are regions
      intro d hd
      have hdD := (hD d).mp hd
      have heq : (fun x => x ∈ (c :: L).filter (fun d => !X d)) =
          (fun x => x ∈ c :: L ∧ ¬ X x = true) := funext fun x => propext (hD x)
      rw [heq]
      exact comp_diff_region hreg List.mem_cons_self
        (fun x hx => (hC x).mp (h1 x hx)) h4 hq (fun h => ho ((hC o).mpr h)) hqo d hdD
    · -- the rest has a tiling
      refine Tileable.union (tileable_diff_comp htile c)
        (h3.congr (fun x => Iff.rfl)) (fun x hx hx' => hx.2 ((hC x).mp hx'.1))
        (fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
      · obtain ⟨hx1, hx2⟩ := (hD x).mp hx
        by_cases hxC : comp (· ∈ c :: L) c x
        · exact Or.inr ⟨(hC x).mpr hxC, hx2⟩
        · exact Or.inl ⟨hx1, hxC⟩
      · apply (hD x).mpr
        rcases hx with hx | hx
        · exact ⟨hx.1, fun h => hx.2 ((hC x).mp (h1 x h))⟩
        · exact ⟨comp_mem ((hC x).mp hx.1), hx.2⟩

/-- **The procedure for two rectangles whose four sides are at least two is correct**: for coprime
widths and coprime heights, `genDecide` decides tileability of every list whose components are
regions. -/
theorem genCorrect : GenCorrect genDecide := by
  intro m n r s hm hn hr hs hmr hns L hreg
  have hg : IsGenPair m n r s := ⟨hm, hn, hr, hs, hmr, hns⟩
  exact ⟨genLoop_sound hg _ L, genLoop_complete hg _ L (Nat.le_refl _) hreg⟩

/-- **At most two rectangles.** For every list `sizes` of at most two rectangles, the procedure
`twoDecide genDecide sizes` decides whether a region given as a list of cells has a tiling. -/
theorem twoDecide_genDecide_correct (sizes : List (Nat × Nat)) (hlen : sizes.length ≤ 2)
    (L : List Cell) (hL : IsRegion (· ∈ L)) :
    twoDecide genDecide sizes L = true ↔ Tileable sizes (· ∈ L) :=
  twoDecide_correct genDecide genCorrect sizes hlen L hL

/-- **The tiling problem for at most two rectangles, in terms of words.** A word belongs to
`RectTiling sizes` exactly if it describes a region and `twoDecide genDecide sizes` accepts the
list of its cells. -/
theorem rectTiling_iff_genDecide (sizes : List (Nat × Nat)) (hlen : sizes.length ≤ 2)
    (u : List Bool) :
    RectTiling sizes u ↔ IsRegion (wordCells u) ∧ twoDecide genDecide sizes (wordList u) = true :=
  rectTiling_iff_twoDecide genDecide genCorrect sizes hlen u

end Tiling.Rect2
