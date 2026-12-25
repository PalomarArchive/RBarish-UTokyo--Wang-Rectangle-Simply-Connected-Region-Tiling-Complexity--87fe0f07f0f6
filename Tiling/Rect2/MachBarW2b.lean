module

public import Tiling.Rect2.MachBarW2a
import Lean.Elab.Tactic.Omega

/-!
# A bar and a second rectangle: the window of the walk and of its labels is exact

After its fixed point, the window `2` holds exactly the points of the canonical boundary walk
of the component of the least cell, the lengths of the labels along the walk and the codes of
their syllables, for all times up to the length of the data part (`w2_exact`). Soundness
follows the rule case by case (`act_code`, `cnextW_iff`); completeness is an induction on the
time.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-- The meaning of the window `2`. -/
def T2 (m s : Nat) (D : Cell → Prop) (a b c d : Nat) : Prop :=
  ∃ c₀, IsLeastCell D c₀ ∧
    ((a = 0 ∧ bwalk (comp D c₀) c₀ b = ((c : Int), (d : Int))) ∨
     (a = 1 ∧ d = 0 ∧ (blab m s (comp D c₀) c₀ b).len = c) ∨
     (a = 2 ∧ codeAt (blab m s (comp D c₀) c₀ b) c = some d))

section walk

variable {D : Cell → Prop} {L : Nat} {c₀ : Cell}

/-- The points of the walk have natural coordinates between `1` and `L`. -/
theorem bwalk_coords {w : Word} (hR : ReadsSet w L D) (hpos : PosCells D)
    (hc₀ : IsLeastCell D c₀) (i : Nat) :
    ∃ x y : Nat, bwalk (comp D c₀) c₀ i = ((x : Int), (y : Int)) ∧ 1 ≤ x ∧ x ≤ L ∧
      1 ≤ y ∧ y ≤ L := by
  have hb := (bwalk_bEdge (isBoundaryPoint_iff.mp hc₀.bpoint) i).1
  have hp := (isBoundaryPoint_iff.mpr hb).1
  generalize bwalk (comp D c₀) c₀ i = q at hp ⊢
  have bd : ∀ c : Cell, comp D c₀ c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L := fun c hc => by
    obtain ⟨x, y, rfl, h1, h2, h3, h4⟩ := hR.bound hpos (comp_mem hc)
    dsimp only; omega
  have hq : 1 ≤ q.1 ∧ q.1 ≤ L ∧ 1 ≤ q.2 ∧ q.2 ≤ L := by
    rcases hp with h | h | h | h <;> have := bd _ h <;> dsimp only at this <;> omega
  exact ⟨q.1.toNat, q.2.toNat, Prod.ext (by dsimp only; omega) (by dsimp only; omega),
    by omega, by omega, by omega, by omega⟩

/-- Every step of the walk has a direction, and the label changes by its generator. -/
theorem blab_step (m s : Nat) (hc₀ : IsLeastCell D c₀) (i : Nat) :
    ∃ dir, DirP dir (bwalk (comp D c₀) c₀ i) (bwalk (comp D c₀) c₀ (i + 1)) ∧
      blab m s (comp D c₀) c₀ (i + 1) =
        (blab m s (comp D c₀) c₀ i).act (dKind dir) (dSign dir) := by
  obtain ⟨dir, hdir⟩ := exists_dirP (bwalk_bEdge (isBoundaryPoint_iff.mp hc₀.bpoint) i).2
  exact ⟨dir, hdir, bmove_dir hdir _⟩

end walk

/-- **The window of the walk and of its labels after its fixed point.** -/
theorem w2_exact {K : Nat} (hK : 2 < K) {m s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) {v : Word}
    {L : Nat} (hlen : v.length = L + K * quads L)
    (hz : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit v L 2 a b c d)
    {D : Cell → Prop} (hR : ReadsSet v L D) (hpos : PosCells D) (hmsL : m + s ≤ L)
    (hNL : ∀ x y : Nat, x ≤ L → y ≤ L →
      (WBit v L 0 0 x y 0 ↔ ∃ e, D e ∧ Before e ((x : Int), (y : Int))))
    (hC : ∀ x y : Nat, x ≤ L → y ≤ L →
      (WBit v L 1 0 x y 0 ↔ ∃ c₀, IsLeastCell D c₀ ∧ comp D c₀ ((x : Int), (y : Int)))) :
    Agree (InWin L 2) v (winFix K 2 (w2Body m s) v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (winFix K 2 (w2Body m s) v) L 2 a b c d ↔ T2 m s D a b c d) := by
  -- reading the data part and the windows `0` and `1` on words that agree with `v`
  have rd : ∀ w, Agree (InWin L 2) v w → ReadsSet w L D ∧
      (∀ x y : Nat, x ≤ L → y ≤ L →
        (WBit w L 0 0 x y 0 ↔ ∃ e, D e ∧ Before e ((x : Int), (y : Int)))) ∧
      (∀ x y : Nat, x ≤ L → y ≤ L →
        (WBit w L 1 0 x y 0 ↔ ∃ c₀, IsLeastCell D c₀ ∧ comp D c₀ ((x : Int), (y : Int)))) := by
    intro w hag
    refine ⟨hR.of_agree hag (fun j hj => not_inWin_of_lt hj), fun x y hx hy => ?_,
      fun x y hx hy => ?_⟩
    · rw [hag.wbit (inWin_ne (inWin_wpos (by omega) hx hy (Nat.zero_le _)) (by omega))]
      exact hNL x y hx hy
    · rw [hag.wbit (inWin_ne (inWin_wpos (by omega) hx hy (Nat.zero_le _)) (by omega))]
      exact hC x y hx hy
  have readC : ∀ w, Agree (InWin L 2) v w → ∀ {c₀}, IsLeastCell D c₀ →
      ∀ x y : Nat, x ≤ L → y ≤ L →
        (WBit w L 1 0 x y 0 ↔ comp D c₀ ((x : Int), (y : Int))) := by
    intro w hag c₀ hc₀ x y hx hy
    rw [(rd w hag).2.2 x y hx hy]
    constructor
    · rintro ⟨c₁, hc₁, h⟩
      rwa [hc₀.unique hc₁]
    · exact fun h => ⟨c₀, hc₀, h⟩
  have hposC : ∀ c₀, PosCells (comp D c₀) := fun c₀ c hc => hpos c (comp_mem hc)
  refine winFix_exact hK (w2Body m s) hlen hz (T2 m s D) ?_ ?_
  · -- soundness
    intro w hag hsd a b c d ha hb hc hd hbody
    obtain ⟨hRw, hNLw, _⟩ := rd w hag
    rw [eval_w2Body] at hbody
    -- the facts of the previous time
    have prevWalk : ∀ t x y, t ≤ L → x ≤ L → y ≤ L → WBit w L 2 0 t x y →
        ∃ c₀, IsLeastCell D c₀ ∧ bwalk (comp D c₀) c₀ t = ((x : Int), (y : Int)) := by
      intro t x y ht hx hy hbit
      obtain ⟨c₀, hc₀, h⟩ := hsd 0 t x y (by omega) ht hx hy hbit
      rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨c₀, hc₀, h⟩
      · omega
      · omega
    have prevDep : ∀ {c₀}, IsLeastCell D c₀ → ∀ t e, t ≤ L → e ≤ L → WBit w L 2 1 t e 0 →
        (blab m s (comp D c₀) c₀ t).len = e := by
      intro c₀ hc₀ t e ht he hbit
      obtain ⟨c₁, hc₁, h⟩ := hsd 1 t e 0 (by omega) ht he (Nat.zero_le _) hbit
      rw [hc₀.unique hc₁]
      rcases h with ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨h, _⟩
      · omega
      · exact h
      · omega
    have prevLab : ∀ {c₀}, IsLeastCell D c₀ → ∀ t k c', t ≤ L → k ≤ L → c' ≤ L →
        WBit w L 2 2 t k c' → codeAt (blab m s (comp D c₀) c₀ t) k = some c' := by
      intro c₀ hc₀ t k c' ht hk hc' hbit
      obtain ⟨c₁, hc₁, h⟩ := hsd 2 t k c' (by omega) ht hk hc' hbit
      rw [hc₀.unique hc₁]
      rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · omega
      · omega
      · exact h
    -- a move of the walk
    have move : ∀ dir t, dir < 4 → MoveW w L dir t → ∃ c₀, IsLeastCell D c₀ ∧ dir < 4 ∧
        blab m s (comp D c₀) c₀ (t + 1) =
          (blab m s (comp D c₀) c₀ t).act (dKind dir) (dSign dir) := by
      intro dir t hd4 ⟨ht, px, hpx, py, hpy, qx, hqx, qy, hqy, h1, h2, hdir⟩
      obtain ⟨c₀, hc₀, e1⟩ := prevWalk t px py (by omega) (by omega) (by omega) h1
      obtain ⟨c₁, hc₁, e2⟩ := prevWalk (t + 1) qx qy ht (by omega) (by omega) h2
      rw [← hc₀.unique hc₁] at e2
      have hdp := (dirW_iff hd4 px py qx qy).mp hdir
      rw [← e1, ← e2] at hdp
      exact ⟨c₀, hc₀, hd4, by show bmove _ _ _ = _; rw [bmove_dir hdp]⟩
    rcases hbody with ⟨rfl, hr⟩ | ⟨rfl, rfl, hr⟩ | ⟨rfl, hb1, dir, hdir, hstep⟩
    · -- the walk
      rcases hr with ⟨rfl, hin, hnl⟩ | ⟨hb1, px, hpx, py, hpy, hprev, hnext⟩
      · have hD := (hRw c d).mp hin
        have hleast : IsLeastCell D ((c : Int), (d : Int)) :=
          ⟨hD, fun e he hbe => hnl ((hNLw c d hc hd).mpr ⟨e, he, hbe⟩)⟩
        exact ⟨_, hleast, Or.inl ⟨rfl, rfl⟩⟩
      · obtain ⟨c₀, hc₀, hw⟩ := prevWalk (b - 1) px py (by omega) (by omega) (by omega) hprev
        refine ⟨c₀, hc₀, Or.inl ⟨rfl, ?_⟩⟩
        have hcn := (cnextW_iff (readC w hag hc₀) (hposC c₀) (by omega) (by omega)).mp hnext
        rw [show b = b - 1 + 1 by omega]
        show cnext (comp D c₀) (bwalk (comp D c₀) c₀ (b - 1)) = _
        rw [hw, hcn]
    · -- the lengths of the labels
      rcases hr with ⟨rfl, rfl, x, hx, y, hy, hbit⟩ | ⟨hb1, dir, hdir, hmv, hcase⟩
      · obtain ⟨c₀, hc₀, _⟩ := prevWalk 0 x y (by omega) (by omega) (by omega) hbit
        exact ⟨c₀, hc₀, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
      · obtain ⟨c₀, hc₀, hd4, hact⟩ := move dir (b - 1) hdir hmv
        refine ⟨c₀, hc₀, Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)⟩
        rw [show b = b - 1 + 1 by omega, hact]
        have hac := act_code hm hs hd4 (blab m s (comp D c₀) c₀ (b - 1))
        rcases hcase with ⟨h0, rfl⟩ | ⟨e, he, he1, hdep, c', hc', hlab, hout⟩
        · exact (hac.1 (prevDep hc₀ _ _ (by omega) (by omega) h0)).1
        · have hlen' := prevDep hc₀ _ _ (by omega) (by omega) hdep
          have hcode := prevLab hc₀ _ _ _ (by omega) (by omega) (by omega) hlab
          obtain ⟨o1, o2, o3⟩ := hac.2 (e - 1) c' (by omega) hcode
          rcases hout with ⟨h1, h2, rfl⟩ | ⟨h1, h2, h3⟩ | ⟨h1, rfl⟩
          · rw [(o1 ⟨h1, h2⟩).1]; omega
          · rw [(o2 ⟨h1, h2⟩).1]; omega
          · rw [(o3 h1).1]; omega
    · -- the codes of the labels
      obtain ⟨hmv, hcase⟩ := hstep
      obtain ⟨c₀, hc₀, hd4, hact⟩ := move dir (b - 1) hdir hmv
      refine ⟨c₀, hc₀, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
      rw [show b = b - 1 + 1 by omega, hact]
      have hac := act_code hm hs hd4 (blab m s (comp D c₀) c₀ (b - 1))
      rcases hcase with ⟨h0, rfl, rfl⟩ | ⟨e, he, he1, hdep, c', hc', hlab, hout⟩
      · exact (hac.1 (prevDep hc₀ _ _ (by omega) (by omega) h0)).2
      · have hlen' := prevDep hc₀ _ _ (by omega) (by omega) hdep
        have hcode := prevLab hc₀ _ _ _ (by omega) (by omega) (by omega) hlab
        obtain ⟨o1, o2, o3⟩ := hac.2 (e - 1) c' (by omega) hcode
        rcases hout with ⟨h1, h2, h3, rfl⟩ | ⟨h1, hk, hpc⟩ | ⟨h1, h3, rfl⟩ | ⟨h3, hcopy⟩
        · rw [show c = e - 1 by omega]; exact (o1 ⟨h1, h2⟩).2.1
        · rw [hpc, show c = e - 1 + 1 by omega]; exact (o3 h1).2.1
        · rw [(o3 h1).2.2 c (by omega), show c = e - 1 by omega]; exact hcode
        · have hk := prevLab hc₀ _ _ _ (by omega) hc hd hcopy
          by_cases hsk : SameK m dir c'
          · by_cases hpk : PopC m s dir c'
            · rw [(o2 ⟨hsk, hpk⟩).2 c (by omega)]; exact hk
            · rw [(o1 ⟨hsk, hpk⟩).2.2 c (by omega)]; exact hk
          · rw [(o3 hsk).2.2 c (by omega)]; exact hk
  · -- completeness
    intro w hag hcl a b c d ha hb hc hd hT
    obtain ⟨hRw, hNLw, _⟩ := rd w hag
    obtain ⟨c₀, hc₀, hT⟩ := hT
    let C := comp D c₀
    have co := fun i => bwalk_coords (L := L) hR hpos hc₀ i
    have key : ∀ i, i ≤ L →
        (∀ x y : Nat, bwalk C c₀ i = ((x : Int), (y : Int)) → WBit w L 2 0 i x y) ∧
        WBit w L 2 1 i (blab m s C c₀ i).len 0 ∧
        ∀ k c', codeAt (blab m s C c₀ i) k = some c' → WBit w L 2 2 i k c' := by
      intro i
      induction i with
      | zero =>
        intro _
        obtain ⟨x₀, y₀, e₀, h1, h2, h3, h4⟩ := co 0
        have hwalk : WBit w L 2 0 0 x₀ y₀ := by
          apply hcl 0 0 x₀ y₀ (by omega) (by omega) h2 h4
          rw [eval_w2Body]
          refine Or.inl ⟨rfl, Or.inl ⟨rfl, (hRw x₀ y₀).mpr ?_, fun hbit => ?_⟩⟩
          · have := hc₀.1; rw [show c₀ = bwalk C c₀ 0 from rfl, e₀] at this; exact this
          · obtain ⟨e, he, hbe⟩ := (hNLw x₀ y₀ h2 h4).mp hbit
            rw [show ((x₀ : Int), (y₀ : Int)) = c₀ from e₀.symm] at hbe
            exact hc₀.2 e he hbe
        refine ⟨fun x y hxy => ?_, ?_, fun k c' hk => ?_⟩
        · rw [e₀] at hxy
          have e1 : x = x₀ := by have := congrArg Prod.fst hxy; dsimp only at this; omega
          have e2 : y = y₀ := by have := congrArg Prod.snd hxy; dsimp only at this; omega
          rw [e1, e2]; exact hwalk
        · apply hcl 1 0 0 0 (by omega) (by omega) (by omega) (by omega)
          rw [eval_w2Body]
          exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, rfl, x₀, by omega, y₀, by omega, hwalk⟩⟩)
        · exact absurd (codeAt_lt hk) (by show ¬ _ < 0; omega)
      | succ i ih =>
        intro hi
        obtain ⟨ihW, ihD, ihL⟩ := ih (by omega)
        obtain ⟨x₁, y₁, e₁, _, hx₁, _, hy₁⟩ := co i
        obtain ⟨x₂, y₂, e₂, _, hx₂, _, hy₂⟩ := co (i + 1)
        obtain ⟨dir, hdir, hact⟩ := blab_step m s hc₀ i
        have hd4 := hdir.lt
        have hwalk : WBit w L 2 0 (i + 1) x₂ y₂ := by
          apply hcl 0 (i + 1) x₂ y₂ (by omega) hi hx₂ hy₂
          rw [eval_w2Body]
          refine Or.inl ⟨rfl, Or.inr ⟨by omega, x₁, by omega, y₁, by omega, ihW x₁ y₁ e₁, ?_⟩⟩
          rw [cnextW_iff (readC w hag hc₀) (hposC c₀) hx₁ hy₁, ← e₁, ← e₂]
          rfl
        have hmove : MoveW w L dir i := by
          rw [e₁, e₂] at hdir
          exact ⟨hi, x₁, by omega, y₁, by omega, x₂, by omega, y₂, by omega, ihW x₁ y₁ e₁, hwalk,
            (dirW_iff hd4 _ _ _ _).mpr hdir⟩
        have hac := act_code hm hs hd4 (blab m s C c₀ i)
        have hlenle := len_blab_le (m := m) (s := s) C c₀ i
        have depRule : ∀ d', DepStepW m s w L dir i d' → d' ≤ L →
            WBit w L 2 1 (i + 1) d' 0 := by
          intro d' h hd'
          apply hcl 1 (i + 1) d' 0 (by omega) hi hd' (by omega)
          rw [eval_w2Body]
          exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr ⟨by omega, dir, hd4, h⟩⟩)
        have labRule : ∀ k c', LabStepW m s w L dir i k c' → k ≤ L → c' ≤ L →
            WBit w L 2 2 (i + 1) k c' := by
          intro k c' h hk hc'
          apply hcl 2 (i + 1) k c' (by omega) hi hk hc'
          rw [eval_w2Body]
          exact Or.inr (Or.inr ⟨rfl, by omega, dir, hd4, h⟩)
        have hlen1 := len_blab_le (m := m) (s := s) C c₀ (i + 1)
        refine ⟨fun x y hxy => ?_, ?_, fun k c' hk => ?_⟩
        · rw [e₂] at hxy
          have e1 : x = x₂ := by have := congrArg Prod.fst hxy; dsimp only at this; omega
          have e2 : y = y₂ := by have := congrArg Prod.snd hxy; dsimp only at this; omega
          rw [e1, e2]; exact hwalk
        · rw [hact]
          rw [hact] at hlen1
          by_cases h0 : (blab m s C c₀ i).len = 0
          · rw [(hac.1 h0).1]
            exact depRule 1 ⟨hmove, Or.inl ⟨by rw [h0] at ihD; exact ihD, rfl⟩⟩ (by omega)
          · obtain ⟨d, hd⟩ : ∃ d, (blab m s C c₀ i).len = d + 1 :=
              ⟨_, (Nat.succ_pred_eq_of_ne_zero h0).symm⟩
            obtain ⟨c', hc'⟩ : ∃ c', codeAt (blab m s C c₀ i) d = some c' := by
              unfold codeAt
              have : d < (blab m s C c₀ i).word.reverse.length := by
                rw [List.length_reverse]; unfold FP.len at hd; omega
              rw [List.getElem?_eq_getElem this]
              exact ⟨_, rfl⟩
            have hcb := codeAt_bound hc'
            obtain ⟨o1, o2, o3⟩ := hac.2 d c' hd hc'
            have pre : WBit w L 2 1 i (d + 1) 0 ∧ WBit w L 2 2 i (d + 1 - 1) c' :=
              ⟨by rw [← hd]; exact ihD, by rw [Nat.add_sub_cancel]; exact ihL d c' hc'⟩
            by_cases hsk : SameK m dir c'
            · by_cases hpk : PopC m s dir c'
              · rw [(o2 ⟨hsk, hpk⟩).1]
                exact depRule d ⟨hmove, Or.inr ⟨d + 1, by omega, by omega, pre.1, c', by omega,
                  pre.2, Or.inr (Or.inl ⟨hsk, hpk, rfl⟩)⟩⟩ (by omega)
              · rw [(o1 ⟨hsk, hpk⟩).1]
                exact depRule (d + 1) ⟨hmove, Or.inr ⟨d + 1, by omega, by omega, pre.1, c',
                  by omega, pre.2, Or.inl ⟨hsk, hpk, rfl⟩⟩⟩ (by omega)
            · rw [(o3 hsk).1]
              rw [(o3 hsk).1] at hlen1
              exact depRule (d + 2) ⟨hmove, Or.inr ⟨d + 1, by omega, by omega, pre.1, c', by omega,
                pre.2, Or.inr (Or.inr ⟨hsk, rfl⟩)⟩⟩ (by omega)
        · rw [hact] at hk
          have hkb := codeAt_bound hk
          have hklt := codeAt_lt hk
          rw [hact] at hlen1
          by_cases h0 : (blab m s C c₀ i).len = 0
          · obtain ⟨l1, l2⟩ := hac.1 h0
            have hk0 : k = 0 := by rw [l1] at hklt; omega
            subst hk0
            rw [l2] at hk
            cases hk
            exact labRule 0 _ ⟨hmove, Or.inl ⟨by rw [h0] at ihD; exact ihD, rfl, rfl⟩⟩ (by omega)
              (by omega)
          · obtain ⟨d, hd⟩ : ∃ d, (blab m s C c₀ i).len = d + 1 :=
              ⟨_, (Nat.succ_pred_eq_of_ne_zero h0).symm⟩
            obtain ⟨c'', hc''⟩ : ∃ c'', codeAt (blab m s C c₀ i) d = some c'' := by
              unfold codeAt
              have : d < (blab m s C c₀ i).word.reverse.length := by
                rw [List.length_reverse]; unfold FP.len at hd; omega
              rw [List.getElem?_eq_getElem this]
              exact ⟨_, rfl⟩
            have hcb := codeAt_bound hc''
            obtain ⟨o1, o2, o3⟩ := hac.2 d c'' hd hc''
            have pre : WBit w L 2 1 i (d + 1) 0 ∧ WBit w L 2 2 i (d + 1 - 1) c'' :=
              ⟨by rw [← hd]; exact ihD, by rw [Nat.add_sub_cancel]; exact ihL d c'' hc''⟩
            have copy : k < d → codeAt (blab m s C c₀ i) k = some c' →
                WBit w L 2 2 (i + 1) k c' := fun hkd hk' =>
              labRule k c' ⟨hmove, Or.inr ⟨d + 1, by omega, by omega, pre.1, c'', by omega, pre.2,
                Or.inr (Or.inr (Or.inr ⟨by omega, ihL k c' hk'⟩))⟩⟩ (by omega) (by omega)
            by_cases hsk : SameK m dir c''
            · by_cases hpk : PopC m s dir c''
              · obtain ⟨l1, l2⟩ := o2 ⟨hsk, hpk⟩
                rw [l1] at hklt
                rw [l2 k hklt] at hk
                exact copy hklt hk
              · obtain ⟨l1, l2, l3⟩ := o1 ⟨hsk, hpk⟩
                rw [l1] at hklt
                by_cases hkd : k < d
                · rw [l3 k hkd] at hk
                  exact copy hkd hk
                · have : k = d := by omega
                  subst this
                  rw [l2] at hk
                  cases hk
                  exact labRule k _ ⟨hmove, Or.inr ⟨k + 1, by omega, by omega, pre.1, c'', by omega,
                    pre.2, Or.inl ⟨hsk, hpk, rfl, rfl⟩⟩⟩ (by omega) (by omega)
            · obtain ⟨l1, l2, l3⟩ := o3 hsk
              rw [l1] at hklt
              by_cases hkd : k < d
              · rw [l3 k (by omega)] at hk
                exact copy hkd hk
              · by_cases hkd' : k = d
                · subst hkd'
                  rw [l3 k (Nat.le_refl _), hc''] at hk
                  cases hk
                  exact labRule k _ ⟨hmove, Or.inr ⟨k + 1, by omega, by omega, pre.1, c', by omega,
                    pre.2, Or.inr (Or.inr (Or.inl ⟨hsk, rfl, rfl⟩))⟩⟩ (by omega) (by omega)
                · have : k = d + 1 := by omega
                  subst this
                  rw [l2] at hk
                  cases hk
                  exact labRule (d + 1) _ ⟨hmove, Or.inr ⟨d + 1, by omega, by omega, pre.1, c'',
                    by omega, pre.2, Or.inr (Or.inl ⟨hsk, rfl, rfl⟩)⟩⟩ (by omega) (by omega)
    obtain ⟨kW, kD, kL⟩ := key b hb
    rcases hT with ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, h⟩
    · exact kW c d h
    · rw [← h]; exact kD
    · exact kL c d h

end Tiling.Rect2
