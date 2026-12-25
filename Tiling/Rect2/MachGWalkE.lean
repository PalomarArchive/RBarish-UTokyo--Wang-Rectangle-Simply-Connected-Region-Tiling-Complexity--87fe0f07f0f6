module

public import Tiling.Rect2.MachGWalk
import Lean.Elab.Tactic.Omega

/-!
# The window of a walk from a given start point is exact

After its fixed point, the window `kW` holds exactly the points of the canonical boundary walk
of the set `C` of the window `1` from the start point `o`, the lengths of the labels in
`FP p q` along the walk and the codes of their syllables, for all times up to the length `L` of
the data part (`wk_exact`). Soundness follows the rule case by case (`act_code`,
`cnextW_iff`); completeness is an induction on the time.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-- **The window of a walk from `o` after its fixed point.** -/
theorem wk_exact {K kW : Nat} (hK : kW < K) (hkW : kW ≠ 1) {p q : Nat} (hp : 2 ≤ p)
    (hq : 2 ≤ q) (st : Fm 5) {v : Word} {L : Nat} (hlen : v.length = L + K * quads L)
    (hz : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit v L kW a b c d)
    {C : Cell → Prop} (hpos : PosCells C)
    (hbd : ∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) (hpqL : p + q ≤ L)
    (hC : ∀ x y : Nat, x ≤ L → y ≤ L → (WBit v L 1 0 x y 0 ↔ C ((x : Int), (y : Int))))
    {ox oy : Nat} (ho : Topo.BoundaryPoint C ((ox : Int), (oy : Int)))
    (hst : ∀ w, Agree (InWin L kW) v w → ∀ a b x y : Nat, x ≤ L → y ≤ L →
      (st.eval w (env4 a b x y L) ↔ x = ox ∧ y = oy)) :
    Agree (InWin L kW) v (winFix K kW (wkBody kW p q st) v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (winFix K kW (wkBody kW p q st) v) L kW a b c d ↔
          TWk p q C ((ox : Int), (oy : Int)) a b c d) := by
  let o : Cell := ((ox : Int), (oy : Int))
  have readC : ∀ w, Agree (InWin L kW) v w → ∀ x y : Nat, x ≤ L → y ≤ L →
      (WBit w L 1 0 x y 0 ↔ C ((x : Int), (y : Int))) := by
    intro w hag x y hx hy
    rw [hag.wbit (inWin_ne (inWin_wpos (by omega) hx hy (Nat.zero_le _)) hkW)]
    exact hC x y hx hy
  have co := fun i => bwalk_coords_of hbd ho i
  refine winFix_exact hK (wkBody kW p q st) hlen hz (TWk p q C o) ?_ ?_
  · -- soundness
    intro w hag hsd a b c d ha hb hc hd hbody
    rw [eval_wkBody] at hbody
    have prevWalk : ∀ t x y, t ≤ L → x ≤ L → y ≤ L → WBit w L kW 0 t x y →
        bwalk C o t = ((x : Int), (y : Int)) := by
      intro t x y ht hx hy hbit
      rcases hsd 0 t x y (by omega) ht hx hy hbit with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · omega
      · omega
    have prevDep : ∀ t e, t ≤ L → e ≤ L → WBit w L kW 1 t e 0 → (blab p q C o t).len = e := by
      intro t e ht he hbit
      rcases hsd 1 t e 0 (by omega) ht he (Nat.zero_le _) hbit with ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨h, _⟩
      · omega
      · exact h
      · omega
    have prevLab : ∀ t k c', t ≤ L → k ≤ L → c' ≤ L → WBit w L kW 2 t k c' →
        codeAt (blab p q C o t) k = some c' := by
      intro t k c' ht hk hc' hbit
      rcases hsd 2 t k c' (by omega) ht hk hc' hbit with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · omega
      · omega
      · exact h
    have move : ∀ dir t, dir < 4 → MoveG kW w L dir t →
        blab p q C o (t + 1) = (blab p q C o t).act (dKind dir) (dSign dir) := by
      intro dir t hd4 ⟨ht, px, hpx, py, hpy, qx, hqx, qy, hqy, h1, h2, hdir⟩
      have e1 := prevWalk t px py (by omega) (by omega) (by omega) h1
      have e2 := prevWalk (t + 1) qx qy ht (by omega) (by omega) h2
      have hdp := (dirW_iff hd4 px py qx qy).mp hdir
      rw [← e1, ← e2] at hdp
      show bmove _ _ _ = _
      rw [bmove_dir hdp]
    rcases hbody with ⟨rfl, hr⟩ | ⟨rfl, rfl, hr⟩ | ⟨rfl, hb1, dir, hdir, hstep⟩
    · rcases hr with ⟨rfl, hst'⟩ | ⟨hb1, px, hpx, py, hpy, hprev, hnext⟩
      · obtain ⟨rfl, rfl⟩ := (hst w hag 0 0 c d hc hd).mp hst'
        exact Or.inl ⟨rfl, rfl⟩
      · have hw := prevWalk (b - 1) px py (by omega) (by omega) (by omega) hprev
        refine Or.inl ⟨rfl, ?_⟩
        have hcn := (cnextW_iff (readC w hag) hpos (by omega) (by omega)).mp hnext
        rw [show b = b - 1 + 1 by omega]
        show cnext C (bwalk C o (b - 1)) = _
        rw [hw, hcn]
    · rcases hr with ⟨rfl, rfl, _⟩ | ⟨hb1, dir, hdir, hmv, hcase⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · have hact := move dir (b - 1) hdir hmv
        refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
        rw [show b = b - 1 + 1 by omega, hact]
        have hac := act_code hp hq hdir (blab p q C o (b - 1))
        rcases hcase with ⟨h0, rfl⟩ | ⟨e, he, he1, hdep, c', hc', hlab, hout⟩
        · exact (hac.1 (prevDep _ _ (by omega) (by omega) h0)).1
        · have hlen' := prevDep _ _ (by omega) (by omega) hdep
          have hcode := prevLab _ _ _ (by omega) (by omega) (by omega) hlab
          obtain ⟨o1, o2, o3⟩ := hac.2 (e - 1) c' (by omega) hcode
          rcases hout with ⟨h1, h2, rfl⟩ | ⟨h1, h2, h3⟩ | ⟨h1, rfl⟩
          · rw [(o1 ⟨h1, h2⟩).1]; omega
          · rw [(o2 ⟨h1, h2⟩).1]; omega
          · rw [(o3 h1).1]; omega
    · obtain ⟨hmv, hcase⟩ := hstep
      have hact := move dir (b - 1) hdir hmv
      refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      rw [show b = b - 1 + 1 by omega, hact]
      have hac := act_code hp hq hdir (blab p q C o (b - 1))
      rcases hcase with ⟨h0, rfl, rfl⟩ | ⟨e, he, he1, hdep, c', hc', hlab, hout⟩
      · exact (hac.1 (prevDep _ _ (by omega) (by omega) h0)).2
      · have hlen' := prevDep _ _ (by omega) (by omega) hdep
        have hcode := prevLab _ _ _ (by omega) (by omega) (by omega) hlab
        obtain ⟨o1, o2, o3⟩ := hac.2 (e - 1) c' (by omega) hcode
        rcases hout with ⟨h1, h2, h3, rfl⟩ | ⟨h1, hk, hpc⟩ | ⟨h1, h3, rfl⟩ | ⟨h3, hcopy⟩
        · rw [show c = e - 1 by omega]; exact (o1 ⟨h1, h2⟩).2.1
        · rw [hpc, show c = e - 1 + 1 by omega]; exact (o3 h1).2.1
        · rw [(o3 h1).2.2 c (by omega), show c = e - 1 by omega]; exact hcode
        · have hk := prevLab _ _ _ (by omega) hc hd hcopy
          by_cases hsk : SameK p dir c'
          · by_cases hpk : PopC p q dir c'
            · rw [(o2 ⟨hsk, hpk⟩).2 c (by omega)]; exact hk
            · rw [(o1 ⟨hsk, hpk⟩).2.2 c (by omega)]; exact hk
          · rw [(o3 hsk).2.2 c (by omega)]; exact hk
  · -- completeness
    intro w hag hcl a b c d ha hb hc hd hT
    have key : ∀ i, i ≤ L →
        (∀ x y : Nat, bwalk C o i = ((x : Int), (y : Int)) → WBit w L kW 0 i x y) ∧
        WBit w L kW 1 i (blab p q C o i).len 0 ∧
        ∀ k c', codeAt (blab p q C o i) k = some c' → WBit w L kW 2 i k c' := by
      intro i
      induction i with
      | zero =>
        intro _
        have hox : ox ≤ L ∧ oy ≤ L := by
          obtain ⟨x₀, y₀, e₀, _, h2, _, h4⟩ := co 0
          have e₀' : ((ox : Int), (oy : Int)) = ((x₀ : Int), (y₀ : Int)) := e₀
          have e1 : x₀ = ox := by have := congrArg Prod.fst e₀'; dsimp only at this; omega
          have e2 : y₀ = oy := by have := congrArg Prod.snd e₀'; dsimp only at this; omega
          omega
        have hwalk : WBit w L kW 0 0 ox oy := by
          apply hcl 0 0 ox oy (by omega) (by omega) hox.1 hox.2
          rw [eval_wkBody]
          exact Or.inl ⟨rfl, Or.inl ⟨rfl, (hst w hag 0 0 ox oy hox.1 hox.2).mpr ⟨rfl, rfl⟩⟩⟩
        refine ⟨fun x y hxy => ?_, ?_, fun k c' hk => ?_⟩
        · have hxy' : ((ox : Int), (oy : Int)) = ((x : Int), (y : Int)) := hxy
          have e1 : x = ox := by have := congrArg Prod.fst hxy'; dsimp only at this; omega
          have e2 : y = oy := by have := congrArg Prod.snd hxy'; dsimp only at this; omega
          rw [e1, e2]; exact hwalk
        · apply hcl 1 0 0 0 (by omega) (by omega) (by omega) (by omega)
          rw [eval_wkBody]
          exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, rfl, ox, by omega, oy, by omega, hwalk⟩⟩)
        · exact absurd (codeAt_lt hk) (by show ¬ _ < 0; omega)
      | succ i ih =>
        intro hi
        obtain ⟨ihW, ihD, ihL⟩ := ih (by omega)
        obtain ⟨x₁, y₁, e₁, _, hx₁, _, hy₁⟩ := co i
        obtain ⟨x₂, y₂, e₂, _, hx₂, _, hy₂⟩ := co (i + 1)
        obtain ⟨dir, hdir, hact⟩ := blab_step_of p q ho i
        have hd4 := hdir.lt
        have hwalk : WBit w L kW 0 (i + 1) x₂ y₂ := by
          apply hcl 0 (i + 1) x₂ y₂ (by omega) hi hx₂ hy₂
          rw [eval_wkBody]
          refine Or.inl ⟨rfl, Or.inr ⟨by omega, x₁, by omega, y₁, by omega, ihW x₁ y₁ e₁, ?_⟩⟩
          rw [cnextW_iff (readC w hag) hpos hx₁ hy₁, ← e₁, ← e₂]
          rfl
        have hmove : MoveG kW w L dir i := by
          rw [e₁, e₂] at hdir
          exact ⟨hi, x₁, by omega, y₁, by omega, x₂, by omega, y₂, by omega, ihW x₁ y₁ e₁, hwalk,
            (dirW_iff hd4 _ _ _ _).mpr hdir⟩
        have hac := act_code hp hq hd4 (blab p q C o i)
        have depRule : ∀ d', DepStepG kW p q w L dir i d' → d' ≤ L →
            WBit w L kW 1 (i + 1) d' 0 := by
          intro d' h hd'
          apply hcl 1 (i + 1) d' 0 (by omega) hi hd' (by omega)
          rw [eval_wkBody]
          exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr ⟨by omega, dir, hd4, h⟩⟩)
        have labRule : ∀ k c', LabStepG kW p q w L dir i k c' → k ≤ L → c' ≤ L →
            WBit w L kW 2 (i + 1) k c' := by
          intro k c' h hk hc'
          apply hcl 2 (i + 1) k c' (by omega) hi hk hc'
          rw [eval_wkBody]
          exact Or.inr (Or.inr ⟨rfl, by omega, dir, hd4, h⟩)
        have hlenle := len_blab_le (m := p) (s := q) C o i
        have hlen1 := len_blab_le (m := p) (s := q) C o (i + 1)
        refine ⟨fun x y hxy => ?_, ?_, fun k c' hk => ?_⟩
        · rw [e₂] at hxy
          have e1 : x = x₂ := by have := congrArg Prod.fst hxy; dsimp only at this; omega
          have e2 : y = y₂ := by have := congrArg Prod.snd hxy; dsimp only at this; omega
          rw [e1, e2]; exact hwalk
        · rw [hact]
          rw [hact] at hlen1
          by_cases h0 : (blab p q C o i).len = 0
          · rw [(hac.1 h0).1]
            exact depRule 1 ⟨hmove, Or.inl ⟨by rw [h0] at ihD; exact ihD, rfl⟩⟩ (by omega)
          · obtain ⟨d, hd⟩ : ∃ d, (blab p q C o i).len = d + 1 :=
              ⟨_, (Nat.succ_pred_eq_of_ne_zero h0).symm⟩
            obtain ⟨c', hc'⟩ : ∃ c', codeAt (blab p q C o i) d = some c' := by
              unfold codeAt
              have : d < (blab p q C o i).word.reverse.length := by
                rw [List.length_reverse]; unfold FP.len at hd; omega
              rw [List.getElem?_eq_getElem this]
              exact ⟨_, rfl⟩
            have hcb := codeAt_bound hc'
            obtain ⟨o1, o2, o3⟩ := hac.2 d c' hd hc'
            have pre : WBit w L kW 1 i (d + 1) 0 ∧ WBit w L kW 2 i (d + 1 - 1) c' :=
              ⟨by rw [← hd]; exact ihD, by rw [Nat.add_sub_cancel]; exact ihL d c' hc'⟩
            by_cases hsk : SameK p dir c'
            · by_cases hpk : PopC p q dir c'
              · rw [(o2 ⟨hsk, hpk⟩).1]
                exact depRule d ⟨hmove, Or.inr ⟨d + 1, by omega, by omega, pre.1, c', by omega,
                  pre.2, Or.inr (Or.inl ⟨hsk, hpk, rfl⟩)⟩⟩ (by omega)
              · rw [(o1 ⟨hsk, hpk⟩).1]
                exact depRule (d + 1) ⟨hmove, Or.inr ⟨d + 1, by omega, by omega, pre.1, c',
                  by omega, pre.2, Or.inl ⟨hsk, hpk, rfl⟩⟩⟩ (by omega)
            · rw [(o3 hsk).1]
              rw [(o3 hsk).1] at hlen1
              exact depRule (d + 2) ⟨hmove, Or.inr ⟨d + 1, by omega, by omega, pre.1, c',
                by omega, pre.2, Or.inr (Or.inr ⟨hsk, rfl⟩)⟩⟩ (by omega)
        · rw [hact] at hk
          have hkb := codeAt_bound hk
          have hklt := codeAt_lt hk
          rw [hact] at hlen1
          by_cases h0 : (blab p q C o i).len = 0
          · obtain ⟨l1, l2⟩ := hac.1 h0
            have hk0 : k = 0 := by rw [l1] at hklt; omega
            subst hk0
            rw [l2] at hk
            cases hk
            exact labRule 0 _ ⟨hmove, Or.inl ⟨by rw [h0] at ihD; exact ihD, rfl, rfl⟩⟩
              (by omega) (by omega)
          · obtain ⟨d, hd⟩ : ∃ d, (blab p q C o i).len = d + 1 :=
              ⟨_, (Nat.succ_pred_eq_of_ne_zero h0).symm⟩
            obtain ⟨c'', hc''⟩ : ∃ c'', codeAt (blab p q C o i) d = some c'' := by
              unfold codeAt
              have : d < (blab p q C o i).word.reverse.length := by
                rw [List.length_reverse]; unfold FP.len at hd; omega
              rw [List.getElem?_eq_getElem this]
              exact ⟨_, rfl⟩
            have hcb := codeAt_bound hc''
            obtain ⟨o1, o2, o3⟩ := hac.2 d c'' hd hc''
            have pre : WBit w L kW 1 i (d + 1) 0 ∧ WBit w L kW 2 i (d + 1 - 1) c'' :=
              ⟨by rw [← hd]; exact ihD, by rw [Nat.add_sub_cancel]; exact ihL d c'' hc''⟩
            have copy : k < d → codeAt (blab p q C o i) k = some c' →
                WBit w L kW 2 (i + 1) k c' := fun hkd hk' =>
              labRule k c' ⟨hmove, Or.inr ⟨d + 1, by omega, by omega, pre.1, c'', by omega,
                pre.2, Or.inr (Or.inr (Or.inr ⟨by omega, ihL k c' hk'⟩))⟩⟩ (by omega) (by omega)
            by_cases hsk : SameK p dir c''
            · by_cases hpk : PopC p q dir c''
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
                  exact labRule k _ ⟨hmove, Or.inr ⟨k + 1, by omega, by omega, pre.1, c'',
                    by omega, pre.2, Or.inl ⟨hsk, hpk, rfl, rfl⟩⟩⟩ (by omega) (by omega)
            · obtain ⟨l1, l2, l3⟩ := o3 hsk
              rw [l1] at hklt
              by_cases hkd : k < d
              · rw [l3 k (by omega)] at hk
                exact copy hkd hk
              · by_cases hkd' : k = d
                · subst hkd'
                  rw [l3 k (Nat.le_refl _), hc''] at hk
                  cases hk
                  exact labRule k _ ⟨hmove, Or.inr ⟨k + 1, by omega, by omega, pre.1, c',
                    by omega, pre.2, Or.inr (Or.inr (Or.inl ⟨hsk, rfl, rfl⟩))⟩⟩
                    (by omega) (by omega)
                · have : k = d + 1 := by omega
                  subst this
                  rw [l2] at hk
                  cases hk
                  exact labRule (d + 1) _ ⟨hmove, Or.inr ⟨d + 1, by omega, by omega, pre.1, c'',
                    by omega, pre.2, Or.inr (Or.inl ⟨hsk, rfl, rfl⟩)⟩⟩ (by omega) (by omega)
    obtain ⟨kW', kD, kL⟩ := key b hb
    rcases hT with ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, h⟩
    · exact kW' c d h
    · rw [← h]; exact kD
    · exact kL c d h

end Tiling.Rect2
