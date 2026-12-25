module

public import Tiling.Rect2.MachGConst
import Lean.Elab.Tactic.Omega

/-!
# The first ten windows of a round of the general case

`frontCW` computes the windows `0` to `9`: the seven windows of `frontFW`, the windows `7` and
`8` of the comparisons of prefixes of codes (second and first walk), and the window `9` of the
constants. `FrontOK` collects the meanings of the ten windows; it is kept by fixed points of
later windows (`FrontOK.of_agree`), and `frontC_exact` proves it for `frontCW`.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-- **The meanings of the first ten windows** for the set `D`, the least cell `c₀`, the chosen
time `t` and the start point `o` of the second walk. -/
def FrontOK (m n r s : Nat) (D : Cell → Prop) (c₀ o : Cell) (t L : Nat) (w : Word) : Prop :=
  ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
    (WBit w L 0 a b c d ↔ T0 m 0 D a b c d) ∧
    (WBit w L 1 a b c d ↔ T1 D a b c d) ∧
    (WBit w L 2 a b c d ↔ TWk m s (comp D c₀) c₀ a b c d) ∧
    (WBit w L 3 a b c d ↔ TN m s true (comp D c₀) c₀ L a b c d) ∧
    (WBit w L 4 a b c d ↔ TE m s true (comp D c₀) c₀ L a b c d) ∧
    (WBit w L 5 a b c d ↔ TWk r n (comp D c₀) o a b c d) ∧
    (WBit w L 6 a b c d ↔ TF m n r s (comp D c₀) c₀ o t L a b c d) ∧
    (WBit w L 7 a b c d ↔ (a = 0 ∧
      MisC (vcodes (blab r n (comp D c₀) o) (frameD (comp D c₀) c₀ t) b)
        (vcodes (blab r n (comp D c₀) o) (frameD (comp D c₀) c₀ t) c) d)) ∧
    (WBit w L 8 a b c d ↔ (a = 0 ∧
      MisC (vcodes (blab m s (comp D c₀) c₀) (frameD (comp D c₀) c₀ t) b)
        (vcodes (blab m s (comp D c₀) c₀) (frameD (comp D c₀) c₀ t) c) d)) ∧
    (WBit w L 9 a b c d ↔ ConstT (comp D c₀) c₀ t (TF m n r s (comp D c₀) c₀ o t L) L a b c d)

/-- The meanings of the first ten windows are kept by a fixed point of a later window. -/
theorem FrontOK.of_agree {m n r s : Nat} {D : Cell → Prop} {c₀ o : Cell} {t L k : Nat}
    {w w' : Word} (h : FrontOK m n r s D c₀ o t L w) (hag : Agree (InWin L k) w w')
    (hk : 10 ≤ k) : FrontOK m n r s D c₀ o t L w' := by
  intro a b c d ha hb hc hd
  have e : ∀ k', k' < 10 → (WBit w' L k' a b c d ↔ WBit w L k' a b c d) := fun k' hk' =>
    hag.wbit (inWin_ne (inWin_wpos ha hb hc hd) (by omega))
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h a b c d ha hb hc hd
  exact ⟨(e 0 (by omega)).trans h0, (e 1 (by omega)).trans h1, (e 2 (by omega)).trans h2,
    (e 3 (by omega)).trans h3, (e 4 (by omega)).trans h4, (e 5 (by omega)).trans h5,
    (e 6 (by omega)).trans h6, (e 7 (by omega)).trans h7, (e 8 (by omega)).trans h8,
    (e 9 (by omega)).trans h9⟩

/-- The virtual codes of the second labels in the window of the frame. -/
theorem tf_tag4 {m n r s : Nat} {C : Cell → Prop} {c₀ o : Cell} {t L b c d : Nat} :
    TF m n r s C c₀ o t L 4 b c d ↔
      vcodes (blab r n C o) (stepDir (bwalk C c₀ t) (bwalk C c₀ (t + 1))) b c = some d := by
  rw [← vcodes_iff _ (stepDir_lt _ _)]
  unfold TF
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
    · omega
    · omega
    · omega
    · omega
    · exact h
  · intro h; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩)))

/-- The virtual codes of the first labels in the window of the frame. -/
theorem tf_tag3 {m n r s : Nat} {C : Cell → Prop} {c₀ o : Cell} {t L b c d : Nat} :
    TF m n r s C c₀ o t L 3 b c d ↔
      vcodes (blab m s C c₀) (stepDir (bwalk C c₀ t) (bwalk C c₀ (t + 1))) b c = some d := by
  rw [← vcodes_iff _ (stepDir_lt _ _)]
  unfold TF
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
    · omega
    · omega
    · omega
    · exact h
    · omega
  · intro h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))

/-- **The first ten windows of a round.** -/
noncomputable def frontCW (K m n r s : Nat) (v : Word) : Word :=
  winFix K 9 constBody (winFix K 8 (mBody 6 3 2) (winFix K 7 (mBody 6 4 5)
    (frontFW K m n r s v)))

theorem polyTime_frontCW (K m n r s : Nat) : PolyTime (frontCW K m n r s) := by
  have h : PolyTime (fun v => winFix K 9 constBody (winFix K 8 (mBody 6 3 2)
      (winFix K 7 (mBody 6 4 5) (frontFW K m n r s v)))) :=
    polyTime_comp (polyTime_winFix _ _ _) (polyTime_comp (polyTime_winFix _ _ _)
      (polyTime_comp (polyTime_winFix _ _ _) (polyTime_frontFW K m n r s)))
  exact h

/-- The positions of the first ten windows. -/
def InFrontC (L j : Nat) : Prop := InFrontF L j ∨ InWin L 7 j ∨ InWin L 8 j ∨ InWin L 9 j

/-- **The first ten windows after their fixed points.** -/
theorem frontC_exact {K m n r s : Nat} (hK : 10 ≤ K) (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 2 ≤ r)
    (hn : 2 ≤ n) {v : Word} {L : Nat} (hlaid : Laid K L v) (hL : 2 ≤ L)
    (hbig : 2 * (m + n + r + s) ≤ L) {D : Cell → Prop} (hR : ReadsSet v L D) (hpos : PosCells D)
    {x₀ y₀ : Nat} (hc₀ : IsLeastCell D ((x₀ : Int), (y₀ : Int))) :
    ∃ t, IsChosenT m s true (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) L t ∧
    ∃ xs ys : Nat,
      bwalk (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) t =
        ((xs : Int), (ys : Int)) ∧
      Agree (InFrontC L) v (frontCW K m n r s v) ∧
      FrontOK m n r s D ((x₀ : Int), (y₀ : Int)) ((xs : Int), (ys : Int)) t L
        (frontCW K m n r s v) := by
  obtain ⟨t, ht, xs, ys, exy, ag, hw⟩ := frontF_exact (K := K) (by omega) hm hs hr hn hlaid hL
    (by omega) (by omega) hR hpos hc₀
  let c₀ : Cell := ((x₀ : Int), (y₀ : Int))
  let C := comp D c₀
  let o : Cell := ((xs : Int), (ys : Int))
  have hbd : ∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L := fun c hc => by
    obtain ⟨x, y, rfl, h1, h2, h3, h4⟩ := hR.bound hpos (comp_mem hc)
    dsimp only; omega
  have ho : Topo.BoundaryPoint C c₀ := isBoundaryPoint_iff.mp hc₀.bpoint
  let v6 := frontFW K m n r s v
  have hl6 : v6.length = L + K * quads L := ag.1.trans hlaid.1
  have hz : ∀ k, 7 ≤ k → ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit v6 L k a b c d := by
    intro k hk a b c d ha hb hc hd
    rw [ag.wbit (fun h => by
      rcases h with h | h
      · unfold InFront at h
        rcases h with h | h | h | h | h | h <;> exact not_inWin_lt ha hb hc hd (by omega) h
      · exact not_inWin_lt ha hb hc hd (by omega) h)]
    exact hlaid.zero
  let fd := frameD C c₀ t
  have hw6 := fun a b c d ha hb hc hd => (hw a b c d ha hb hc hd).2.2.2.2.2.2
  -- window 7
  obtain ⟨ag7, e7⟩ := wM_exact (K := K) (kF := 6) (kL := 5) (kM := 7) (by omega) (by omega)
    (by omega) 4 (by omega) (by omega) hl6 (hz 7 (by omega))
    (u := vcodes (blab r n C o) fd) (len := fun t => (blab r n C o t).len)
    (fun t j c ht hj hc => (hw6 4 t j c (by omega) ht hj hc).trans tf_tag4)
    (fun t e ht he => twk_len (by omega)
      (fun a b c d ha hb hc hd => (hw a b c d ha hb hc hd).2.2.2.2.2.1) ht he)
    (fun t j => vcodes_some_iff _ _ t j)
    (fun t j c h => by have := vcodes_le _ _ t j c h; omega)
    (fun t ht => by have := len_blab_le (m := r) (s := n) C o t; omega)
  let v7 := winFix K 7 (mBody 6 4 5) v6
  have hl7 : v7.length = L + K * quads L := ag7.1.trans hl6
  have k7 : ∀ k, k ≠ 7 → ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
      (WBit v7 L k a b c d ↔ WBit v6 L k a b c d) := fun k hk a b c d ha hb hc hd =>
    ag7.wbit (inWin_ne (inWin_wpos ha hb hc hd) (Ne.symm hk))
  -- window 8
  obtain ⟨ag8, e8⟩ := wM_exact (K := K) (kF := 6) (kL := 2) (kM := 8) (v := v7) (by omega)
    (by omega) (by omega) 3 (by omega) (by omega) hl7
    (fun a b c d ha hb hc hd h => hz 8 (by omega) a b c d ha hb hc hd
      ((k7 8 (by omega) a b c d ha hb hc hd).mp h))
    (u := vcodes (blab m s C c₀) fd) (len := fun t => (blab m s C c₀ t).len)
    (fun t j c ht hj hc => ((k7 6 (by omega) 3 t j c (by omega) ht hj hc).trans
      (hw6 3 t j c (by omega) ht hj hc)).trans tf_tag3)
    (fun t e ht he => twk_len (by omega)
      (fun a b c d ha hb hc hd => (k7 2 (by omega) a b c d ha hb hc hd).trans
        (hw a b c d ha hb hc hd).2.2.1) ht he)
    (fun t j => vcodes_some_iff _ _ t j)
    (fun t j c h => by have := vcodes_le _ _ t j c h; omega)
    (fun t ht => by have := len_blab_le (m := m) (s := s) C c₀ t; omega)
  let v8 := winFix K 8 (mBody 6 3 2) v7
  have hl8 : v8.length = L + K * quads L := ag8.1.trans hl7
  have k8 : ∀ k, k ≠ 7 → k ≠ 8 → ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
      (WBit v8 L k a b c d ↔ WBit v6 L k a b c d) := fun k hk hk' a b c d ha hb hc hd =>
    (ag8.wbit (inWin_ne (inWin_wpos ha hb hc hd) (Ne.symm hk'))).trans
      (k7 k hk a b c d ha hb hc hd)
  -- window 9
  obtain ⟨ag9, e9⟩ := wC_exact (K := K) (kC := 9) (v := v8) (by omega) (by omega) hL hl8
    (fun a b c d ha hb hc hd h => hz 9 (by omega) a b c d ha hb hc hd
      ((k8 9 (by omega) (by omega) a b c d ha hb hc hd).mp h)) hbd ho
    (fun a b c d ha hb hc hd => (k8 2 (by omega) (by omega) a b c d ha hb hc hd).trans
      (hw a b c d ha hb hc hd).2.2.1)
    (fun a b c d ha hb hc hd => (k8 3 (by omega) (by omega) a b c d ha hb hc hd).trans
      (hw a b c d ha hb hc hd).2.2.2.1)
    (fun a b c d ha hb hc hd => (k8 4 (by omega) (by omega) a b c d ha hb hc hd).trans
      (hw a b c d ha hb hc hd).2.2.2.2.1)
    (fun a b c d ha hb hc hd => (k8 6 (by omega) (by omega) a b c d ha hb hc hd).trans
      (hw6 a b c d ha hb hc hd)) ht
  refine ⟨t, ht, xs, ys, exy, ?_, ?_⟩
  · exact ((ag.trans ag7).trans (ag8.trans ag9)).mono (fun j hj => by
      unfold InFrontC
      rcases hj with (h | h) | (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h)))
  · intro a b c d ha hb hc hd
    have k9 : ∀ k, k ≠ 9 → (WBit (frontCW K m n r s v) L k a b c d ↔ WBit v8 L k a b c d) :=
      fun k hk => ag9.wbit (inWin_ne (inWin_wpos ha hb hc hd) (Ne.symm hk))
    obtain ⟨w0, w1, w2, w3, w4, w5, w6⟩ := hw a b c d ha hb hc hd
    refine ⟨(k9 0 (by omega)).trans ((k8 0 (by omega) (by omega) a b c d ha hb hc hd).trans w0),
      (k9 1 (by omega)).trans ((k8 1 (by omega) (by omega) a b c d ha hb hc hd).trans w1),
      (k9 2 (by omega)).trans ((k8 2 (by omega) (by omega) a b c d ha hb hc hd).trans w2),
      (k9 3 (by omega)).trans ((k8 3 (by omega) (by omega) a b c d ha hb hc hd).trans w3),
      (k9 4 (by omega)).trans ((k8 4 (by omega) (by omega) a b c d ha hb hc hd).trans w4),
      (k9 5 (by omega)).trans ((k8 5 (by omega) (by omega) a b c d ha hb hc hd).trans w5),
      (k9 6 (by omega)).trans ((k8 6 (by omega) (by omega) a b c d ha hb hc hd).trans w6),
      (k9 7 (by omega)).trans ((ag8.wbit (inWin_ne (inWin_wpos ha hb hc hd) (by omega))).trans
        (e7 a b c d ha hb hc hd)),
      (k9 8 (by omega)).trans (e8 a b c d ha hb hc hd), e9 a b c d ha hb hc hd⟩

end Tiling.Rect2
