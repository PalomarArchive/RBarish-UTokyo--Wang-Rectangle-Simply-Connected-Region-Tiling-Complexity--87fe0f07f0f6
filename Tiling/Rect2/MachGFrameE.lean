module

public import Tiling.Rect2.MachGFrame
import Lean.Elab.Tactic.Omega

/-!
# The window of the frame is exact

After its fixed point, the window of the frame holds exactly the virtual cells of the component,
the virtual points of the two walks and the virtual codes of their labels, in the frame given by
the direction of the step of the first walk at the chosen time (`wF_exact`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-- **The frame on words.** The frame formula holds exactly for the direction of the step of the
first walk at the chosen time. -/
theorem frame_iff {m s : Nat} {w : Word} {L : Nat} (hL : 2 ≤ L) {C : Cell → Prop} {c₀ : Cell}
    (hbd : ∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) (ho : Topo.BoundaryPoint C c₀)
    (h2 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit w L 2 a b c d ↔ TWk m s C c₀ a b c d))
    (h3 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
      (WBit w L 3 a b c d ↔ TN m s true C c₀ L a b c d))
    (h4 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
      (WBit w L 4 a b c d ↔ TE m s true C c₀ L a b c d))
    {t : Nat} (ht : IsChosenT m s true C c₀ L t) {fd : Nat} (hfd : fd < 4) :
    (∃ t', t' < L ∧ ¬ WBit w L 3 0 t' 0 0 ∧ ¬ WBit w L 4 0 t' 0 0 ∧ MoveG 2 w L fd t') ↔
      fd = stepDir (bwalk C c₀ t) (bwalk C c₀ (t + 1)) := by
  constructor
  · rintro ⟨t', ht', hn, he, ⟨_, px, hpx, py, hpy, qx, hqx, qy, hqy, b1, b2, hdir⟩⟩
    rw [h3 0 t' 0 0 (by omega) (by omega) (by omega) (by omega)] at hn
    rw [h4 0 t' 0 0 (by omega) (by omega) (by omega) (by omega)] at he
    have hc := (chosen_iff ht').mpr ⟨hn, he⟩
    rw [← ht.unique hc] at b1 b2
    have e1 := (twk_walk h2 (by have := ht.1.1; omega) (by omega) (by omega)).mp b1
    have e2 := (twk_walk h2 (by have := ht.1.1; omega) (by omega) (by omega)).mp b2
    have hdp := (dirW_iff hfd px py qx qy).mp hdir
    rw [← e1, ← e2] at hdp
    exact (stepDir_eq hdp).symm
  · rintro rfl
    have htL := ht.1.1
    obtain ⟨hn, he⟩ := (chosen_iff htL).mp ht
    refine ⟨t, htL, by rw [h3 0 t 0 0 (by omega) (by omega) (by omega) (by omega)]; exact hn,
      by rw [h4 0 t 0 0 (by omega) (by omega) (by omega) (by omega)]; exact he, ?_⟩
    obtain ⟨x₁, y₁, e₁, _, hx₁, _, hy₁⟩ := bwalk_coords_of hbd ho t
    obtain ⟨x₂, y₂, e₂, _, hx₂, _, hy₂⟩ := bwalk_coords_of hbd ho (t + 1)
    have key : ∀ d, DirP d (bwalk C c₀ t) (bwalk C c₀ (t + 1)) → DirW d x₁ y₁ x₂ y₂ :=
      fun d h => by rw [e₁, e₂] at h; exact (dirW_iff h.lt _ _ _ _).mpr h
    exact ⟨by omega, x₁, by omega, y₁, by omega, x₂, by omega, y₂, by omega,
      (twk_walk h2 (by omega) hx₁ hy₁).mpr e₁, (twk_walk h2 (by omega) hx₂ hy₂).mpr e₂,
      key _ (dirP_stepDir ho t)⟩

/-- The direction of a step is below `4`. -/
theorem stepDir_lt (p q : Cell) : stepDir p q < 4 := by
  unfold stepDir; split <;> (try split) <;> (try split) <;> omega

/-- **The window of the frame after its fixed point.** -/
theorem wF_exact {K kF : Nat} (hK : kF < K) (hkF : 6 ≤ kF) {m n r s : Nat} {v : Word} {L : Nat}
    (hL : 2 ≤ L) (hmsL : m + s ≤ L)
    (hrnL : r + n ≤ L) (hlen : v.length = L + K * quads L)
    (hz : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit v L kF a b c d)
    {C : Cell → Prop} (hbd : ∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) {c₀ o : Cell}
    (ho : Topo.BoundaryPoint C c₀) (ho' : Topo.BoundaryPoint C o)
    (h1 : ∀ x y : Nat, x ≤ L → y ≤ L → (WBit v L 1 0 x y 0 ↔ C ((x : Int), (y : Int))))
    (h2 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit v L 2 a b c d ↔ TWk m s C c₀ a b c d))
    (h3 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
      (WBit v L 3 a b c d ↔ TN m s true C c₀ L a b c d))
    (h4 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
      (WBit v L 4 a b c d ↔ TE m s true C c₀ L a b c d))
    (h5 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit v L 5 a b c d ↔ TWk r n C o a b c d))
    {t : Nat} (ht : IsChosenT m s true C c₀ L t) :
    Agree (InWin L kF) v (winFix K kF (fBody m n r s) v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (winFix K kF (fBody m n r s) v) L kF a b c d ↔ TF m n r s C c₀ o t L a b c d) := by
  refine winFix_exact_nr hK (fBody m n r s) hlen hz (TF m n r s C c₀ o t L) ?_
  intro w hag a b c d ha hb hc hd
  have h1w : ∀ x y : Nat, x ≤ L → y ≤ L → (WBit w L 1 0 x y 0 ↔ C ((x : Int), (y : Int))) :=
    fun x y hx hy => by
      rw [hag.wbit (not_inWin_lt (by omega) hx hy (Nat.zero_le _) (by omega))]
      exact h1 x y hx hy
  have h2w := win_of_agree (by omega) hag h2
  have h3w := win_of_agree (by omega) hag h3
  have h4w := win_of_agree (by omega) hag h4
  have h5w := win_of_agree (by omega) hag h5
  rw [eval_fBody]
  unfold FRuleW TF
  have hfr := fun fd (hfd : fd < 4) => frame_iff hL hbd ho h2w h3w h4w ht hfd
  have co := fun i => bwalk_coords_of hbd ho i
  have co' := fun i => bwalk_coords_of hbd ho' i
  constructor
  · rintro ⟨fd, hfd, hf, hcase⟩
    rw [hfr fd hfd] at hf
    subst hf
    rcases hcase with ⟨rfl, rfl, x, hx, y, hy, hb', hm'⟩ | ⟨rfl, x, hx, y, hy, hb', hm'⟩ |
      ⟨rfl, x, hx, y, hy, hb', hm'⟩ | ⟨rfl, e, he, hb', hm'⟩ | ⟨rfl, e, he, hb', hm'⟩
    · exact Or.inl ⟨rfl, rfl, x, y, (h1w x y (by omega) (by omega)).mp hb', hm'⟩
    · exact Or.inr (Or.inl ⟨rfl, x, y, (twk_walk h2w hb (by omega) (by omega)).mp hb', hm'⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, x, y, (twk_walk h5w hb (by omega) (by omega)).mp hb',
        hm'⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, e,
        (twk_code hL h2w hb hc (by omega)).mp hb', hm'⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, e,
        (twk_code hL h5w hb hc (by omega)).mp hb', hm'⟩)))
  · intro hT
    refine ⟨_, stepDir_lt _ _, (hfr _ (stepDir_lt _ _)).mpr rfl, ?_⟩
    rcases hT with ⟨rfl, rfl, x, y, hC, hm'⟩ | ⟨rfl, x, y, e, hm'⟩ | ⟨rfl, x, y, e, hm'⟩ |
      ⟨rfl, e, hcode, hm'⟩ | ⟨rfl, e, hcode, hm'⟩
    · have := hbd _ hC
      dsimp only at this
      exact Or.inl ⟨rfl, rfl, x, by omega, y, by omega, (h1w x y (by omega) (by omega)).mpr hC, hm'⟩
    · obtain ⟨x', y', e', _, hx', _, hy'⟩ := co b
      rw [e'] at e
      have ex : x = x' := by have := congrArg Prod.fst e; dsimp only at this; omega
      have ey : y = y' := by have := congrArg Prod.snd e; dsimp only at this; omega
      subst ex ey
      exact Or.inr (Or.inl ⟨rfl, x, by omega, y, by omega,
        (twk_walk h2w hb (by omega) (by omega)).mpr e', hm'⟩)
    · obtain ⟨x', y', e', _, hx', _, hy'⟩ := co' b
      rw [e'] at e
      have ex : x = x' := by have := congrArg Prod.fst e; dsimp only at this; omega
      have ey : y = y' := by have := congrArg Prod.snd e; dsimp only at this; omega
      subst ex ey
      exact Or.inr (Or.inr (Or.inl ⟨rfl, x, by omega, y, by omega,
        (twk_walk h5w hb (by omega) (by omega)).mpr e', hm'⟩))
    · have := (codeAt_bound hcode).2.1
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, e, by omega,
        (twk_code hL h2w hb hc (by omega)).mpr hcode, hm'⟩)))
    · have := (codeAt_bound hcode).2.1
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, e, by omega,
        (twk_code hL h5w hb hc (by omega)).mpr hcode, hm'⟩)))

end Tiling.Rect2
