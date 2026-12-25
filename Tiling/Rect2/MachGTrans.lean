module

public import Tiling.Rect2.MachGInterpB
import Lean.Elab.Tactic.Omega

/-!
# Back from the frame: the removed cells of a round

The virtual cells of the frame `fd` are the images of the cells of the component under the map
whose inverse is `psiC fd L` (the identity, the reflection `y ↦ L - y`, the exchange of the
coordinates, or both), and the cells removed by a round are the preimages of the removed virtual
cells of the copy of the frame (`roundT_iff`). Reflections, exchanges and vertical translations
keep the properties of removed sets (`remOK_rf`, `remOK_tr`, `remOK_translate`), so the removed
cells of a round that does not reject lie in the component, have a tiling, are nonempty and
connected, and have a cell next to a cell outside the component (`round_remOK`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

theorem remOK_congr {sz : List (Nat × Nat)} {C C' X X' : Cell → Prop} (h : RemOK sz C X)
    (hC : ∀ c, C c ↔ C' c) (hX : ∀ c, X c ↔ X' c) : RemOK sz C' X' := by
  have e1 : C = C' := funext fun c => propext (hC c)
  have e2 : X = X' := funext fun c => propext (hX c)
  subst e1 e2
  exact h

theorem remOK_translate {sz : List (Nat × Nat)} {C X : Cell → Prop} (T : Int)
    (h : RemOK sz (translate C 0 T) (translate X 0 T)) : RemOK sz C X := by
  obtain ⟨h1, h2, ⟨c, hc⟩, h4, c₁, c₂, h5, h6, h7⟩ := h
  have back : ∀ (S : Cell → Prop) (d : Cell), translate S 0 T (d.1, d.2 + T) ↔ S d := by
    intro S d
    unfold translate
    rw [show ((d.1, d.2 + T).1 - 0, (d.1, d.2 + T).2 - T) = d from
      Prod.ext (by dsimp only; omega) (by dsimp only; omega)]
  refine ⟨fun d hd => (back C d).mp (h1 _ ((back X d).mpr hd)),
    (tileable_translate 0 T).mp h2, ⟨_, hc⟩, ?_, ⟨_, _, h5, h6, ?_⟩⟩
  · have hc' := connected_translate 0 (-T) h4
    refine Topo.connected_congr (fun d => ?_) hc'
    unfold translate
    rw [show (((d.1 - 0, d.2 - -T).1 - 0, (d.1 - 0, d.2 - -T).2 - T) : Cell) = d from
      Prod.ext (by dsimp only; omega) (by dsimp only; omega)]
  · unfold Adjacent at h7 ⊢; dsimp only; omega

/-- The inverse of the map of cells of the frame `fd`. -/
def psiC (fd L : Nat) (c : Cell) : Cell :=
  if fd = 2 then c else if fd = 0 then (c.1, (L : Int) - c.2)
  else if fd = 1 then (c.2, c.1) else ((L : Int) - c.2, c.1)

theorem psiC_zero (L : Nat) (c : Cell) : psiC 0 L c = (c.1, (L : Int) - c.2) := rfl
theorem psiC_one (L : Nat) (c : Cell) : psiC 1 L c = (c.2, c.1) := rfl
theorem psiC_two (L : Nat) (c : Cell) : psiC 2 L c = c := rfl
theorem psiC_three (L : Nat) (c : Cell) : psiC 3 L c = ((L : Int) - c.2, c.1) := rfl

theorem cellMap_psi {fd L x₀ y₀ x y : Nat} (hd : fd < 4) :
    CellMap fd L x₀ y₀ x y ↔ psiC fd L ((x : Int), (y : Int)) = ((x₀ : Int), (y₀ : Int)) := by
  have : fd = 0 ∨ fd = 1 ∨ fd = 2 ∨ fd = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · rw [psiC_zero]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h1, h2⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · omega
      · exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
      · omega
      · omega
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
  · rw [psiC_one]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1, h2⟩ | ⟨h, _⟩)
      · omega
      · omega
      · exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
      · omega
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))
  · rw [psiC_two]
    constructor
    · rintro (⟨_, h1, h2⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
      · omega
      · omega
      · omega
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      exact Or.inl ⟨rfl, by omega, by omega⟩
  · rw [psiC_three]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1, h2⟩)
      · omega
      · omega
      · omega
      · exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩))

theorem psiC_inj {fd L : Nat} {c c' : Cell} (h : psiC fd L c = psiC fd L c') : c = c' := by
  unfold psiC at h
  split at h
  · exact h
  · split at h
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      exact Prod.ext h1 (by omega)
    · split at h
      · have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp only at h1 h2
        exact Prod.ext h2 h1
      · have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp only at h1 h2
        exact Prod.ext h2 (by omega)

/-- **Back from the frame.** A removed set in the frame `fd` gives a removed set of the
original cells. -/
theorem remOK_of_frame {m n r s fd L : Nat} {C X : Cell → Prop} (hd : fd < 4)
    (h02 : (fd = 0 ∨ fd = 2) → RemOK (genSizes m n r s) (fun c => C (psiC fd L c))
      (fun c => X (psiC fd L c)))
    (h13 : (fd = 1 ∨ fd = 3) → RemOK (genSizes s r n m) (fun c => C (psiC fd L c))
      (fun c => X (psiC fd L c))) :
    RemOK (genSizes m n r s) C X := by
  have hT : ∀ (S : Cell → Prop) (c : Cell),
      translate (rfD S) 0 ((L : Int) + 1) c ↔ S (psiC 0 L c) := by
    intro S c
    unfold translate rfD
    rw [psiC_zero]
    rw [show ((((c.1 - 0, c.2 - ((L : Int) + 1)) : Cell).1,
      -((c.1 - 0, c.2 - ((L : Int) + 1)) : Cell).2 - 1) : Cell) = (c.1, (L : Int) - c.2) from
      Prod.ext (by dsimp only; omega) (by dsimp only; omega)]
  have hT3 : ∀ (S : Cell → Prop) (c : Cell),
      translate (rfD (trD S)) 0 ((L : Int) + 1) c ↔ S (psiC 3 L c) := by
    intro S c
    unfold translate rfD trD
    rw [psiC_three]
    rw [show (((((c.1 - 0, c.2 - ((L : Int) + 1)) : Cell).1,
      -((c.1 - 0, c.2 - ((L : Int) + 1)) : Cell).2 - 1) : Cell).2,
      (((c.1 - 0, c.2 - ((L : Int) + 1)) : Cell).1,
      -((c.1 - 0, c.2 - ((L : Int) + 1)) : Cell).2 - 1).1) = ((L : Int) - c.2, c.1) from
      Prod.ext (by dsimp only; omega) (by dsimp only; omega)]
  have : fd = 0 ∨ fd = 1 ∨ fd = 2 ∨ fd = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact remOK_rf (remOK_translate ((L : Int) + 1)
      (remOK_congr (h02 (Or.inl rfl)) (fun c => (hT C c).symm) (fun c => (hT X c).symm)))
  · exact remOK_tr (remOK_congr (h13 (Or.inl rfl)) (fun c => by rw [psiC_one]; rfl)
      (fun c => by rw [psiC_one]; rfl))
  · exact remOK_congr (h02 (Or.inr rfl)) (fun c => by rw [psiC_two]) (fun c => by rw [psiC_two])
  · exact remOK_tr (remOK_rf (remOK_translate ((L : Int) + 1)
      (remOK_congr (h13 (Or.inr rfl)) (fun c => (hT3 C c).symm) (fun c => (hT3 X c).symm))))

theorem frof_r9_3 {m n r s : Nat} {C : Cell → Prop} {c₀ o : Cell} {t L a : Nat} (hL : 3 ≤ L) :
    (FRof m n r s C c₀ o t L).r9 3 a 0 0 ↔ a ≤ L ∧ a = frameD C c₀ t := by
  show Bnd L (ConstT C c₀ t (TF m n r s C c₀ o t L) L) 3 a 0 0 ↔ _
  unfold Bnd ConstT
  constructor
  · rintro ⟨_, ha, _, _, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h⟩⟩
    · omega
    · omega
    · omega
    · exact ⟨ha, h⟩
  · rintro ⟨ha, h⟩; exact ⟨hL, ha, by omega, by omega, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, h⟩))⟩

/-- The removed cells of a round, through the copy of the frame. -/
theorem roundT_iff {m n r s : Nat} {C : Cell → Prop} {c₀ : Cell} {t xs ys L x y : Nat}
    (hL : 4 ≤ L) :
    RoundT m n r s C c₀ t xs ys L 0 x y 0 ↔ ∃ x' y', x' ≤ L ∧ y' ≤ L ∧
      CellMap (frameD C c₀ t) L x y x' y' ∧
      (((frameD C c₀ t = 0 ∨ frameD C c₀ t = 2) ∧
          RemT m n r s (FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L)
            (vcodes (blab r n C ((xs : Int), (ys : Int))) (frameD C c₀ t))
            (ptY (frameD C c₀ t) L xs ys) L 0 x' y' 0) ∨
       ((frameD C c₀ t = 1 ∨ frameD C c₀ t = 3) ∧
          RemT s r n m (FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L)
            (vcodes (blab r n C ((xs : Int), (ys : Int))) (frameD C c₀ t))
            (ptY (frameD C c₀ t) L xs ys) L 0 x' y' 0)) := by
  unfold RoundT OrigR
  constructor
  · rintro (⟨_, _, fd, _, h9, x', _, y', _, hm, hc⟩ | ⟨h, _⟩)
    · obtain ⟨_, rfl⟩ := (frof_r9_3 (by omega)).mp h9
      refine ⟨x', y', by omega, by omega, hm, ?_⟩
      rcases hc with ⟨h1, _, _, _, _, h2⟩ | ⟨h1, _, _, _, _, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    · omega
  · rintro ⟨x', y', hx, hy, hm, hc⟩
    refine Or.inl ⟨rfl, rfl, frameD C c₀ t, stepDir_lt _ _, (frof_r9_3 (by omega)).mpr
      ⟨by have := stepDir_lt (bwalk C c₀ t) (bwalk C c₀ (t + 1)); unfold frameD; omega, rfl⟩,
      x', by omega, y', by omega, hm, ?_⟩
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by omega, hx, hy, by omega, h2⟩
    · exact Or.inr ⟨h1, by omega, hx, hy, by omega, h2⟩

/-- The rejection of a round, through the copy of the frame. -/
theorem roundT_rej_iff {m n r s : Nat} {C : Cell → Prop} {c₀ : Cell} {t xs ys L : Nat}
    (hL : 4 ≤ L) :
    RoundT m n r s C c₀ t xs ys L 1 0 0 0 ↔
      (((frameD C c₀ t = 0 ∨ frameD C c₀ t = 2) ∧
          RemT m n r s (FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L)
            (vcodes (blab r n C ((xs : Int), (ys : Int))) (frameD C c₀ t))
            (ptY (frameD C c₀ t) L xs ys) L 1 0 0 0) ∨
       ((frameD C c₀ t = 1 ∨ frameD C c₀ t = 3) ∧
          RemT s r n m (FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L)
            (vcodes (blab r n C ((xs : Int), (ys : Int))) (frameD C c₀ t))
            (ptY (frameD C c₀ t) L xs ys) L 1 0 0 0)) := by
  unfold RoundT OrigR
  constructor
  · rintro (⟨h, _⟩ | ⟨_, _, _, _, fd, _, h9, hc⟩)
    · omega
    · obtain ⟨_, rfl⟩ := (frof_r9_3 (by omega)).mp h9
      rcases hc with ⟨h1, _, _, _, _, h2⟩ | ⟨h1, _, _, _, _, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
  · intro hc
    refine Or.inr ⟨rfl, rfl, rfl, rfl, frameD C c₀ t, stepDir_lt _ _, (frof_r9_3 (by omega)).mpr
      ⟨by have := stepDir_lt (bwalk C c₀ t) (bwalk C c₀ (t + 1)); unfold frameD; omega, rfl⟩, ?_⟩
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by omega, by omega, by omega, by omega, h2⟩
    · exact Or.inr ⟨h1, by omega, by omega, by omega, by omega, h2⟩

theorem psiC_bounds {fd L : Nat} (hd : fd < 4) {c : Cell}
    (h : 1 ≤ (psiC fd L c).1 ∧ (psiC fd L c).1 < L ∧ 1 ≤ (psiC fd L c).2 ∧
      (psiC fd L c).2 < L) :
    1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L := by
  have : fd = 0 ∨ fd = 1 ∨ fd = 2 ∨ fd = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · rw [psiC_zero] at h; dsimp only at h; omega
  · rw [psiC_one] at h; dsimp only at h; omega
  · rw [psiC_two] at h; omega
  · rw [psiC_three] at h; dsimp only at h; omega

/-- The cells of the frame are the images of the cells of `C`. -/
theorem vcset_iff {m n r s : Nat} {C : Cell → Prop} {c₀ o : Cell} {t L : Nat}
    (hbd : ∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) (c : Cell) :
    VCset (FRof m n r s C c₀ o t L) c ↔ C (psiC (frameD C c₀ t) L c) := by
  have hd : frameD C c₀ t < 4 := stepDir_lt _ _
  constructor
  · rintro ⟨x, y, rfl, h⟩
    obtain ⟨_, _, x₀, y₀, hC, hm⟩ := frof_r6_0.mp h
    rw [(cellMap_psi hd).mp hm]; exact hC
  · intro hC
    have hb' := hbd _ hC
    have hb := psiC_bounds hd hb'
    obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c.1 by omega)
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c.2 by omega)
    obtain ⟨x₀, hx₀⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (psiC (frameD C c₀ t) L c).1 by omega)
    obtain ⟨y₀, hy₀⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (psiC (frameD C c₀ t) L c).2 by omega)
    have ec : c = ((x : Int), (y : Int)) := Prod.ext hx hy
    have ep : psiC (frameD C c₀ t) L c = ((x₀ : Int), (y₀ : Int)) := Prod.ext hx₀ hy₀
    refine ⟨x, y, ec, frof_r6_0.mpr ⟨by omega, by omega, x₀, y₀, by rw [← ep]; exact hC,
      (cellMap_psi hd).mpr (by rw [← ec]; exact ep)⟩⟩

/-- Sets of frame cells and sets of original cells related by the cell map. -/
theorem frame_set_iff {fd L : Nat} (hd : fd < 4) {P Q : Nat → Nat → Prop}
    (hP : ∀ x y, P x y ↔ ∃ x' y', x' ≤ L ∧ y' ≤ L ∧ CellMap fd L x y x' y' ∧ Q x' y')
    (hQ : ∀ x' y', Q x' y' → x' ≤ L ∧ y' ≤ L ∧
      ∃ x₀ y₀ : Nat, x₀ ≤ L ∧ y₀ ≤ L ∧ CellMap fd L x₀ y₀ x' y')
    (c : Cell) :
    (∃ x' y' : Nat, c = ((x' : Int), (y' : Int)) ∧ Q x' y') ↔
      (∃ x y : Nat, psiC fd L c = ((x : Int), (y : Int)) ∧ x ≤ L ∧ y ≤ L ∧ P x y) := by
  constructor
  · rintro ⟨x', y', rfl, hq⟩
    obtain ⟨hx', hy', x₀, y₀, hx₀, hy₀, hm⟩ := hQ x' y' hq
    exact ⟨x₀, y₀, (cellMap_psi hd).mp hm, hx₀, hy₀, (hP x₀ y₀).mpr ⟨x', y', hx', hy', hm, hq⟩⟩
  · rintro ⟨x, y, he, _, _, hp⟩
    obtain ⟨x', y', _, _, hm, hq⟩ := (hP x y).mp hp
    exact ⟨x', y', (psiC_inj (((cellMap_psi hd).mp hm).trans he.symm)).symm, hq⟩

/-- **The removed cells of a round.** If a round does not reject, its removed cells form a
removed set of the component. -/
theorem round_remOK {m n r s : Nat} (hg : IsGenPair m n r s) {C : Cell → Prop} {c₀ : Cell}
    {t xs ys L : Nat}
    (hbd : ∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) (ho : Topo.BoundaryPoint C c₀)
    (ht : IsChosenT m s true C c₀ L t) (exy : bwalk C c₀ t = ((xs : Int), (ys : Int)))
    (hL : 4 ≤ L) (hbig : 2 * (m + n + r + s) ≤ L)
    (hnrej : ¬ RoundT m n r s C c₀ t xs ys L 1 0 0 0) :
    RemOK (genSizes m n r s) C (fun c => ∃ x y : Nat, c = ((x : Int), (y : Int)) ∧ x ≤ L ∧
      y ≤ L ∧ RoundT m n r s C c₀ t xs ys L 0 x y 0) := by
  have hd : frameD C c₀ t < 4 := stepDir_lt _ _
  have hQ : ∀ (P : Nat → Nat → Prop), (∀ x' y', P x' y' →
      VCset (FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L) ((x' : Int), (y' : Int))) →
      ∀ x' y', P x' y' → x' ≤ L ∧ y' ≤ L ∧
        ∃ x₀ y₀ : Nat, x₀ ≤ L ∧ y₀ ≤ L ∧ CellMap (frameD C c₀ t) L x₀ y₀ x' y' := by
    intro P hPV x' y' hp
    obtain ⟨x, y, e, h⟩ := hPV x' y' hp
    obtain ⟨rfl, rfl⟩ := natCell_inj e
    obtain ⟨hx, hy, x₀, y₀, hC, hm⟩ := frof_r6_0.mp h
    have := hbd _ hC
    dsimp only at this
    exact ⟨hx, hy, x₀, y₀, by omega, by omega, hm⟩
  apply remOK_of_frame hd
  · intro h02
    obtain ⟨xt, X, e₀, H, hin, hout, hyt⟩ := front_copyH hg hbd ho ht exy hL hbig
      (Or.inl ⟨h02, rfl, rfl, rfl, rfl⟩)
    have hR := copy_remOK H (by omega) hin hout hyt
      (fun h => hnrej ((roundT_rej_iff hL).mpr (Or.inl ⟨h02, h⟩)))
    refine remOK_congr hR (vcset_iff hbd) (frame_set_iff hd (fun x y => ?_)
      (hQ _ (fun x' y' hp => hR.1 _ ⟨x', y', rfl, hp⟩)))
    rw [roundT_iff hL]
    constructor
    · rintro ⟨x', y', hx, hy, hm, ⟨_, h⟩ | ⟨h13, _⟩⟩
      · exact ⟨x', y', hx, hy, hm, h⟩
      · omega
    · rintro ⟨x', y', hx, hy, hm, h⟩
      exact ⟨x', y', hx, hy, hm, Or.inl ⟨h02, h⟩⟩
  · intro h13
    obtain ⟨xt, X, e₀, H, hin, hout, hyt⟩ := front_copyH hg hbd ho ht exy hL hbig
      (Or.inr ⟨h13, rfl, rfl, rfl, rfl⟩)
    have hR := copy_remOK H (by omega) hin hout hyt
      (fun h => hnrej ((roundT_rej_iff hL).mpr (Or.inr ⟨h13, h⟩)))
    refine remOK_congr hR (vcset_iff hbd) (frame_set_iff hd (fun x y => ?_)
      (hQ _ (fun x' y' hp => hR.1 _ ⟨x', y', rfl, hp⟩)))
    rw [roundT_iff hL]
    constructor
    · rintro ⟨x', y', hx, hy, hm, ⟨h02, _⟩ | ⟨_, h⟩⟩
      · omega
      · exact ⟨x', y', hx, hy, hm, h⟩
    · rintro ⟨x', y', hx, hy, hm, h⟩
      exact ⟨x', y', hx, hy, hm, Or.inr ⟨h13, h⟩⟩

end Tiling.Rect2
