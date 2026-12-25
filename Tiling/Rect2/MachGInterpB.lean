module

public import Tiling.Rect2.MachGInterp
import Lean.Elab.Tactic.Omega

/-!
# The front relations satisfy the hypotheses of the analysis of the copy of the frame

Reading lemmas for the relations `FRof` of the first ten windows, and `front_copyH`: for the
frame `fd` of the round, the relations satisfy `CopyH` with the virtual tiles of the frame, the
codes `vk` of the second walk in the frame, the chosen point `(xt, yt)` in the frame, the start
abscissa `X` and the low exponent `e₀`, and the chosen edge has a virtual cell below it and none
above it.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

variable {m n r s : Nat} {C : Cell → Prop} {c₀ o : Cell} {t L : Nat}

theorem frof_r6_0 {x y : Nat} : (FRof m n r s C c₀ o t L).r6 0 x y 0 ↔
    x ≤ L ∧ y ≤ L ∧ ∃ x₀ y₀ : Nat, C ((x₀ : Int), (y₀ : Int)) ∧
      CellMap (frameD C c₀ t) L x₀ y₀ x y := by
  show Bnd L (TF m n r s C c₀ o t L) 0 x y 0 ↔ _
  unfold Bnd
  rw [tf_tag0]
  constructor
  · rintro ⟨_, hx, hy, _, _, h⟩; exact ⟨hx, hy, h⟩
  · rintro ⟨hx, hy, h⟩; exact ⟨by omega, hx, hy, by omega, rfl, h⟩

theorem frof_r6_2 {t' x y : Nat} : (FRof m n r s C c₀ o t L).r6 2 t' x y ↔
    2 ≤ L ∧ t' ≤ L ∧ x ≤ L ∧ y ≤ L ∧ ∃ x' y' : Nat, bwalk C o t' = ((x' : Int), (y' : Int)) ∧
      PtMap (frameD C c₀ t) L x' y' x y := by
  show Bnd L (TF m n r s C c₀ o t L) 2 t' x y ↔ _
  unfold Bnd
  rw [tf_tag2]
  rfl

theorem frof_r6_3 {t' j c : Nat} : (FRof m n r s C c₀ o t L).r6 3 t' j c ↔
    3 ≤ L ∧ t' ≤ L ∧ j ≤ L ∧ c ≤ L ∧ vcodes (blab m s C c₀) (frameD C c₀ t) t' j = some c := by
  show Bnd L (TF m n r s C c₀ o t L) 3 t' j c ↔ _
  unfold Bnd
  rw [tf_tag3]
  rfl

theorem frof_r6_4 {t' j c : Nat} : (FRof m n r s C c₀ o t L).r6 4 t' j c ↔
    4 ≤ L ∧ t' ≤ L ∧ j ≤ L ∧ c ≤ L ∧ vcodes (blab r n C o) (frameD C c₀ t) t' j = some c := by
  show Bnd L (TF m n r s C c₀ o t L) 4 t' j c ↔ _
  unfold Bnd
  rw [tf_tag4]
  rfl

theorem frof_r2_1 {t' e : Nat} : (FRof m n r s C c₀ o t L).r2 1 t' e 0 ↔
    1 ≤ L ∧ t' ≤ L ∧ e ≤ L ∧ (blab m s C c₀ t').len = e := by
  show Bnd L (TWk m s C c₀) 1 t' e 0 ↔ _
  unfold Bnd TWk
  constructor
  · rintro ⟨h1, h2, h3, _, ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨h, _⟩⟩
    · omega
    · exact ⟨h1, h2, h3, h⟩
    · omega
  · rintro ⟨h1, h2, h3, h⟩; exact ⟨h1, h2, h3, by omega, Or.inr (Or.inl ⟨rfl, rfl, h⟩)⟩

theorem frof_r9_0 {a : Nat} : (FRof m n r s C c₀ o t L).r9 0 a 0 0 ↔
    a ≤ L ∧ a = timeE C c₀ t := by
  show Bnd L (ConstT C c₀ t (TF m n r s C c₀ o t L) L) 0 a 0 0 ↔ _
  unfold Bnd ConstT
  constructor
  · rintro ⟨_, ha, _, _, ⟨_, _, _, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩
    · exact ⟨ha, h⟩
    · omega
    · omega
    · omega
  · rintro ⟨ha, h⟩; exact ⟨by omega, ha, by omega, by omega, Or.inl ⟨rfl, rfl, rfl, h⟩⟩

theorem frof_r9_1 {a b : Nat} : (FRof m n r s C c₀ o t L).r9 1 a b 0 ↔
    1 ≤ L ∧ timeE C c₀ t ≤ L ∧ a ≤ L ∧ b ≤ L ∧ ∃ x y : Nat,
      bwalk C c₀ (timeE C c₀ t) = ((x : Int), (y : Int)) ∧ PtMap (frameD C c₀ t) L x y a b := by
  show Bnd L (ConstT C c₀ t (TF m n r s C c₀ o t L) L) 1 a b 0 ↔ _
  unfold Bnd ConstT
  constructor
  · rintro ⟨_, ha, hb, _, ⟨h, _⟩ | ⟨_, _, h1, h2, h3, h4, h⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩
    · omega
    · exact ⟨h1, h2, h3, h4, tf_tag1.mp h⟩
    · omega
    · omega
  · rintro ⟨h1, h2, h3, h4, h⟩
    exact ⟨by omega, h3, h4, by omega, Or.inr (Or.inl ⟨rfl, rfl, h1, h2, h3, h4, tf_tag1.mpr h⟩)⟩

theorem frof_r9_2 {a : Nat} : (FRof m n r s C c₀ o t L).r9 2 a 0 0 ↔
    2 ≤ L ∧ a ≤ L ∧ ∃ y, y < L + 1 ∧ ∃ x' y' : Nat, bwalk C o 0 = ((x' : Int), (y' : Int)) ∧
      PtMap (frameD C c₀ t) L x' y' a y := by
  show Bnd L (ConstT C c₀ t (TF m n r s C c₀ o t L) L) 2 a 0 0 ↔ _
  unfold Bnd ConstT
  constructor
  · rintro ⟨h2, ha, _, _, ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, y, hy, _, _, _, _, h⟩ | ⟨h, _⟩⟩
    · omega
    · omega
    · exact ⟨h2, ha, y, hy, tf_tag2.mp h⟩
    · omega
  · rintro ⟨h2, ha, y, hy, h⟩
    exact ⟨h2, ha, by omega, by omega, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, y, hy,
      by omega, by omega, ha, by omega, tf_tag2.mpr h⟩))⟩

/-- The virtual codes of the first walk are not the code `mm` of the virtual first group. -/
theorem vcodes_ne {m s : Nat} {lab : Nat → FP m s} {fd mm t j c : Nat}
    (hpar : ((fd = 0 ∨ fd = 2) ∧ mm = m) ∨ ((fd = 1 ∨ fd = 3) ∧ mm = s))
    (h : vcodes lab fd t j = some c) : c ≠ mm := by
  unfold vcodes at h
  cases he : codeAt (lab t) j with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he, Option.map_some, Option.some.injEq] at h
    have hb := codeAt_bound he
    subst h
    unfold cmap
    rcases hpar with ⟨hfd | hfd, rfl⟩ | ⟨hfd | hfd, rfl⟩ <;> subst hfd <;> simp <;>
      (try split) <;> omega

/-- **The front relations satisfy the hypotheses of the copy of the frame.** -/
theorem front_copyH (hg : IsGenPair m n r s)
    (hbd : ∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) (ho : Topo.BoundaryPoint C c₀)
    (ht : IsChosenT m s true C c₀ L t) {xs ys : Nat}
    (exy : bwalk C c₀ t = ((xs : Int), (ys : Int))) (hL : 4 ≤ L)
    (hbig : 2 * (m + n + r + s) ≤ L) {mm nn rr ss : Nat}
    (hpar : ((frameD C c₀ t = 0 ∨ frameD C c₀ t = 2) ∧ mm = m ∧ nn = n ∧ rr = r ∧ ss = s) ∨
      ((frameD C c₀ t = 1 ∨ frameD C c₀ t = 3) ∧ mm = s ∧ nn = r ∧ rr = n ∧ ss = m)) :
    ∃ xt X e₀, CopyH mm nn rr ss (FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L)
        (vcodes (blab r n C ((xs : Int), (ys : Int))) (frameD C c₀ t))
        (ptY (frameD C c₀ t) L xs ys) L xt X e₀ ∧
      (FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L).r6 0 xt
        (ptY (frameD C c₀ t) L xs ys - 1) 0 ∧
      ¬ (FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L).r6 0 xt
        (ptY (frameD C c₀ t) L xs ys) 0 ∧
      1 ≤ ptY (frameD C c₀ t) L xs ys := by
  obtain ⟨hm, hn, hr, hs, hmr, hns⟩ := hg
  have htL := ht.1.1
  obtain ⟨xs', ys', e1, hx1, hx2, hy1, hy2⟩ := bwalk_coords_of hbd ho t
  rw [exy] at e1
  obtain ⟨rfl, rfl⟩ := natCell_inj e1
  have htE := timeE_le C c₀ t
  obtain ⟨xE, yE, eE, hxE1, hxE2, hyE1, hyE2⟩ := bwalk_coords_of hbd ho (timeE C c₀ t)
  obtain ⟨hpy, hpy1, hin, hout⟩ := frame_edge hbd ho exy eE ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
  have hfd : frameD C c₀ t < 4 := stepDir_lt _ _
  have hoB : Topo.BoundaryPoint C ((xs : Int), (ys : Int)) := by
    rw [← exy]; exact (bwalk_bEdge ho t).1
  have hpar' : ((frameD C c₀ t = 0 ∨ frameD C c₀ t = 2) ∧ mm = m) ∨
      ((frameD C c₀ t = 1 ∨ frameD C c₀ t = 3) ∧ mm = s) := by
    rcases hpar with ⟨h, h1, _⟩ | ⟨h, h1, _⟩
    · exact Or.inl ⟨h, h1⟩
    · exact Or.inr ⟨h, h1⟩
  have hsz : 1 ≤ mm ∧ 1 ≤ nn ∧ 1 ≤ rr ∧ 1 ≤ ss ∧ mm ≤ L ∧ Nat.Coprime mm rr ∧
      Nat.Coprime nn ss := by
    rcases hpar with ⟨_, rfl, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl, rfl⟩
    · exact ⟨by omega, by omega, by omega, by omega, by omega, hmr, hns⟩
    · exact ⟨by omega, by omega, by omega, by omega, by omega, Nat.Coprime.symm hns,
        Nat.Coprime.symm hmr⟩
  -- the low exponent
  have hgl : (blab m s C c₀ (timeE C c₀ t)).len ≤ L := by
    have := len_blab_le (m := m) (s := s) C c₀ (timeE C c₀ t); omega
  have hlo : ∃ e₀ ℓ₀, e₀ < mm ∧ ℓ₀ ≤ L ∧
      ((1 ≤ (blab m s C c₀ (timeE C c₀ t)).len ∧
        vcodes (blab m s C c₀) (frameD C c₀ t) (timeE C c₀ t)
          ((blab m s C c₀ (timeE C c₀ t)).len - 1) = some e₀ ∧ e₀ < mm ∧
        ℓ₀ + 1 = (blab m s C c₀ (timeE C c₀ t)).len) ∨
       (e₀ = 0 ∧ ℓ₀ = (blab m s C c₀ (timeE C c₀ t)).len ∧
        ((blab m s C c₀ (timeE C c₀ t)).len = 0 ∨
          ∃ c, vcodes (blab m s C c₀) (frameD C c₀ t) (timeE C c₀ t)
            ((blab m s C c₀ (timeE C c₀ t)).len - 1) = some c ∧ mm < c))) := by
    by_cases h0 : (blab m s C c₀ (timeE C c₀ t)).len = 0
    · exact ⟨0, 0, by omega, by omega, Or.inr ⟨rfl, by omega, Or.inl h0⟩⟩
    · obtain ⟨c, hc⟩ := (vcodes_some_iff (blab m s C c₀) (frameD C c₀ t) (timeE C c₀ t)
        ((blab m s C c₀ (timeE C c₀ t)).len - 1)).mpr (by omega)
      have hne := vcodes_ne hpar' hc
      by_cases hlt : c < mm
      · exact ⟨c, (blab m s C c₀ (timeE C c₀ t)).len - 1, hlt, by omega,
          Or.inl ⟨by omega, hc, hlt, by omega⟩⟩
      · exact ⟨0, (blab m s C c₀ (timeE C c₀ t)).len, by omega, hgl,
          Or.inr ⟨rfl, rfl, Or.inr ⟨c, hc, by omega⟩⟩⟩
  obtain ⟨e₀, ℓ₀, he₀, hℓ₀, hcase⟩ := hlo
  have hcb : ∀ c, vcodes (blab m s C c₀) (frameD C c₀ t) (timeE C c₀ t)
      ((blab m s C c₀ (timeE C c₀ t)).len - 1) = some c → c ≤ L := fun c h => by
    have := vcodes_le _ _ _ _ c h; omega
  refine ⟨ptX (frameD C c₀ t) xE yE, ptX (frameD C c₀ t) xs ys, e₀, ⟨hsz.1, hsz.2.1,
    hsz.2.2.1, hsz.2.2.2.1, hsz.2.2.2.2.2.1, hsz.2.2.2.2.2.2, ?_, ?_, ?_, ?_, ?_, ptX_le hxE2 hyE2,
    ptY_le hx1 hx2 hy1 hy2, ptX_le hx2 hy2, he₀, by omega, ?_, ?_, ?_⟩, ?_, ?_, by omega⟩
  · -- virtual cells
    intro x y h
    obtain ⟨_, _, x₀, y₀, hc, hm'⟩ := frof_r6_0.mp h
    have := hbd _ hc
    dsimp only at this
    unfold CellMap at hm'
    omega
  · -- one point at a time
    intro t' x y x' y' h h'
    obtain ⟨_, ht', _, _, a, b, ea, hpm⟩ := frof_r6_2.mp h
    obtain ⟨_, _, _, _, a', b', ea', hpm'⟩ := frof_r6_2.mp h'
    rw [ea] at ea'
    obtain ⟨rfl, rfl⟩ := natCell_inj ea'
    obtain ⟨a₁, b₁, e₁, ha1, ha2, hb1, hb2⟩ := bwalk_coords_of hbd hoB t'
    rw [ea] at e₁
    obtain ⟨rfl, rfl⟩ := natCell_inj e₁
    obtain ⟨rfl, rfl⟩ := (ptMap_iff hfd (by omega) (by omega)).mp hpm
    obtain ⟨rfl, rfl⟩ := (ptMap_iff hfd (by omega) (by omega)).mp hpm'
    exact ⟨rfl, rfl⟩
  · -- codes of the second walk
    intro t' j c
    rw [frof_r6_4]
    exact ⟨fun h => h.2, fun h => ⟨hL, h⟩⟩
  · -- the chosen point
    intro a b
    rw [frof_r9_1]
    constructor
    · rintro ⟨_, _, _, _, x, y, ex, hpm⟩
      rw [eE] at ex
      obtain ⟨rfl, rfl⟩ := natCell_inj ex
      obtain ⟨h1, h2⟩ := (ptMap_iff hfd (by omega) (by omega)).mp hpm
      exact ⟨h1, h2.trans hpy⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨by omega, by omega, ptX_le hxE2 hyE2, ptY_le hx1 hx2 hy1 hy2, xE, yE, eE,
        (ptMap_iff hfd (by omega) (by omega)).mpr ⟨rfl, hpy.symm⟩⟩
  · -- the start abscissa
    intro a
    rw [frof_r9_2]
    constructor
    · rintro ⟨_, _, y, _, x', y', ex, hpm⟩
      obtain ⟨rfl, rfl⟩ := natCell_inj ex
      exact ((ptMap_iff hfd (by omega) (by omega)).mp hpm).1
    · rintro rfl
      exact ⟨by omega, ptX_le hx2 hy2, ptY (frameD C c₀ t) L xs ys,
        by have := ptY_le (d := frameD C c₀ t) hx1 hx2 hy1 hy2; omega, xs, ys, rfl,
        (ptMap_iff hfd (by omega) (by omega)).mpr ⟨rfl, rfl⟩⟩
  · -- the low element exists
    refine ⟨ℓ₀, hℓ₀, Or.inl ⟨rfl, rfl, timeE C c₀ t, by omega, frof_r9_0.mpr ⟨by omega, rfl⟩,
      (blab m s C c₀ (timeE C c₀ t)).len, by omega, frof_r2_1.mpr ⟨by omega, by omega, hgl, rfl⟩,
      ?_⟩⟩
    rcases hcase with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3 | ⟨c, hc, hc'⟩⟩
    · exact Or.inl ⟨h1, frof_r6_3.mpr ⟨by omega, by omega, by omega, hcb _ h2, h2⟩, h3, h4⟩
    · exact Or.inr ⟨h1, h2, Or.inl h3⟩
    · exact Or.inr ⟨h1, h2, Or.inr ⟨c, by have := hcb c hc; omega,
        frof_r6_3.mpr ⟨by omega, by omega, by omega, hcb c hc, hc⟩, hc'⟩⟩
  · -- the low element is unique
    intro e ℓ hl
    rcases hl with ⟨_, _, tE', _, h9, gl', _, h2, hc⟩ | ⟨h, _⟩
    · obtain ⟨_, rfl⟩ := frof_r9_0.mp h9
      obtain ⟨_, _, _, rfl⟩ := frof_r2_1.mp h2
      rcases hc with ⟨h1, h6, h7, _⟩ | ⟨rfl, _, h0 | ⟨c, _, h6, h7⟩⟩
      · have h6' := (frof_r6_3.mp h6).2.2.2.2
        rcases hcase with ⟨_, h2', _⟩ | ⟨_, _, h3 | ⟨c, hc, hc'⟩⟩
        · rw [h6'] at h2'; exact (Option.some.inj h2')
        · omega
        · rw [h6'] at hc; cases hc; omega
      · rcases hcase with ⟨h1', _⟩ | ⟨h1', _⟩
        · omega
        · exact h1'.symm
      · have h6' := (frof_r6_3.mp h6).2.2.2.2
        rcases hcase with ⟨_, h2', h3', _⟩ | ⟨h1', _⟩
        · rw [h6'] at h2'; cases h2'; omega
        · exact h1'.symm
    · omega
  · -- bounds of the codes of the second walk
    intro t' j c ht' h
    have h1 := (vcodes_some_iff _ _ t' j).mp ⟨c, h⟩
    have h2 := len_blab_le (m := r) (s := n) C ((xs : Int), (ys : Int)) t'
    have h3 := vcodes_le _ _ _ _ c h
    exact ⟨by omega, by omega⟩
  · -- the cell below the chosen edge
    have h1 := ptX_le (d := frameD C c₀ t) hxE2 hyE2
    have h2 := ptY_le (d := frameD C c₀ t) hx1 hx2 hy1 hy2
    rw [hpy] at hin
    exact frof_r6_0.mpr ⟨h1, by omega, hin⟩
  · -- the cell above the chosen edge
    intro h
    rw [hpy] at hout
    exact hout (frof_r6_0.mp h).2.2

end Tiling.Rect2
