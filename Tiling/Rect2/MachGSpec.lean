module

public import Tiling.Rect2.MachGRound
import Lean.Elab.Tactic.Omega

/-!
# One round of the general case on sets

For a word with the layout whose data part shows a set `D` with a least cell `c₀`, the window
`26` of a round is the relation `RoundT` built from the meanings of the first ten windows (the
component `C` of `c₀`, the chosen time `t`, the start point `(xs, ys)` of the second walk) and
of the two copies of the search (`genWinW_exact`). On sets: the removed cells `RemSetG` and the
rejection `RejG` (`genStepW_spec`); both are empty or false if `D` has no cell.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Virtual points as functions -/

/-- The virtual abscissa of the point `(x, y)` in the frame `d`. -/
def ptX (d x y : Nat) : Nat := if d = 1 ∨ d = 3 then y else x

/-- The virtual ordinate of the point `(x, y)` in the frame `d`. -/
def ptY (d L x y : Nat) : Nat :=
  if d = 2 then y else if d = 0 then L + 1 - y else if d = 1 then x else L + 1 - x

theorem ptMap_iff {d L x y x' y' : Nat} (hd : d < 4) (hx : x ≤ L + 1) (hy : y ≤ L + 1) :
    PtMap d L x y x' y' ↔ x' = ptX d x y ∧ y' = ptY d L x y := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp [PtMap, ptX, ptY] <;> omega

theorem ptY_le {d L x y : Nat} (hx : 1 ≤ x) (hxL : x ≤ L) (hy : 1 ≤ y) (hyL : y ≤ L) :
    ptY d L x y ≤ L := by
  unfold ptY; split <;> (try split) <;> (try split) <;> omega

theorem ptX_le {d L x y : Nat} (hxL : x ≤ L) (hyL : y ≤ L) : ptX d x y ≤ L := by
  unfold ptX; split <;> omega

/-- The points of the second walk in the window of the frame. -/
theorem tf_tag2 {m n r s : Nat} {C : Cell → Prop} {c₀ o : Cell} {t L b c d : Nat} :
    TF m n r s C c₀ o t L 2 b c d ↔ ∃ x y : Nat, bwalk C o b = ((x : Int), (y : Int)) ∧
      PtMap (stepDir (bwalk C c₀ t) (bwalk C c₀ (t + 1))) L x y c d := by
  unfold TF
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · omega
    · omega
    · exact h
    · omega
    · omega
  · intro h; exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))

/-! ## The meaning of the window of the removed cells -/

/-- The relations of the first ten windows for the component `C`, the least cell `c₀`, the start
point `o` of the second walk and the chosen time `t`. -/
def FRof (m n r s : Nat) (C : Cell → Prop) (c₀ o : Cell) (t L : Nat) : FR :=
  ⟨Bnd L (TWk m s C c₀), Bnd L (TWk r n C o), Bnd L (TF m n r s C c₀ o t L),
    Bnd L (fun a b c d => a = 0 ∧ MisC (vcodes (blab r n C o) (frameD C c₀ t) b)
      (vcodes (blab r n C o) (frameD C c₀ t) c) d),
    Bnd L (fun a b c d => a = 0 ∧ MisC (vcodes (blab m s C c₀) (frameD C c₀ t) b)
      (vcodes (blab m s C c₀) (frameD C c₀ t) c) d),
    Bnd L (ConstT C c₀ t (TF m n r s C c₀ o t L) L)⟩

/-- **The meaning of the window of the removed cells** of a round. -/
def RoundT (m n r s : Nat) (C : Cell → Prop) (c₀ : Cell) (t xs ys L : Nat) : Rel4 :=
  OrigR (FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L).r9
    (Bnd L (RemT m n r s (FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L)
      (vcodes (blab r n C ((xs : Int), (ys : Int))) (frameD C c₀ t))
      (ptY (frameD C c₀ t) L xs ys) L))
    (Bnd L (RemT s r n m (FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L)
      (vcodes (blab r n C ((xs : Int), (ys : Int))) (frameD C c₀ t))
      (ptY (frameD C c₀ t) L xs ys) L)) L

/-- Reads of a window are kept by changes outside of it. -/
theorem wr_keepP {L k : Nat} {P : Nat → Prop} {u u' : Word} (hag : Agree P u u')
    (hP : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ P (wpos L k a b c d)) :
    WR u' L k = WR u L k := by
  funext a b c d
  apply propext
  unfold WR
  constructor
  · rintro ⟨ha, hb, hc, hd, h⟩
    exact ⟨ha, hb, hc, hd, (hag.wbit (hP a b c d ha hb hc hd)).mp h⟩
  · rintro ⟨ha, hb, hc, hd, h⟩
    exact ⟨ha, hb, hc, hd, (hag.wbit (hP a b c d ha hb hc hd)).mpr h⟩

theorem not_inFrontC {L k a b c d : Nat} (ha : a ≤ L) (hb : b ≤ L) (hc : c ≤ L) (hd : d ≤ L)
    (hk : 10 ≤ k) : ¬ InFrontC L (wpos L k a b c d) := by
  unfold InFrontC InFrontF InFront
  intro h
  rcases h with ((h | h | h | h | h | h) | h) | h | h | h <;>
    exact not_inWin_lt ha hb hc hd (by omega) h

theorem not_inCopy {L kb k a b c d : Nat} (ha : a ≤ L) (hb : b ≤ L) (hc : c ≤ L) (hd : d ≤ L)
    (hk : k < kb ∨ kb + 8 ≤ k) : ¬ InCopy L kb (wpos L k a b c d) := by
  rintro ⟨i, hi, h⟩
  exact not_inWin_lt ha hb hc hd (by omega) h

/-- **The window of the removed cells of a round.** -/
theorem genWinW_exact {m n r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 2 ≤ r) (hn : 2 ≤ n)
    {v : Word} {L : Nat} (hlaid : Laid 27 L v) (hL : 4 ≤ L) (hbig : 2 * (m + n + r + s) ≤ L)
    {x₀ y₀ : Nat} (hc₀ : IsLeastCell (dataCells v L) ((x₀ : Int), (y₀ : Int))) :
    ∃ t, IsChosenT m s true (comp (dataCells v L) ((x₀ : Int), (y₀ : Int)))
      ((x₀ : Int), (y₀ : Int)) L t ∧ ∃ xs ys : Nat,
      bwalk (comp (dataCells v L) ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) t =
        ((xs : Int), (ys : Int)) ∧
      WR (genWinW m n r s v) L 26 = Bnd L (RoundT m n r s
        (comp (dataCells v L) ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) t xs ys L) := by
  have hR : ReadsSet v L (dataCells v L) := readsSet_data (by rw [hlaid.1]; omega)
  have hpos : PosCells (dataCells v L) := posCells_wordCells _
  obtain ⟨t, ht, xs, ys, exy, agF, hF⟩ := frontC_exact (K := 27) (by omega) hm hs hr hn hlaid
    (by omega) hbig hR hpos hc₀
  refine ⟨t, ht, xs, ys, exy, ?_⟩
  let c₀ : Cell := ((x₀ : Int), (y₀ : Int))
  let C := comp (dataCells v L) c₀
  have hbd : ∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L := fun c hc => by
    obtain ⟨x, y, rfl, h1, h2, h3, h4⟩ := hR.bound hpos (comp_mem hc)
    dsimp only; omega
  have ho : Topo.BoundaryPoint C c₀ := isBoundaryPoint_iff.mp hc₀.bpoint
  obtain ⟨xw, yw, ew, hxw1, hxw2, hyw1, hyw2⟩ := bwalk_coords_of hbd ho t
  rw [exy] at ew
  have exs : xs = xw := by have := congrArg Prod.fst ew; dsimp only at this; omega
  have eys : ys = yw := by have := congrArg Prod.snd ew; dsimp only at this; omega
  subst exs eys
  let F := FRof m n r s C c₀ ((xs : Int), (ys : Int)) t L
  let fd := frameD C c₀ t
  have hfd : fd < 4 := stepDir_lt _ _
  let vk := vcodes (blab r n C ((xs : Int), (ys : Int))) fd
  let w10 := frontCW 27 m n r s v
  have l10 : w10.length = L + 27 * quads L := agF.1.trans hlaid.1
  have e2 : WR w10 L 2 = F.r2 := wr_eq (fun a b c d ha hb hc hd => (hF a b c d ha hb hc hd).2.2.1)
  have e5 : WR w10 L 5 = F.r5 :=
    wr_eq (fun a b c d ha hb hc hd => (hF a b c d ha hb hc hd).2.2.2.2.2.1)
  have e6 : WR w10 L 6 = F.r6 :=
    wr_eq (fun a b c d ha hb hc hd => (hF a b c d ha hb hc hd).2.2.2.2.2.2.1)
  have e7 : WR w10 L 7 = F.r7 :=
    wr_eq (fun a b c d ha hb hc hd => (hF a b c d ha hb hc hd).2.2.2.2.2.2.2.1)
  have e8 : WR w10 L 8 = F.r8 :=
    wr_eq (fun a b c d ha hb hc hd => (hF a b c d ha hb hc hd).2.2.2.2.2.2.2.2.1)
  have e9 : WR w10 L 9 = F.r9 :=
    wr_eq (fun a b c d ha hb hc hd => (hF a b c d ha hb hc hd).2.2.2.2.2.2.2.2.2)
  have hvk : ∀ t' j c, t' ≤ L → j ≤ L → c ≤ L → (WBit w10 L 6 4 t' j c ↔ vk t' j = some c) :=
    fun t' j c ht' hj hc => ((hF 4 t' j c (by omega) ht' hj hc).2.2.2.2.2.2.1).trans tf_tag4
  have hvkb : ∀ t' j c, vk t' j = some c → c ≤ L := fun t' j c h => by
    have := vcodes_le _ _ t' j c h; omega
  have hX : ptX fd xs ys ≤ L := ptX_le hxw2 hyw2
  have hyt : ptY fd L xs ys ≤ L := ptY_le hxw1 hxw2 hyw1 hyw2
  have h2 : ∀ x y, x ≤ L → y ≤ L →
      (WBit w10 L 6 2 0 x y ↔ x = ptX fd xs ys ∧ y = ptY fd L xs ys) := by
    intro x y hx hy
    rw [(hF 2 0 x y (by omega) (by omega) hx hy).2.2.2.2.2.2.1, tf_tag2]
    constructor
    · rintro ⟨x', y', e', hpm⟩
      have e'' : ((x' : Int), (y' : Int)) = ((xs : Int), (ys : Int)) := e'.symm
      have ex : x' = xs := by have := congrArg Prod.fst e''; dsimp only at this; omega
      have ey : y' = ys := by have := congrArg Prod.snd e''; dsimp only at this; omega
      subst ex ey
      exact (ptMap_iff hfd (by omega) (by omega)).mp hpm
    · intro h
      exact ⟨xs, ys, rfl, (ptMap_iff hfd (by omega) (by omega)).mpr h⟩
  have hz10 : ∀ i, i < 8 → ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
      ¬ WBit w10 L (10 + i) a b c d := fun i hi =>
    laid_zero_of_agree hlaid agF (fun a b c d ha hb hc hd => not_inFrontC ha hb hc hd (by omega))
  -- copy A
  obtain ⟨agA, exA⟩ := copy_exact (K := 27) (kb := 10) (by omega) (by omega) (mm := m) (nn := n)
    (rr := r) (ss := s) (by omega) (by omega) hL l10 hz10 F e2 e5 e6 e7 e8 e9 hvk hvkb hX hyt h2
  let w18 := copyW 27 10 m n r s w10
  have l18 : w18.length = L + 27 * quads L := agA.1.trans l10
  have kA : ∀ k, k < 10 ∨ 18 ≤ k → WR w18 L k = WR w10 L k := fun k hk =>
    wr_keepP agA (fun a b c d ha hb hc hd => not_inCopy ha hb hc hd hk)
  have hz18 : ∀ i, i < 8 → ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
      ¬ WBit w18 L (18 + i) a b c d := fun i hi =>
    laid_zero_of_agree hlaid (agF.trans agA) (fun a b c d ha hb hc hd h => by
      rcases h with h | h
      · exact not_inFrontC ha hb hc hd (by omega) h
      · exact not_inCopy ha hb hc hd (by omega) h)
  have hvk18 : ∀ t' j c, t' ≤ L → j ≤ L → c ≤ L → (WBit w18 L 6 4 t' j c ↔ vk t' j = some c) :=
    fun t' j c ht' hj hc => (agA.wbit (not_inCopy (by omega) ht' hj hc (by omega))).trans
      (hvk t' j c ht' hj hc)
  have h2' : ∀ x y, x ≤ L → y ≤ L →
      (WBit w18 L 6 2 0 x y ↔ x = ptX fd xs ys ∧ y = ptY fd L xs ys) :=
    fun x y hx hy => (agA.wbit (not_inCopy (by omega) (by omega) hx hy (by omega))).trans
      (h2 x y hx hy)
  -- copy B
  obtain ⟨agB, exB⟩ := copy_exact (K := 27) (kb := 18) (by omega) (by omega) (mm := s) (nn := r)
    (rr := n) (ss := m) (by omega) (by omega) hL l18 hz18 F
    (by rw [kA 2 (by omega)]; exact e2) (by rw [kA 5 (by omega)]; exact e5)
    (by rw [kA 6 (by omega)]; exact e6) (by rw [kA 7 (by omega)]; exact e7)
    (by rw [kA 8 (by omega)]; exact e8) (by rw [kA 9 (by omega)]; exact e9)
    hvk18 hvkb hX hyt h2'
  let w26 := copyW 27 18 s r n m w18
  have l26 : w26.length = L + 27 * quads L := agB.1.trans l18
  have kB : ∀ k, k < 18 ∨ 26 ≤ k → WR w26 L k = WR w18 L k := fun k hk =>
    wr_keepP agB (fun a b c d ha hb hc hd => not_inCopy ha hb hc hd hk)
  have hz26 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit w26 L 26 a b c d :=
    laid_zero_of_agree hlaid ((agF.trans agA).trans agB) (fun a b c d ha hb hc hd h => by
      rcases h with (h | h) | h
      · exact not_inFrontC ha hb hc hd (by omega) h
      · exact not_inCopy ha hb hc hd (by omega) h
      · exact not_inCopy ha hb hc hd (by omega) h)
  obtain ⟨_, ex26⟩ := wO_exact (K := 27) (kA := 17) (kB := 25) (kO := 26) (by omega) (by omega)
    (by omega) (by omega) l26 hz26
    (r9 := F.r9) (rA := Bnd L (RemT m n r s F vk (ptY fd L xs ys) L))
    (rB := Bnd L (RemT s r n m F vk (ptY fd L xs ys) L))
    (by rw [kB 9 (by omega), kA 9 (by omega)]; exact e9)
    (by rw [kB 17 (by omega)]; exact wr_eq exA) (wr_eq exB)
  exact wr_eq ex26

/-! ## The round on sets -/

/-- **The cells removed by a round** from the set `D`. -/
def RemSetG (m n r s : Nat) (D : Cell → Prop) (L : Nat) (c : Cell) : Prop :=
  ∃ x₀ y₀ : Nat, IsLeastCell D ((x₀ : Int), (y₀ : Int)) ∧
    ∃ t, IsChosenT m s true (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) L t ∧
      ∃ xs ys : Nat, bwalk (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) t =
        ((xs : Int), (ys : Int)) ∧
      ∃ x y : Nat, c = ((x : Int), (y : Int)) ∧ x ≤ L ∧ y ≤ L ∧
        RoundT m n r s (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) t xs ys L
          0 x y 0

/-- **A round rejects** the set `D`. -/
def RejG (m n r s : Nat) (D : Cell → Prop) (L : Nat) : Prop :=
  ∃ x₀ y₀ : Nat, IsLeastCell D ((x₀ : Int), (y₀ : Int)) ∧
    ∃ t, IsChosenT m s true (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) L t ∧
      ∃ xs ys : Nat, bwalk (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) t =
        ((xs : Int), (ys : Int)) ∧
      RoundT m n r s (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) t xs ys L 1 0 0 0

theorem natCell_inj {x y x' y' : Nat} (h : ((x : Int), (y : Int)) = ((x' : Int), (y' : Int))) :
    x = x' ∧ y = y' := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only at h1 h2
  omega

/-- The data of a round is unique. -/
theorem round_data_unique {m s : Nat} {D : Cell → Prop} {L : Nat}
    {x₀ y₀ x₀' y₀' t t' xs ys xs' ys' : Nat}
    (hc : IsLeastCell D ((x₀ : Int), (y₀ : Int))) (hc' : IsLeastCell D ((x₀' : Int), (y₀' : Int)))
    (ht : IsChosenT m s true (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) L t)
    (ht' : IsChosenT m s true (comp D ((x₀' : Int), (y₀' : Int))) ((x₀' : Int), (y₀' : Int)) L t')
    (e : bwalk (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) t =
      ((xs : Int), (ys : Int)))
    (e' : bwalk (comp D ((x₀' : Int), (y₀' : Int))) ((x₀' : Int), (y₀' : Int)) t' =
      ((xs' : Int), (ys' : Int))) :
    x₀ = x₀' ∧ y₀ = y₀' ∧ t = t' ∧ xs = xs' ∧ ys = ys' := by
  obtain ⟨h1, h2⟩ := natCell_inj (hc.unique hc')
  subst h1 h2
  have h3 := ht.unique ht'
  subst h3
  rw [e] at e'
  obtain ⟨h4, h5⟩ := natCell_inj e'
  exact ⟨rfl, rfl, rfl, h4, h5⟩

/-- **One round on sets.** On a word with the layout whose data part shows `D`, a round gives a
word with the layout whose cells are the cells of `D` that the round does not remove, and whose
flag is set if it was set or the round rejects a nonempty set. -/
theorem genStepW_spec {m n r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 2 ≤ r) (hn : 2 ≤ n)
    {v : Word} {L : Nat} (hlaid : Laid 27 L v) (hL : 4 ≤ L) (hbig : 2 * (m + n + r + s) ≤ L) :
    Laid 27 L (genStepW m n r s v) ∧
    (∀ x y : Nat, InSW (genStepW m n r s v) L x y ↔
      InSW v L x y ∧ ¬ RemSetG m n r s (dataCells v L) L ((x : Int), (y : Int))) ∧
    ((genStepW m n r s v)[1]? = some true ↔ v[1]? = some true ∨
      (RejG m n r s (dataCells v L) L ∧ ∃ c, dataCells v L c)) := by
  obtain ⟨hla, hin, hfl⟩ := genStepW_reset (m := m) (n := n) (r := r) (s := s) (by omega)
    hlaid.1
  have hR : ReadsSet v L (dataCells v L) := readsSet_data (by rw [hlaid.1]; omega)
  have hpos : PosCells (dataCells v L) := posCells_wordCells _
  by_cases hD : ∃ c, dataCells v L c
  · obtain ⟨c, hc⟩ := hD
    obtain ⟨c₀, hc₀⟩ := exists_isLeastCell (isFinite_wordCells _) hc
    obtain ⟨x₀, y₀, rfl, _, _, _, _⟩ := hR.bound hpos hc₀.1
    obtain ⟨t, ht, xs, ys, exy, hW⟩ := genWinW_exact hm hs hr hn hlaid hL hbig hc₀
    refine ⟨hla, fun x y => ?_, ?_⟩
    · rw [hin x y, hW]
      apply and_congr Iff.rfl
      apply not_congr
      constructor
      · rintro ⟨_, hx, hy, _, hT⟩
        exact ⟨x₀, y₀, hc₀, t, ht, xs, ys, exy, x, y, rfl, hx, hy, hT⟩
      · rintro ⟨x₀', y₀', hc', t', ht', xs', ys', e', x', y', ec, hx, hy, hT⟩
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := round_data_unique hc₀ hc' ht ht' exy e'
        obtain ⟨rfl, rfl⟩ := natCell_inj ec
        exact ⟨by omega, hx, hy, by omega, hT⟩
    · rw [hfl, hW]
      apply or_congr Iff.rfl
      constructor
      · rintro ⟨⟨_, _, _, _, hT⟩, x, _, y, _, hxy⟩
        exact ⟨⟨x₀, y₀, hc₀, t, ht, xs, ys, exy, hT⟩, _, (hR x y).mp hxy⟩
      · rintro ⟨⟨x₀', y₀', hc', t', ht', xs', ys', e', hT⟩, c', hcc⟩
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := round_data_unique hc₀ hc' ht ht' exy e'
        obtain ⟨x, y, rfl, _, _, hx, hy⟩ := hR.bound hpos hcc
        exact ⟨⟨by omega, by omega, by omega, by omega, hT⟩, x, by omega, y, by omega,
          (hR x y).mpr hcc⟩
  · have hno : ∀ x y : Nat, ¬ InSW v L x y := fun x y h => hD ⟨_, (hR x y).mp h⟩
    refine ⟨hla, fun x y => ?_, ?_⟩
    · rw [hin x y]
      exact ⟨fun h => absurd h.1 (hno x y), fun h => absurd h.1 (hno x y)⟩
    · rw [hfl]
      constructor
      · rintro (h | ⟨_, x, _, y, _, hxy⟩)
        · exact Or.inl h
        · exact absurd hxy (hno x y)
      · rintro (h | ⟨_, h⟩)
        · exact Or.inl h
        · exact absurd h hD

end Tiling.Rect2
