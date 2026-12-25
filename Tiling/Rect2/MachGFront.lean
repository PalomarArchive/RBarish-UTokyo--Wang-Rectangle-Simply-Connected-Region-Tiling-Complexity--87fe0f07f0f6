module

public import Tiling.Rect2.MachGMax
import Lean.Elab.Tactic.Omega

/-!
# The first six windows of a round of the general case

A round of the machine for two rectangles `R = m × n` and `T = r × s` starts with six windows
(`frontW`), on a word with a data part of length `L` that shows a set `D`:

* window `0`: the cells of `D` that have a cell of `D` before them (`w0Body`, with no short
  rows);
* window `1`: the component `C` of the least cell `c₀` of `D` (`w1Body`);
* window `2`: the boundary walk of `C` from `c₀` with its labels in `G₁ = FP m s`
  (`wkBody 2 m s st0F`);
* windows `3` and `4`: the times of the edges of the greatest height (root `⟨H⟩`) and the
  earlier ones (`nBody`, `eBody`); the chosen time `t*` is in neither;
* window `5`: the boundary walk of `C` from the point `o*` of the walk at the time `t*` with its
  labels in `G₂ = FP r n` (`wkBody 5 r n (stChF 3 4 2)`).

`front_exact` describes all six windows.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Start points -/

/-- The start of the first walk: the cell `(c, d)` belongs to the data part and no cell comes
before it (window `0`). -/
def st0F : Fm 5 :=
  .and (inSF (.var 4) (.var 1) (.var 0))
    (notWinF 0 (.var 4) (.const 0) (.var 1) (.var 0) (.const 0))

theorem st0F_iff {w : Word} {L : Nat} {D : Cell → Prop} (hR : ReadsSet w L D) {m r : Nat}
    (h0 : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit w L 0 a b c d ↔ T0 m r D a b c d))
    {x₀ y₀ : Nat} (hc₀ : IsLeastCell D ((x₀ : Int), (y₀ : Int))) (a b x y : Nat) (hx : x ≤ L)
    (hy : y ≤ L) : st0F.eval w (env4 a b x y L) ↔ x = x₀ ∧ y = y₀ := by
  simp only [st0F, Fm.eval_and, eval_inSF, eval_notWinF, NumExpr.eval, extend_zero, extend_at_one,
    extend_at_two, extend_at_three, extend_at_four]
  rw [hR x y, h0 0 x y 0 (by omega) hx hy (by omega)]
  have hT0 : ¬ T0 m r D 0 x y 0 ↔ ∀ e, D e → ¬ Before e ((x : Int), (y : Int)) := by
    unfold T0
    constructor
    · intro hn e he hb
      exact hn ⟨rfl, Or.inl ⟨rfl, e, he, hb⟩⟩
    · rintro hn ⟨_, (⟨_, e, he, hb⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)⟩
      · exact hn e he hb
      · omega
      · omega
  rw [hT0]
  constructor
  · rintro ⟨hD, hn⟩
    have e := hc₀.unique ⟨hD, hn⟩
    exact ⟨by have := congrArg Prod.fst e; dsimp only at this; omega,
      by have := congrArg Prod.snd e; dsimp only at this; omega⟩
  · rintro ⟨rfl, rfl⟩
    exact hc₀

/-- The start of the second walk: the point of the walk in the window `kW` at the time below
`L` that is in neither of the windows `kN` and `kE`. -/
def stChF (kN kE kW : Nat) : Fm 5 :=
  .ex (.var 4) (.and (notWinF kN (.var 5) (.const 0) (.var 0) (.const 0) (.const 0))
    (.and (notWinF kE (.var 5) (.const 0) (.var 0) (.const 0) (.const 0))
      (winF kW (.var 5) (.const 0) (.var 0) (.var 2) (.var 1))))

theorem stChF_iff {kN kE kW m s : Nat} {w : Word} {L : Nat} {C : Cell → Prop} {o : Cell}
    (hL : 2 ≤ L)
    (hW : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit w L kW a b c d ↔ TWk m s C o a b c d))
    (hN : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
      (WBit w L kN a b c d ↔ TN m s true C o L a b c d))
    (hE : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
      (WBit w L kE a b c d ↔ TE m s true C o L a b c d))
    {t : Nat} (ht : IsChosenT m s true C o L t) (a b x y : Nat) (hx : x ≤ L) (hy : y ≤ L) :
    (stChF kN kE kW).eval w (env4 a b x y L) ↔ bwalk C o t = ((x : Int), (y : Int)) := by
  simp only [stChF, Fm.eval_ex, Fm.eval_and, eval_notWinF, eval_winF, NumExpr.eval, extend_zero,
    extend_at_one, extend_at_two, extend_at_three, extend_at_four, extend_at_five]
  have rdW : ∀ i, i ≤ L → (WBit w L kW 0 i x y ↔ bwalk C o i = ((x : Int), (y : Int))) := by
    intro i hi
    rw [hW 0 i x y (by omega) hi hx hy]
    unfold TWk
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
      · exact h2
      · omega
      · omega
    · intro h2; exact Or.inl ⟨rfl, h2⟩
  constructor
  · rintro ⟨i, hi, hn, he, hw⟩
    rw [hN 0 i 0 0 (by omega) (by omega) (by omega) (by omega)] at hn
    rw [hE 0 i 0 0 (by omega) (by omega) (by omega) (by omega)] at he
    have hc := (chosen_iff hi).mpr ⟨hn, he⟩
    rw [ht.unique hc]
    exact (rdW i (by omega)).mp hw
  · intro hb
    have hi := ht.1.1
    obtain ⟨hn, he⟩ := (chosen_iff hi).mp ht
    refine ⟨t, hi, ?_, ?_, (rdW t (by omega)).mpr hb⟩
    · rw [hN 0 t 0 0 (by omega) (by omega) (by omega) (by omega)]; exact hn
    · rw [hE 0 t 0 0 (by omega) (by omega) (by omega) (by omega)]; exact he

/-! ## The first six windows -/

/-- **The first six windows of a round** (`K` windows in all). -/
def frontW (K m n r s : Nat) (v : Word) : Word :=
  winFix K 5 (wkBody 5 r n (stChF 3 4 2)) (winFix K 4 (eBody 3) (winFix K 3 (nBody 2 m true)
    (winFix K 2 (wkBody 2 m s st0F) (winFix K 1 w1Body (winFix K 0 (w0Body m 0) v)))))

theorem polyTime_frontW (K m n r s : Nat) : PolyTime (frontW K m n r s) := by
  unfold frontW
  exact polyTime_comp (polyTime_winFix K 5 _) (polyTime_comp (polyTime_winFix K 4 _)
    (polyTime_comp (polyTime_winFix K 3 _) (polyTime_comp (polyTime_winFix K 2 _)
      (polyTime_comp (polyTime_winFix K 1 _) (polyTime_winFix K 0 _)))))

/-- The positions of the first six windows. -/
def InFront (L j : Nat) : Prop :=
  InWin L 0 j ∨ InWin L 1 j ∨ InWin L 2 j ∨ InWin L 3 j ∨ InWin L 4 j ∨ InWin L 5 j

/-- A window that is empty in a laid word stays empty while only earlier windows change. -/
theorem laid_zero_of_agree {K L k : Nat} {v w : Word} (hlaid : Laid K L v) {P : Nat → Prop}
    (hag : Agree P v w) (hP : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ P (wpos L k a b c d)) :
    ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit w L k a b c d := by
  intro a b c d ha hb hc hd
  rw [hag.wbit (hP a b c d ha hb hc hd)]
  exact hlaid.zero

/-- The positions of the windows below `k` do not contain positions of the window `k`. -/
theorem not_inWin_lt {L k k' a b c d : Nat} (ha : a ≤ L) (hb : b ≤ L) (hc : c ≤ L) (hd : d ≤ L)
    (h : k' ≠ k) : ¬ InWin L k' (wpos L k a b c d) :=
  inWin_ne (inWin_wpos ha hb hc hd) h

/-- **The first six windows after their fixed points.** -/
theorem front_exact {K m n r s : Nat} (hK : 6 ≤ K) (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 2 ≤ r)
    (hn : 2 ≤ n) {v : Word} {L : Nat} (hlaid : Laid K L v) (hL : 2 ≤ L) (hmsL : m + s ≤ L)
    (hrnL : r + n ≤ L) {D : Cell → Prop} (hR : ReadsSet v L D) (hpos : PosCells D)
    {x₀ y₀ : Nat} (hc₀ : IsLeastCell D ((x₀ : Int), (y₀ : Int))) :
    ∃ t, IsChosenT m s true (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) L t ∧
    ∃ xs ys : Nat,
      bwalk (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) t =
        ((xs : Int), (ys : Int)) ∧
      Agree (InFront L) v (frontW K m n r s v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (frontW K m n r s v) L 0 a b c d ↔ T0 m 0 D a b c d) ∧
        (WBit (frontW K m n r s v) L 1 a b c d ↔ T1 D a b c d) ∧
        (WBit (frontW K m n r s v) L 2 a b c d ↔
          TWk m s (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) a b c d) ∧
        (WBit (frontW K m n r s v) L 3 a b c d ↔
          TN m s true (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) L a b c d) ∧
        (WBit (frontW K m n r s v) L 4 a b c d ↔
          TE m s true (comp D ((x₀ : Int), (y₀ : Int))) ((x₀ : Int), (y₀ : Int)) L a b c d) ∧
        (WBit (frontW K m n r s v) L 5 a b c d ↔
          TWk r n (comp D ((x₀ : Int), (y₀ : Int))) ((xs : Int), (ys : Int)) a b c d) := by
  let c₀ : Cell := ((x₀ : Int), (y₀ : Int))
  let C := comp D c₀
  have hposC : PosCells C := fun c hc => hpos c (comp_mem hc)
  have hbd : ∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L := fun c hc => by
    obtain ⟨x, y, rfl, h1, h2, h3, h4⟩ := hR.bound hpos (comp_mem hc)
    dsimp only; omega
  have ho : Topo.BoundaryPoint C c₀ := isBoundaryPoint_iff.mp hc₀.bpoint
  have rd : ∀ {P : Nat → Prop} {w : Word}, Agree P v w → (∀ j, j < L → ¬ P j) →
      ReadsSet w L D := fun hag hP => hR.of_agree hag hP
  -- window 0
  let v0 := winFix K 0 (w0Body m 0) v
  obtain ⟨ag0, e0⟩ := w0_exact (K := K) (by omega) m 0 hlaid hR hpos
  -- window 1
  let v1 := winFix K 1 w1Body v0
  obtain ⟨ag1, e1⟩ := w1_exact (K := K) (by omega) m 0 (ag0.1.trans hlaid.1)
    (laid_zero_of_agree hlaid ag0 (fun a b c d ha hb hc hd => not_inWin_lt ha hb hc hd (by omega)))
    (rd ag0 (fun j hj => not_inWin_of_lt hj)) hpos e0
  have hC1 : ∀ x y : Nat, x ≤ L → y ≤ L → (WBit v1 L 1 0 x y 0 ↔ C ((x : Int), (y : Int))) := by
    intro x y hx hy
    rw [e1 0 x y 0 (by omega) hx hy (by omega)]
    constructor
    · rintro ⟨_, _, c₁, hc₁, h⟩
      have e := hc₀.unique hc₁
      show comp D c₀ _
      rw [show c₀ = c₁ from e]; exact h
    · intro h; exact ⟨rfl, rfl, c₀, hc₀, h⟩
  have ag01 := ag0.trans ag1
  -- window 2
  let v2 := winFix K 2 (wkBody 2 m s st0F) v1
  obtain ⟨ag2, e2⟩ := wk_exact (K := K) (kW := 2) (by omega) (by omega) hm hs st0F
    (ag01.1.trans hlaid.1)
    (laid_zero_of_agree hlaid ag01 (fun a b c d ha hb hc hd h => h.elim
      (fun h => not_inWin_lt ha hb hc hd (by omega) h)
      (fun h => not_inWin_lt ha hb hc hd (by omega) h)))
    hposC hbd hmsL hC1 ho (fun w hag a b x y hx hy => by
      have ag := ag01.trans hag
      exact st0F_iff (rd ag (fun j hj h => h.elim (fun h => h.elim (fun h => not_inWin_of_lt hj h)
        (fun h => not_inWin_of_lt hj h)) (fun h => not_inWin_of_lt hj h)))
        (win_of_agree (by omega) hag (win_of_agree (by omega) ag1 e0)) hc₀ a b x y hx hy)
  have ag012 := ag01.trans ag2
  -- window 3
  let v3 := winFix K 3 (nBody 2 m true) v2
  obtain ⟨ag3, e3⟩ := wN_exact (K := K) (kN := 3) (kW := 2) (by omega) (by omega) true hL hmsL
    (ag012.1.trans hlaid.1)
    (laid_zero_of_agree hlaid ag012 (fun a b c d ha hb hc hd h => by
      rcases h with (h | h) | h
      · exact not_inWin_lt ha hb hc hd (by omega) h
      · exact not_inWin_lt ha hb hc hd (by omega) h
      · exact not_inWin_lt ha hb hc hd (by omega) h)) hbd ho e2
  have ag0123 := ag012.trans ag3
  -- window 4
  let v4 := winFix K 4 (eBody 3) v3
  obtain ⟨ag4, e4⟩ := wE_exact (K := K) (kE := 4) (kN := 3) (by omega) (by omega) true
    (ag0123.1.trans hlaid.1)
    (laid_zero_of_agree hlaid ag0123 (fun a b c d ha hb hc hd h => by
      rcases h with ((h | h) | h) | h
      · exact not_inWin_lt ha hb hc hd (by omega) h
      · exact not_inWin_lt ha hb hc hd (by omega) h
      · exact not_inWin_lt ha hb hc hd (by omega) h
      · exact not_inWin_lt ha hb hc hd (by omega) h)) e3
  have ag01234 := ag0123.trans ag4
  -- the chosen time and its point
  obtain ⟨t, ht⟩ := exists_isChosenT m s true C c₀ (L := L) (by omega)
  have hos : Topo.BoundaryPoint C (bwalk C c₀ t) := (bwalk_bEdge ho t).1
  obtain ⟨xs, ys, exy, _, hxs, _, hys⟩ := bwalk_coords_of hbd ho t
  rw [exy] at hos
  -- window 5
  have e2' := win_of_agree (by omega) ag4 (win_of_agree (by omega) ag3 e2)
  have e3' := win_of_agree (by omega) ag4 e3
  obtain ⟨ag5, e5⟩ := wk_exact (K := K) (kW := 5) (by omega) (by omega) hr hn (stChF 3 4 2)
    (ag01234.1.trans hlaid.1)
    (laid_zero_of_agree hlaid ag01234 (fun a b c d ha hb hc hd h => by
      rcases h with (((h | h) | h) | h) | h
      · exact not_inWin_lt ha hb hc hd (by omega) h
      · exact not_inWin_lt ha hb hc hd (by omega) h
      · exact not_inWin_lt ha hb hc hd (by omega) h
      · exact not_inWin_lt ha hb hc hd (by omega) h
      · exact not_inWin_lt ha hb hc hd (by omega) h))
    hposC hbd hrnL
    (fun x y hx hy => by
      rw [win_of_agree (by omega) ag4 (win_of_agree (by omega) ag3 (win_of_agree (by omega) ag2 e1))
        0 x y 0 (by omega) hx hy (by omega), ← e1 0 x y 0 (by omega) hx hy (by omega)]
      exact hC1 x y hx hy)
    hos (fun w hag a b x y hx hy => by
      rw [stChF_iff hL (win_of_agree (by omega) hag e2') (win_of_agree (by omega) hag e3')
        (win_of_agree (by omega) hag e4) ht a b x y hx hy, exy]
      constructor
      · intro h
        exact ⟨by have := congrArg Prod.fst h; dsimp only at this; omega,
          by have := congrArg Prod.snd h; dsimp only at this; omega⟩
      · rintro ⟨rfl, rfl⟩; rfl)
  refine ⟨t, ht, xs, ys, exy, (ag01234.trans ag5).mono (fun j hj => by
    unfold InFront
    rcases hj with ((((h | h) | h) | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))), fun a b c d ha hb hc hd => ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, e5 a b c d ha hb hc hd⟩
  · exact win_of_agree (by omega) ag5 (win_of_agree (by omega) ag4 (win_of_agree (by omega) ag3
      (win_of_agree (by omega) ag2 (win_of_agree (by omega) ag1 e0)))) a b c d ha hb hc hd
  · exact win_of_agree (by omega) ag5 (win_of_agree (by omega) ag4 (win_of_agree (by omega) ag3
      (win_of_agree (by omega) ag2 e1))) a b c d ha hb hc hd
  · exact win_of_agree (by omega) ag5 e2' a b c d ha hb hc hd
  · exact win_of_agree (by omega) ag5 e3' a b c d ha hb hc hd
  · exact win_of_agree (by omega) ag5 e4 a b c d ha hb hc hd

end Tiling.Rect2
