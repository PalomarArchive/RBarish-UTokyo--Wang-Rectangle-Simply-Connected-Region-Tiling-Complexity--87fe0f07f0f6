module

public import Tiling.Wang4.MsgAutSound
import Lean.Elab.Tactic.Omega

/-!
# Messages as layered automata: the relation of the stage is the set of facts

If the frame of a word has the colors `0` and `1` (`FrameBinW`), the numbers of the quadruples
of all facts are at most `16 |u| + 15` (`enc_le`), and a word that is closed under the rules
contains the bits of all facts (`abit_of_holds`). Together with the soundness of the rules,
the relation of the stage of the rule `autBody`, computed behind the input padded to the length
`16 |u| + 16`, is exactly the set of facts (`aut_exact`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo Tiling.Poly Complexity Complexity.StackTableauEmitter

/-- The frame of a word has the colors `0` and `1` on the boundary edges of its set of cells. -/
def FrameBinW (u : Word) : Prop :=
  ∀ c s, wordCells u c → ¬ wordCells u (neighbor c s) → frameOfWord u c s ≤ 1

/-- The bounds of the numbers of the quadruple of a fact. -/
theorem enc_le {L : Nat} {d : ADesc} (h : ABound (L : Int) d) :
    encC d ≤ L ∧ encD d ≤ 16 * L + 15 := by
  cases d with
  | gpre c qN qS a =>
    obtain ⟨h1, h2, h3, -, -, h6, -⟩ := h
    simp only [encC, encD]
    omega
  | gsuf c qN qS a =>
    obtain ⟨h1, h2, h3, -, -, h6, -⟩ := h
    simp only [encC, encD, kGsuf]
    omega
  | fpre v c q a =>
    obtain ⟨h1, h2, h3, hv, -, -, h6, h7⟩ := h
    simp only [encC, encD, kFpre]
    have := sideBit_le v
    rcases hv with rfl | rfl
    · have := h2 rfl
      omega
    · have := h1 rfl
      omega
  | fsuf v c q a =>
    obtain ⟨h1, h2, h3, hv, -, -, h6, h7⟩ := h
    simp only [encC, encD, kFsuf]
    have := sideBit_le v
    rcases hv with rfl | rfl
    · have := h2 rfl
      omega
    · have := h1 rfl
      omega
  | tr v c j j' b =>
    obtain ⟨h1, h2, h3, hv, -, -, h6, h7⟩ := h
    simp only [encC, encD, kTr]
    have := sideBit_le v
    rcases hv with rfl | rfl
    · have := h2 rfl
      omega
    · have := h1 rfl
      omega

/-- The padding of the input: `15 |u| + 16` zeros. -/
def autPad : NumExpr 1 := .add (.mul (.const 15) (.var 0)) (.const 16)

theorem length_autPad (u : Word) : (pad autPad u).length = 16 * u.length + 16 := by
  rw [length_pad]
  simp only [autPad, NumExpr.eval]
  omega

section Complete

variable {T : List WangTile} {u w : Word} {n : Nat}

theorem rules_of_vert {v : Side} (hv : IsVert v) {x y C D e1 e2 e3 : Nat}
    (h : VertW T w n x y C D e1 e2 e3 v) :
    GpreStartW w n x y C D ∨ GpreStepW T w n x y C D e1 e2 e3 ∨ GsufEndW w n x y C D ∨
      GsufStepW T w n x y C D e1 e2 e3 ∨ VertW T w n x y C D e1 e2 e3 .north ∨
      VertW T w n x y C D e1 e2 e3 .south := by
  rcases hv with rfl | rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- A fact whose quadruple satisfies one of the rules has its bit in a closed word. -/
theorem abit_of_rule
    (hcl : ∀ a b c d, a ≤ n → b ≤ n → c ≤ n → d ≤ n →
      (autBody T).eval w (extend d (extend c (extend b (extend a (fun _ => n))))) →
      CBit w n a b c d)
    {d : ADesc} {x y C D : Nat} (hcell : cellA d = ((x : Int), (y : Int))) (hCe : encC d = C)
    (hDe : encD d = D) (hx : x ≤ n) (hy : y ≤ n) (hC : C ≤ n) (hD : D ≤ n)
    (hrule : ∃ e1, e1 < n + 1 ∧ ∃ e2, e2 < n + 1 ∧ ∃ e3, e3 < n + 1 ∧
      (GpreStartW w n x y C D ∨ GpreStepW T w n x y C D e1 e2 e3 ∨ GsufEndW w n x y C D ∨
        GsufStepW T w n x y C D e1 e2 e3 ∨ VertW T w n x y C D e1 e2 e3 .north ∨
        VertW T w n x y C D e1 e2 e3 .south)) :
    ABit w n d := by
  unfold ABit
  rw [hcell, hCe, hDe]
  simp only [Int.toNat_natCast]
  exact ⟨hx, hy, hC, hD, hcl x y C D hx hy hC hD ((eval_autBody T w n x y C D).mpr hrule)⟩

/-- **A closed word contains the bits of all facts.** -/
theorem abit_of_holds (hbin : ∀ t ∈ T, IsBinary t) (hR : Reads u w n) (hF : FrameOK u)
    (hFB : FrameBinW u) (hn : 16 * u.length + 16 ≤ n)
    (hcl : ∀ a b c d, a ≤ n → b ≤ n → c ≤ n → d ≤ n →
      (autBody T).eval w (extend d (extend c (extend b (extend a (fun _ => n))))) →
      CBit w n a b c d)
    {d : ADesc} (h : AHolds T (wordCells u) (frameOfWord u) d) : ABit w n d := by
  have aboundU : ∀ d, AHolds T (wordCells u) (frameOfWord u) d → ABound (u.length : Int) d :=
    fun d hd => abound_of_holds hbin (fun c hc => wordCells_bound u c hc) hFB hd
  have bound : ∀ d, AHolds T (wordCells u) (frameOfWord u) d →
      encC d ≤ u.length ∧ encD d ≤ 16 * u.length + 15 :=
    fun d hd => enc_le (aboundU d hd)
  induction h with
  | @gpre_start c hc hw =>
    obtain ⟨x, y, rfl, h1, h2, hxl, hyl⟩ := exists_natCell hc
    have ha := hFB _ _ hc hw
    refine abit_of_rule hcl (x := x) (y := y) (C := 0)
      (D := frameOfWord u ((x : Int), (y : Int)) .west) rfl rfl (by simp only [encD]; omega)
      (by omega) (by omega) (by omega) (by omega) ?_
    refine ⟨0, by omega, 0, by omega, 0, by omega,
      Or.inl ⟨_, ha, rfl, rfl, (hR.cell x y).mpr hc, ?_, ?_⟩⟩
    · rw [outSW_iff_not, hR.cell]
      rw [neighbor_west_natCast h1] at hw
      exact hw
    · rw [hR.mark]
      exact wordMarks_frameOfWord (hF _ _ hc hw).1
  | @gpre_step c qN qS a qN' qS' t rN rS hh hc ht hw sN sS oN oS ih ihN ihS =>
    obtain ⟨x, y, rfl, h1, h2, hxl, hyl⟩ := exists_natCell hc
    have bh := bound _ (AHolds.gpre_step hh hc ht hw sN sS oN oS)
    have bb := bound _ hh
    simp only [encC, encD] at bh bb
    have e : x + 1 - 1 = x := by omega
    refine abit_of_rule hcl (x := x + 1) (y := y) (C := qN') (D := qS' * 16 + t.east)
      (neighbor_east_natCast x y) rfl rfl (by omega) (by omega) (by omega) (by omega) ?_
    refine ⟨qN, by omega, qS, by omega, qS', by omega,
      Or.inr (Or.inl ⟨t, ht, rfl, ?_, ?_, ?_, ?_⟩)⟩ <;> rw [e]
    · exact (hR.cell x y).mpr hc
    · simp only [ABit, cellA, encC, encD, Int.toNat_natCast] at ih
      rw [hw]
      exact ih
    · exact sideStepW_of hR hF (Or.inl rfl) hc sN ihN
    · exact sideStepW_of hR hF (Or.inr rfl) hc sS ihS
  | @gsuf_end c hc hw =>
    obtain ⟨x', y, hxy, h1, h2, hxl, hyl⟩ := exists_natCell hw
    obtain ⟨cx, cy⟩ := c
    have hxy' : cx - 1 = (x' : Int) ∧ cy = (y : Int) := by
      simp only [neighbor, Prod.mk.injEq] at hxy
      exact hxy
    have hcx : cx = ((x' + 1 : Nat) : Int) := by omega
    have hcy : cy = (y : Int) := hxy'.2
    subst hcx hcy
    rw [hxy] at hw ⊢
    have hnot : ¬ wordCells u (neighbor ((x' : Int), (y : Int)) .east) := by
      rw [neighbor_east_natCast]
      exact hc
    have ha := hFB _ _ hw hnot
    have e : x' + 1 - 1 = x' := by omega
    refine abit_of_rule hcl (x := x' + 1) (y := y) (C := 0)
      (D := kGsuf (frameOfWord u ((x' : Int), (y : Int)) .east)) rfl rfl
      (by simp only [encD]; omega) (by omega) (by omega) (by omega) (by unfold kGsuf; omega) ?_
    refine ⟨0, by omega, 0, by omega, 0, by omega,
      Or.inr (Or.inr (Or.inl ⟨_, ha, rfl, rfl, ?_, ?_, ?_⟩))⟩
    · rw [outSW_iff_not, hR.cell]
      exact hc
    · rw [e]
      exact (hR.cell x' y).mpr hw
    · rw [e, hR.mark]
      exact wordMarks_frameOfWord (hF _ _ hw hnot).1
  | @gsuf_step c qN qS qN' qS' t rN rS hh hc ht sN sS oN oS ih ihN ihS =>
    obtain ⟨x, y, rfl, h1, h2, hxl, hyl⟩ := exists_natCell hc
    have bh := bound _ (AHolds.gsuf_step hh hc ht sN sS oN oS)
    have bb := bound _ hh
    simp only [encC, encD, kGsuf] at bh bb
    refine abit_of_rule hcl (x := x) (y := y) (C := qN) (D := qS * 16 + kGsuf t.west) rfl rfl
      rfl (by omega) (by omega) (by omega) (by unfold kGsuf; omega) ?_
    refine ⟨qS, by omega, qN', by omega, qS', by omega,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, rfl, (hR.cell x y).mpr hc, ?_,
        sideStepW_of hR hF (Or.inl rfl) hc sN ihN, sideStepW_of hR hF (Or.inr rfl) hc sS ihS⟩)))⟩
    rw [neighbor_east_natCast x y] at ih
    simp only [ABit, cellA, encC, encD, Int.toNat_natCast] at ih
    exact ih
  | @fpre_start v c qN qS a hv hh hc hn hst h0 ih =>
    obtain ⟨x, y, rfl, h1, h2, hxl, hyl⟩ := exists_natCell hc
    have bh := bound _ (AHolds.fpre_start hv hh hc hn hst h0)
    have bb := bound _ hh
    obtain ⟨-, -, ha, -⟩ := aboundU _ hh
    simp only [encC, encD, kFpre] at bh bb
    have := sideBit_le v
    refine abit_of_rule hcl (x := x) (y := y) (C := qOn v.opposite qN qS) (D := kFpre v a) rfl
      rfl rfl (by omega) (by omega) (by omega) (by unfold kFpre; omega) ?_
    refine ⟨qN, by omega, qS, by omega, 0, by omega, rules_of_vert hv (Or.inl ⟨a, ha, rfl, h0,
      rfl, (hR.cell x y).mpr hc, ?_, (startW_iff hR hv h1 h2).mpr hst, ?_⟩)⟩
    · rw [neighbor_vert hv x h2] at hn
      exact (hR.cell _ _).mpr hn
    · simp only [ABit, cellA, encC, encD, Int.toNat_natCast] at ih
      exact ih
  | @fpre_step v c q a q' t r hh hv hc hn hne ht hw s o ih ihr =>
    obtain ⟨x, y, rfl, h1, h2, hxl, hyl⟩ := exists_natCell hc
    have bh := bound _ (AHolds.fpre_step hh hv hc hn hne ht hw s o)
    have bb := bound _ hh
    simp only [encC, encD, kFpre] at bh bb
    have := sideBit_le v
    have e : x + 1 - 1 = x := by omega
    refine abit_of_rule hcl (x := x + 1) (y := y) (C := q') (D := kFpre v t.east)
      (neighbor_east_natCast x y) rfl rfl (by omega) (by omega) (by omega)
      (by unfold kFpre; omega) ?_
    refine ⟨q, by omega, 0, by omega, 0, by omega,
      rules_of_vert hv (Or.inr (Or.inl ⟨t, ht, rfl, ?_, ?_, ?_, ?_, ?_⟩))⟩ <;> rw [e]
    · exact (hR.cell x y).mpr hc
    · rw [neighbor_vert hv x h2] at hn
      exact (hR.cell _ _).mpr hn
    · exact (notEndW_iff hR hv h2).mpr hne
    · simp only [ABit, cellA, encC, encD, Int.toNat_natCast] at ih
      rw [hw]
      exact ih
    · exact sideStepW_of hR hF (isVert_opposite hv) hc s ihr
  | @fsuf_end v c qN qS a hv hh hc hn he h0 ih =>
    obtain ⟨x, y, rfl, h1, h2, hxl, hyl⟩ := exists_natCell hc
    have bh := bound _ (AHolds.fsuf_end hv hh hc hn he h0)
    have bb := bound _ hh
    obtain ⟨-, -, ha, -⟩ := aboundU _ hh
    simp only [encC, encD, kFsuf, kGsuf] at bh bb
    have := sideBit_le v
    have e : x + 1 - 1 = x := by omega
    refine abit_of_rule hcl (x := x + 1) (y := y) (C := qOn v.opposite qN qS) (D := kFsuf v a)
      (neighbor_east_natCast x y) rfl rfl (by omega) (by omega) (by omega)
      (by unfold kFsuf; omega) ?_
    refine ⟨qN, by omega, qS, by omega, 0, by omega,
      rules_of_vert hv (Or.inr (Or.inr (Or.inl ⟨a, ha, rfl, h0, rfl, ?_, ?_, ?_, ?_⟩)))⟩
    · rw [e]
      exact (hR.cell x y).mpr hc
    · rw [e]
      rw [neighbor_vert hv x h2] at hn
      exact (hR.cell _ _).mpr hn
    · rw [e]
      exact (endW_iff hR hv h2).mpr he
    · rw [neighbor_east_natCast x y] at ih
      simp only [ABit, cellA, encC, encD, Int.toNat_natCast] at ih
      exact ih
  | @fsuf_step v c q q' t r hh hv hc hn ht s o ih ihr =>
    obtain ⟨x, y, rfl, h1, h2, hxl, hyl⟩ := exists_natCell hc
    have bh := bound _ (AHolds.fsuf_step hh hv hc hn ht s o)
    have bb := bound _ hh
    simp only [encC, encD, kFsuf] at bh bb
    have := sideBit_le v
    refine abit_of_rule hcl (x := x) (y := y) (C := q) (D := kFsuf v t.west) rfl rfl rfl
      (by omega) (by omega) (by omega) (by unfold kFsuf; omega) ?_
    refine ⟨q', by omega, 0, by omega, 0, by omega,
      rules_of_vert hv (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, rfl, (hR.cell x y).mpr hc, ?_, ?_,
        sideStepW_of hR hF (isVert_opposite hv) hc s ihr⟩))))⟩
    · rw [neighbor_vert hv x h2] at hn
      exact (hR.cell _ _).mpr hn
    · rw [neighbor_east_natCast x y] at ih
      simp only [ABit, cellA, encC, encD, Int.toNat_natCast] at ih
      exact ih
  | @tr v c q a q' j j' t r hv hh hc hn ht hw s o hf hj hj' ihp ihr ihf =>
    obtain ⟨x, y, rfl, h1, h2, hxl, hyl⟩ := exists_natCell hc
    have bh := bound _ (AHolds.tr hv hh hc hn ht hw s o hf hj hj')
    have bp := bound _ hh
    have bf := bound _ hf
    simp only [encC, encD, kFpre, kFsuf, kTr] at bh bp bf
    have := sideBit_le v
    refine abit_of_rule hcl (x := x) (y := y) (C := j) (D := j' * 16 + kTr v (t.color v)) rfl
      rfl rfl (by omega) (by omega) (by omega) (by unfold kTr; omega) ?_
    refine ⟨q, by omega, q', by omega, j', by omega,
      rules_of_vert hv (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, rfl, (hR.cell x y).mpr hc, ?_, ?_,
        sideStepW_of hR hF (isVert_opposite hv) hc s ihr, ?_, ?_, ?_⟩))))⟩
    · rw [neighbor_vert hv x h2] at hn
      exact (hR.cell _ _).mpr hn
    · simp only [ABit, cellA, encC, encD, Int.toNat_natCast] at ihp
      rw [hw]
      exact ihp
    · rw [neighbor_east_natCast x y] at ihf
      simp only [ABit, cellA, encC, encD, Int.toNat_natCast] at ihf
      exact ihf
    · by_cases hs : IStart (wordCells u) v ((x : Int), (y : Int))
      · exact Or.inl ⟨(startW_iff hR hv h1 h2).mpr hs, hj.1 hs⟩
      · exact Or.inr ⟨(notStartW_iff hR hv h1 h2).mpr hs, by rw [hj.2 hs, hw]⟩
    · by_cases he : IEnd (wordCells u) v ((x : Int), (y : Int))
      · exact Or.inl ⟨(endW_iff hR hv h2).mpr he, hj'.1 he⟩
      · exact Or.inr ⟨(notEndW_iff hR hv h2).mpr he, hj'.2 he⟩

end Complete

/-- **The relation of the stage is exactly the set of facts**, for a word whose frame is well
formed and has the colors `0` and `1`. -/
theorem aut_exact {T : List WangTile} {u : Word} (hbin : ∀ t ∈ T, IsBinary t) (hF : FrameOK u)
    (hFB : FrameBinW u) {x y C D : Nat} (hx : x ≤ (pad autPad u).length)
    (hy : y ≤ (pad autPad u).length) (hC : C ≤ (pad autPad u).length)
    (hD : D ≤ (pad autPad u).length) :
    CBit (relStage (autBody T) (pad autPad u)) (pad autPad u).length x y C D ↔
      ASem T u x y C D := by
  have hlen := length_autPad u
  refine relStage_exact (autBody T) _ (ASem T u) ?_ ?_ hx hy hC hD
  · intro w hw hs x y C D _ _ _ _ hbody
    have hR := reads_pad _ u hw.extends
    rw [eval_autBody] at hbody
    obtain ⟨e1, -, e2, -, e3, -, h⟩ := hbody
    exact asem_of_rules hbin hR hF hs h
  · intro w hw hcl
    have hR := reads_pad _ u hw.extends
    have key : ∀ d, AHolds T (wordCells u) (frameOfWord u) d →
        ABit w (pad autPad u).length d :=
      fun d h => abit_of_holds hbin hR hF hFB (by omega) hcl h
    intro x y C D _ _ _ _ hsem
    rcases hsem with ⟨qS, a, ha, rfl, h⟩ | ⟨qS, a, ha, rfl, h⟩ | ⟨v, a, hv, ha, rfl, h⟩ |
      ⟨v, a, hv, ha, rfl, h⟩ | ⟨v, j', b, hv, hb, rfl, h⟩
    · have := key _ h
      simp only [ABit, cellA, encC, encD, Int.toNat_natCast] at this
      exact this.2.2.2.2
    · have := key _ h
      simp only [ABit, cellA, encC, encD, Int.toNat_natCast] at this
      exact this.2.2.2.2
    · have := key _ h
      simp only [ABit, cellA, encC, encD, Int.toNat_natCast] at this
      exact this.2.2.2.2
    · have := key _ h
      simp only [ABit, cellA, encC, encD, Int.toNat_natCast] at this
      exact this.2.2.2.2
    · have := key _ h
      simp only [ABit, cellA, encC, encD, Int.toNat_natCast] at this
      exact this.2.2.2.2

end Tiling.Wang4
