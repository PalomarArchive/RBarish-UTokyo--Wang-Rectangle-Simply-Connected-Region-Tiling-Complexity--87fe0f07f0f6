module

public import Tiling.Machines.RegionMember
public import Tiling.Wang.Check
import Lean.Elab.Tactic.Omega

/-!
# Tiling by a fixed set of Wang tiles is in NP

A certificate describes the region by a root, directions and ranks, and the tiling by the
index of the tile on every cell.
-/

@[expose] public section

namespace Tiling

open Complexity Complexity.Planar Complexity.Planar.Chk

/-- The verifier for tilings by the Wang tiles of `T`. -/
def wangV (T : List WangTile) : Chk 16 :=
  .both (CellV.wfAllC T.length) (.both (CellV.regionC T.length) (CellV.wangC T.length T))

/-- A marked color is smaller than the length of the word. -/
theorem mark_bound (x : List Bool) (a b : Nat) (d : Side) (c : Nat)
    (h : wordMarks x ((a : Int), (b : Int)) d c) : c < x.length := by
  unfold wordMarks at h
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp h
  simp only [Int.toNat_natCast] at hlt
  have h1 := pair_ge (pair a b) (pair d.index c)
  have h2 := pair_ge d.index c
  omega

/-- A word is a yes-instance exactly if some certificate passes the verifier. -/
theorem wangV_spec (T : List WangTile) (x : List Bool) :
    WangTiling T x ↔ ∃ w : List Bool, w.length = CellV.certLen T.length x.length ∧
      Holds (pairWords x w) (wangV T)
        (fun t => if t = 0 then x.length else (pairWords x w).length) := by
  constructor
  · rintro ⟨hreg, frame, hframe, tile, htile⟩
    obtain ⟨ti, hb, hcert⟩ := exists_wangCert T x (wordCells x) x.length (cellBit x)
      (wordCells_natCast x) (wordCells_bound x) frame hframe tile htile
    let til : Nat → Nat → Nat → Nat := fun a b _ => ti a b
    have htil' : ∀ a b f, til a b f < CellV.width T.length x.length := by
      intro a b f
      have := hb a b
      simp only [til]
      unfold CellV.width
      omega
    obtain ⟨val, hval, hfield, hwf, hregion⟩ :=
      CellV.holds_of_isRegion T.length x til htil' hreg
    refine ⟨CellV.certOf T.length x.length val, CellV.certOf_length _ _ _, ?_⟩
    unfold wangV
    rw [holds_both, holds_both, CellV.holds_wfAllC]
    refine ⟨hwf, hregion _ rfl, ?_⟩
    rw [CellV.holds_wangC T.length T _ _ x.length rfl hwf]
    intro a b ha hb' hc
    rw [CellV.cellBitV_pair] at hc
    have hti : ∀ p q, p ≤ x.length → q ≤ x.length →
        CellV.fieldU T.length (pairWords x (CellV.certOf T.length x.length val)) x.length p q 4 =
          ti p q :=
      fun p q hp hq => (hfield p q 4 hp hq (by omega)).trans (hval p q 4 (by omega))
    rw [hti a b ha hb']
    have hcell := hcert a b ha hb' hc
    obtain ⟨t0, ht0, _, _⟩ := hcell .north
    refine ⟨(List.getElem?_eq_some_iff.mp ht0).1, fun d => ?_⟩
    obtain ⟨t, ht, hagree, hmark⟩ := hcell d
    unfold CellV.WangSideV
    refine ⟨fun hn => ?_, fun hn t1 ht1 => ?_⟩
    · rw [CellV.cellBitV_pair] at hn
      have hnb := wordCells_bound x _ ((wordCells_natCast x _ _).mpr hn)
      dsimp only at hnb
      have hp : (nbrN a b d).1 ≤ x.length := by omega
      have hq : (nbrN a b d).2 ≤ x.length := by omega
      refine ⟨hp, hq, fun t1 t1' ht1 ht1' => ?_⟩
      obtain ⟨t', ht', hcol⟩ := hagree hn
      rw [hti _ _ hp hq] at ht1'
      rw [ht] at ht1
      rw [ht'] at ht1'
      have e1 := Option.some.inj ht1
      have e2 := Option.some.inj ht1'
      subst e1 e2
      exact hcol
    · rw [CellV.cellBitV_pair] at hn
      rw [ht] at ht1
      have e1 := Option.some.inj ht1
      subst e1
      have hm := hmark hn
      have hcolor : t.color d < x.length := mark_bound x a b d _ ((hm _).mpr rfl)
      refine ⟨hcolor, fun c _ => ?_⟩
      rw [CellV.markV_pair]
      exact hm c
  · rintro ⟨w, _, hv⟩
    unfold wangV at hv
    rw [holds_both, holds_both, CellV.holds_wfAllC] at hv
    obtain ⟨hwf, hregion, hwang⟩ := hv
    have hwf' : CellV.AllWF T.length (pairWords x w) x.length := hwf
    refine ⟨CellV.isRegion_of_holds T.length x w _ rfl hwf' hregion, ?_⟩
    rw [CellV.holds_wangC T.length T _ _ x.length rfl hwf'] at hwang
    apply wangTiling_of_cert T x (wordCells x) x.length
      (CellV.cellBitV (pairWords x w) x.length) (CellV.wordCells_iff_cellBitV x w)
      (wordCells_bound x) (fun a b => CellV.fieldU T.length (pairWords x w) x.length a b 4)
    intro a b ha hb hc d
    obtain ⟨hlt, hsides⟩ := hwang a b ha hb hc
    obtain ⟨hV1, hV2⟩ := hsides d
    refine ⟨T[CellV.fieldU T.length (pairWords x w) x.length a b 4]'hlt,
      List.getElem?_eq_getElem hlt, fun hn => ?_, fun hn c => ?_⟩
    · obtain ⟨hp, hq, hagree⟩ := hV1 hn
      obtain ⟨hlt', _⟩ := hwang _ _ hp hq hn
      exact ⟨T[CellV.fieldU T.length (pairWords x w) x.length (nbrN a b d).1 (nbrN a b d).2 4]'hlt',
        List.getElem?_eq_getElem hlt',
        hagree _ _ (List.getElem?_eq_getElem hlt) (List.getElem?_eq_getElem hlt')⟩
    · obtain ⟨hcol, hall⟩ := hV2 hn _ (List.getElem?_eq_getElem hlt)
      show wordMarks x ((a : Int), (b : Int)) d c ↔ c = _
      by_cases hcL : c < x.length
      · rw [← CellV.markV_pair x w]
        exact hall c hcL
      · constructor
        · intro hm; exact absurd (mark_bound x a b d c hm) hcL
        · intro heq
          rw [heq] at hcL
          exact absurd hcol hcL

/-- **For every finite set of Wang tiles, the tiling problem for framed regions is in NP.** -/
theorem wangTiling_inNP (T : List WangTile) : InNP (WangTiling T) :=
  inNP_of_checks (S := 14) (CellV.certLen T.length) (CellV.certE T.length)
    (wangV T) (CellV.certE_eval T.length) (CellV.certLen_mono T.length)
    (7 * (T.length + 5)) 4 (CellV.certLen_le T.length) (wangV_spec T)

end Tiling
