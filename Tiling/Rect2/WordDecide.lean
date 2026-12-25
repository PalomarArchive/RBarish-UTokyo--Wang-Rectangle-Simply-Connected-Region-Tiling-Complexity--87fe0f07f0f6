module

public import Tiling.Rect2.TwoDecide
import Lean.Elab.Tactic.Omega

/-!
# At most two rectangles: the language of words

The cells described by a binary word, as a list (`wordList`, `mem_wordList`), and the tiling
problem for at most two rectangles in terms of words (`rectTiling_iff_twoDecide`): a word
belongs to `RectTiling sizes` exactly if it describes a region and the procedure `twoDecide`
accepts the list of its cells, provided that the procedure `gen` for pairs whose four sides
are at least two is correct.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

instance (u : List Bool) (c : Cell) : Decidable (wordCells u c) := by
  unfold wordCells; infer_instance

/-- The cells described by the word `u`, as a list. -/
def wordList (u : List Bool) : List Cell :=
  (List.range (u.length + 1)).flatMap (fun (x : Nat) => (List.range (u.length + 1)).filterMap
    (fun (y : Nat) => if wordCells u ((x : Int), (y : Int)) then some ((x : Int), (y : Int))
      else none))

theorem mem_wordList (u : List Bool) (c : Cell) : c ∈ wordList u ↔ wordCells u c := by
  unfold wordList
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨x, _, hc⟩
    obtain ⟨y, _, hf⟩ := List.mem_filterMap.mp hc
    by_cases hw : wordCells u ((x : Int), (y : Int))
    · rw [ite_eq_left hw] at hf
      cases hf
      exact hw
    · rw [ite_eq_right hw] at hf
      cases hf
  · intro hc
    obtain ⟨h1, h2, h3⟩ := hc
    have hlt : 2 * pair c.1.toNat c.2.toNat < u.length := by
      apply Classical.byContradiction
      intro hge
      rw [List.getElem?_eq_none (by omega)] at h3
      cases h3
    have ha : c.1.toNat ≤ pair c.1.toNat c.2.toNat := by unfold pair; omega
    have hb : c.2.toNat ≤ pair c.1.toNat c.2.toNat := by
      unfold pair
      have : c.1.toNat + c.2.toNat ≤ (c.1.toNat + c.2.toNat) * (c.1.toNat + c.2.toNat) :=
        Nat.le_mul_self _
      omega
    refine ⟨c.1.toNat, List.mem_range.mpr (by omega), List.mem_filterMap.mpr
      ⟨c.2.toNat, List.mem_range.mpr (by omega), ?_⟩⟩
    have e : (((c.1.toNat : Nat) : Int), ((c.2.toNat : Nat) : Int)) = c := by
      ext <;> dsimp only <;> omega
    rw [e, ite_eq_left ⟨h1, h2, h3⟩]

theorem wordList_eq (u : List Bool) : (· ∈ wordList u) = wordCells u :=
  funext fun c => propext (mem_wordList u c)

/-- **The tiling problem for at most two rectangles, in terms of words.** If `gen` decides the
problem for pairs whose four sides are at least two, then a word belongs to `RectTiling sizes`
exactly if it describes a region and `twoDecide gen sizes` accepts the list of its cells. -/
theorem rectTiling_iff_twoDecide (gen : GenDecide) (hgen : GenCorrect gen)
    (sizes : List (Nat × Nat)) (hlen : sizes.length ≤ 2) (u : List Bool) :
    RectTiling sizes u ↔ IsRegion (wordCells u) ∧ twoDecide gen sizes (wordList u) = true := by
  unfold RectTiling
  constructor
  · rintro ⟨hR, ht⟩
    refine ⟨hR, (twoDecide_correct gen hgen sizes hlen _ (by rw [wordList_eq]; exact hR)).mpr ?_⟩
    rw [wordList_eq]
    exact ht
  · rintro ⟨hR, hd⟩
    refine ⟨hR, ?_⟩
    have := (twoDecide_correct gen hgen sizes hlen _ (by rw [wordList_eq]; exact hR)).mp hd
    rw [wordList_eq] at this
    exact this

end Tiling.Rect2
