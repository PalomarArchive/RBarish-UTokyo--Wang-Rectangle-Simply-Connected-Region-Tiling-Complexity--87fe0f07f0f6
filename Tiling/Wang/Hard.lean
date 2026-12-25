module

public import Tiling.Wang.BoardEmit
public import Tiling.Wang.Five
public import Tiling.Wang.Binary
import Lean.Elab.Tactic.Omega

/-!
# Tiling with the five Wang tiles is NP-complete

For a language in NP, the Cook–Levin theorem provides a formula emitter. Its occurrence table
is written by one machine, the groups of hits of the board of the swept program of the table
by a second one, and a finite-state transducer turns the groups into the word of the board.
The framed region of the board has a tiling by the five tiles exactly if the swept program is
feasible, which holds exactly if the formula is satisfiable.
-/

@[expose] public section

namespace Tiling

open Complexity Complexity.SAT Complexity.StackTableauEmitter Complexity.Planar.Emit

/-- The emitter of the word of the board, at depth three, where the variable `0` is the number
of clauses and the variable `1` the length of the original input. -/
def boardG3 (P : ClauseProgram 1) : ClauseProgram 3 :=
  boardG (at1 (Ax P)) (.var 0) (at1 (Rx P)) (weE P)

/-- A word that describes a board marks only the colors `0` and `1`. -/
theorem Encodes.binaryFrame {u : List Bool} {B : Board} (henc : Encodes u B) : BinaryFrame u := by
  intro c d k h
  have hm := (henc.marks c.1.toNat c.2.toNat d k).mp h
  cases d with
  | north =>
    obtain ⟨c', _, h' | h'⟩ := hm
    · rw [h'.2.2]; exact Bool.toNat_le _
    · rw [h'.2.2]; exact Bool.toNat_le _
  | south =>
    obtain ⟨c', _, h' | h'⟩ := hm
    · rw [h'.2.2]; exact Bool.toNat_le _
    · rw [h'.2.2]; exact Bool.toNat_le _
  | west =>
    obtain ⟨b, _, hk⟩ := hm
    rw [hk]; exact Bool.toNat_le _
  | east =>
    obtain ⟨b, _, hk⟩ := hm
    rw [hk]; exact Bool.toNat_le _

/-- **The reduction to the five Wang tiles.** Every language in NP has a polynomial-time
function to words that mark only the colors `0` and `1`, such that a word belongs to the
language exactly if its image is a yes-instance of the tiling problem for the five tiles. -/
theorem fiveTiles_reduction (L : Language) (hL : InNP L) :
    ∃ f : Complexity.Word → Complexity.Word, PolyTime f ∧
      ∀ x, BinaryFrame (f x) ∧ (L x ↔ WangTiling fiveTiles (f x)) := by
  obtain ⟨P, hP⟩ := CookLevinEmitter.inNP_emitter hL
  refine ⟨fun x => orT.run (encode ((stage2 P (boardG3 P)).emit
      (encode ((stage1 P).emit x (fun _ => x.length)))
      (fun _ => (encode ((stage1 P).emit x (fun _ => x.length))).length))), ?_, ?_⟩
  · exact polyTime_comp
      (f := fun x => encode ((stage2 P (boardG3 P)).emit
        (encode ((stage1 P).emit x (fun _ => x.length)))
        (fun _ => (encode ((stage1 P).emit x (fun _ => x.length))).length)))
      (g := orT.run) orT.polyTime (polyTime_two_stages (stage1 P) (boardG3 P |> stage2 P))
  · intro x
    show BinaryFrame (orT.run (encode ((stage2 P (boardG3 P)).emit
        (word1 P x) (fun _ => (word1 P x).length)))) ∧
      (L x ↔ WangTiling fiveTiles (orT.run (encode ((stage2 P (boardG3 P)).emit
        (word1 P x) (fun _ => (word1 P x).length)))))
    rw [stage2_emit P (boardG3 P) (word1 P x) (emit_length_le P x) (word1_length P x), boardG3]
    have henc := encodes_boardG (at1 (Ax P)) (.var 0) (at1 (Rx P)) (weE P) (word1 P x)
      (extend (P.emit x (fun _ => x.length)).length
        (extend x.length (fun _ => (word1 P x).length)))
      (by rw [weE_eval]; exact vW_pos P x.length)
    rw [at1_eval, at1_eval, weE_eval] at henc
    refine ⟨henc.binaryFrame, ?_⟩
    have hfacts := tableP_facts (P.emit x (fun _ => x.length)).length (vW P x.length)
      (bitsW (word1 P x) (vA P x.length) (P.emit x (fun _ => x.length)).length (vR P x.length)
        (vW P x.length))
    refine Iff.trans ?_ (wangTiling_iff_feasible _ hfacts.1 hfacts.2.1 hfacts.2.2 1 1
      (Nat.le_refl 1) (Nat.le_refl 1) _ henc).symm
    rw [← sweptTable_eq, ← swept_tableQ, feasible_swept_tableQ_iff, hP x, SAT_encode_iff]
    exact (sat_iff_bits _ _ (emit_var_lt P x) _ (bits_word1 P x)).symm

/-- **The tiling problem for the five Wang tiles is NP-hard.** -/
theorem fiveTiles_np_hard : NPHard (WangTiling fiveTiles) := by
  intro L hL
  obtain ⟨f, hf, h⟩ := fiveTiles_reduction L hL
  exact ⟨f, hf, fun x => (h x).2⟩

/-- **The tiling problem for the five Wang tiles `0000`, `0010`, `1110`, `1011` and `0101` is
NP-complete.** -/
theorem fiveTiles_np_complete : NPComplete (WangTiling fiveTiles) :=
  ⟨fiveTiles_inNP, fiveTiles_np_hard⟩

/-- **The tiling problem for the five Wang tiles is NP-hard for frames with the colors `0`
and `1`.** -/
theorem fiveTiles_binary_np_hard : NPHard (WangTilingBinary fiveTiles) := by
  intro L hL
  obtain ⟨f, hf, h⟩ := fiveTiles_reduction L hL
  exact ⟨f, hf, fun x => ⟨fun hx => ⟨(h x).1, (h x).2.mp hx⟩, fun hx => (h x).2.mpr hx.2⟩⟩

/-- **The tiling problem for the five Wang tiles is NP-complete for frames with the colors
`0` and `1`.** -/
theorem fiveTiles_binary_np_complete : NPComplete (WangTilingBinary fiveTiles) :=
  ⟨wangTilingBinary_inNP fiveTiles, fiveTiles_binary_np_hard⟩

end Tiling
