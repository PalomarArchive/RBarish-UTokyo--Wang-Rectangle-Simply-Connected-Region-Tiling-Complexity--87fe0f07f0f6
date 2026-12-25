module

public import Tiling.Rect2.MachGMaxE
public import Tiling.Rect2.MachGMis
import Lean.Elab.Tactic.Omega

/-!
# Virtual codes are the codes of the reflected and exchanged labels

The reflection `y ↦ -y` inverts the vertical syllables of a label (`FP.flip false`), and the
exchange of the coordinates exchanges the kinds of the syllables (`FP.swap`). On the codes of
the syllables these maps are the code maps `cmap` of the frames `0` (reflection), `1`
(exchange) and `3` (exchange, then reflection); the frame `2` keeps the codes. Hence the virtual
codes of the labels of a walk are the codes of the labels in the frame (`codeAt_flip`,
`codeAt_swap`, `codeAt_flip_swap`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

variable {m s : Nat}

theorem codeAt_map_of {p q : Nat} {g : FP m s} {g' : FP p q} (f : Bool × Nat → Bool × Nat)
    (hw : g'.word = g.word.map f) {d : Nat}
    (hf : ∀ x : Bool × Nat, 0 < x.2 → x.2 < per m s x.1 →
      sylCode p (f x) = cmap m s d (sylCode m x)) (j : Nat) :
    codeAt g' j = (codeAt g j).map (cmap m s d) := by
  unfold codeAt
  rw [hw, ← List.map_reverse, List.getElem?_map]
  cases h : g.word.reverse[j]? with
  | none => rfl
  | some x =>
    have hx : x ∈ g.word := List.mem_reverse.mp (List.mem_of_getElem? h)
    have hb := red_mem g.red x hx
    simp only [Option.map_some]
    rw [hf x hb.1 hb.2]

/-- **The codes of the reflected label.** -/
theorem codeAt_flip (g : FP m s) (j : Nat) :
    codeAt (FP.flip false g) j = (codeAt g j).map (cmap m s 0) := by
  refine codeAt_map_of _ rfl (fun x h1 h2 => ?_) j
  obtain ⟨k, e⟩ := x
  cases k with
  | true =>
    simp only [per] at h2
    show sylCode m (if true = false then _ else (true, e)) = _
    unfold sylCode cmap
    simp [h2]
  | false =>
    simp only [per] at h2
    have h3 : ¬ m + e < m := by omega
    show sylCode m (if false = false then (false, per m s false - e) else (false, e)) = _
    unfold sylCode cmap
    simp [h3, per] <;> omega

/-- **The codes of the exchanged label.** -/
theorem codeAt_swap (g : FP m s) (j : Nat) :
    codeAt (FP.swap g) j = (codeAt g j).map (cmap m s 1) := by
  refine codeAt_map_of _ rfl (fun x h1 h2 => ?_) j
  obtain ⟨k, e⟩ := x
  cases k with
  | true =>
    simp only [per] at h2
    show sylCode s (false, e) = _
    unfold sylCode cmap
    simp [h2]
  | false =>
    simp only [per] at h2
    have h3 : ¬ m + e < m := by omega
    show sylCode s (true, e) = _
    unfold sylCode cmap
    simp [h3]

/-- **The codes of the exchanged and reflected label.** -/
theorem codeAt_flip_swap (g : FP m s) (j : Nat) :
    codeAt (FP.flip false (FP.swap g)) j = (codeAt g j).map (cmap m s 3) := by
  rw [codeAt_flip, codeAt_swap]
  cases h : codeAt g j with
  | none => rfl
  | some c =>
    have hb := codeAt_bound h
    simp only [Option.map_some, Option.some.injEq]
    unfold cmap
    by_cases hc : c < m
    · have h4 : ¬ s + c < s := by omega
      simp [hc, h4] <;> omega
    · have h4 : c - m < s := by omega
      simp [hc, h4]

/-- The frame `2` keeps the codes. -/
theorem cmap_two (p q c : Nat) : cmap p q 2 c = c := by
  unfold cmap; simp

end Tiling.Rect2
