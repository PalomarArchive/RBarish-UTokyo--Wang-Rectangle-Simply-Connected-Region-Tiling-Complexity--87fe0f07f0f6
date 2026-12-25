module

public import Tiling.Wang4.MsgAutCorrect
import Lean.Elab.Tactic.Omega

/-!
# Messages as layered automata: bounds on the states

The states of the message automata are bounded by the number of lines of the region in the
direction away from the receiving row: a state is `0` or one more than a state of the automaton
of the next row in this direction. Precisely, for a set of cells in the lines `1 ≤ y < L` and a
frame with the colors `0` and `1` on the boundary edges (`abound_of_holds`):

* in a checked scan of the line `y`, the state of the north side is at most `y - 1` and the state
  of the south side at most `L - y - 1`;
* the states of a message toward the south (a chain of rows going north) are at most `y`, and of
  a message toward the north at most `L - y`;
* all horizontal colors and labels are `0` or `1`.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo

/-- The bounds of the facts, for the lines `1 ≤ y < L`. -/
def ABound (L : Int) : ADesc → Prop
  | .gpre c qN qS a => (qN : Int) + 1 ≤ c.2 ∧ (qS : Int) + c.2 + 1 ≤ L ∧ a ≤ 1 ∧
      1 ≤ c.1 ∧ c.1 ≤ L ∧ 1 ≤ c.2 ∧ c.2 < L
  | .gsuf c qN qS a => (qN : Int) + 1 ≤ c.2 ∧ (qS : Int) + c.2 + 1 ≤ L ∧ a ≤ 1 ∧
      1 ≤ c.1 ∧ c.1 ≤ L ∧ 1 ≤ c.2 ∧ c.2 < L
  | .fpre v c q a => (v = .south → (q : Int) + 1 ≤ c.2) ∧ (v = .north → (q : Int) + c.2 + 1 ≤ L) ∧
      a ≤ 1 ∧ IsVert v ∧ 1 ≤ c.1 ∧ c.1 ≤ L ∧ 1 ≤ c.2 ∧ c.2 < L
  | .fsuf v c q a => (v = .south → (q : Int) + 1 ≤ c.2) ∧ (v = .north → (q : Int) + c.2 + 1 ≤ L) ∧
      a ≤ 1 ∧ IsVert v ∧ 1 ≤ c.1 ∧ c.1 ≤ L ∧ 1 ≤ c.2 ∧ c.2 < L
  | .tr v c j j' b => (v = .south → (j : Int) ≤ c.2 ∧ (j' : Int) ≤ c.2) ∧
      (v = .north → (j : Int) + c.2 ≤ L ∧ (j' : Int) + c.2 ≤ L) ∧ b ≤ 1 ∧ IsVert v ∧
      1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L

theorem num_le (a q : Nat) : num a q ≤ q + 1 := by
  unfold num
  split <;> omega

section Bound

variable {T : List WangTile} {S : Cell → Prop} {frame : Cell → Side → Nat} {L : Int}

/-- The bound of the state reached by a checked step on the north side. -/
theorem stepN_bound {c : Cell} {q b q' : Nat} {r : Option ADesc}
    (h : SideStep S frame .north c false q b q' r)
    (hr : ∀ d, r = some d → ABound L d) (hc : 1 ≤ c.2) :
    (q : Int) + 1 ≤ c.2 ∧ (q' : Int) + 1 ≤ c.2 := by
  rcases h with ⟨-, rfl, rfl, -, -⟩ | ⟨-, -, rfl⟩ | ⟨-, hf, -⟩
  · exact ⟨by omega, by omega⟩
  · obtain ⟨hb1, -⟩ := hr _ rfl
    have e : (neighbor c Side.north).2 = c.2 - 1 := rfl
    have h1 := hb1 rfl
    omega
  · cases hf

/-- The bound of the state reached by a checked step on the south side. -/
theorem stepS_bound {c : Cell} {q b q' : Nat} {r : Option ADesc}
    (h : SideStep S frame .south c false q b q' r)
    (hr : ∀ d, r = some d → ABound L d) (hc : c.2 < L) :
    (q : Int) + c.2 + 1 ≤ L ∧ (q' : Int) + c.2 + 1 ≤ L := by
  rcases h with ⟨-, rfl, rfl, -, -⟩ | ⟨-, -, rfl⟩ | ⟨-, hf, -⟩
  · exact ⟨by omega, by omega⟩
  · obtain ⟨-, hb2, -⟩ := hr _ rfl
    have e : (neighbor c Side.south).2 = c.2 + 1 := rfl
    have h1 := hb2 rfl
    omega
  · cases hf

/-- **The bounds of the facts.** -/
theorem abound_of_holds (hbin : ∀ t ∈ T, IsBinary t)
    (hS : ∀ c, S c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L)
    (hframe : ∀ c s, S c → ¬ S (neighbor c s) → frame c s ≤ 1) {d : ADesc}
    (h : AHolds T S frame d) : ABound L d := by
  have tb : ∀ t ∈ T, ∀ s, t.color s ≤ 1 := fun t ht s => by
    obtain ⟨h1, h2, h3, h4⟩ := hbin t ht
    cases s
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  have ex : ∀ c : Cell, (neighbor c .east).1 = c.1 + 1 := fun _ => rfl
  have ey : ∀ c : Cell, (neighbor c .east).2 = c.2 := fun _ => rfl
  induction h with
  | @gpre_start c hc hw =>
    have := hS c hc
    exact ⟨by omega, by omega, hframe c .west hc hw, by omega, by omega, by omega, by omega⟩
  | @gpre_step c qN qS a qN' qS' t rN rS _ hc ht hw sN sS _ _ ih ihN ihS =>
    have hcS := hS c hc
    have bN := stepN_bound sN ihN (by omega)
    have bS := stepS_bound sS ihS (by omega)
    have e1 := ex c
    have e2 := ey c
    exact ⟨by omega, by omega, tb t ht .east, by omega, by omega, by omega, by omega⟩
  | @gsuf_end c hc hw =>
    have := hS _ hw
    have e1 : (neighbor c .west).1 = c.1 - 1 := rfl
    have e2 : (neighbor c .west).2 = c.2 := rfl
    have hc' : neighbor (neighbor c .west) .east = c := Prod.ext (Int.sub_add_cancel c.1 1) rfl
    have hf := hframe _ .east hw (by rw [hc']; exact hc)
    exact ⟨by omega, by omega, hf, by omega, by omega, by omega, by omega⟩
  | @gsuf_step c qN qS qN' qS' t rN rS _ hc ht sN sS _ _ ih ihN ihS =>
    have hcS := hS c hc
    have bN := stepN_bound sN ihN (by omega)
    have bS := stepS_bound sS ihS (by omega)
    exact ⟨bN.1, bS.1, tb t ht .west, by omega, by omega, by omega, by omega⟩
  | @fpre_start v c qN qS a hv _ hc hn hst h0 ih =>
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := ih
    rcases hv with rfl | rfl
    · exact ⟨nofun, fun _ => g2, g3, Or.inl rfl, g4, g5, g6, g7⟩
    · exact ⟨fun _ => g1, nofun, g3, Or.inr rfl, g4, g5, g6, g7⟩
  | @fpre_step v c q a q' t r _ hv hc hn hne ht hw sw _ ih ihr =>
    have hcS := hS c hc
    have e1 := ex c
    have e2 := ey c
    rcases hv with rfl | rfl
    · have b := stepS_bound sw ihr (by omega)
      exact ⟨nofun, fun _ => by omega, tb t ht .east, Or.inl rfl, by omega, by omega, by omega,
        by omega⟩
    · have b := stepN_bound sw ihr (by omega)
      exact ⟨fun _ => by omega, nofun, tb t ht .east, Or.inr rfl, by omega, by omega, by omega,
        by omega⟩
  | @fsuf_end v c qN qS a hv _ hc hn he h0 ih =>
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := ih
    rcases hv with rfl | rfl
    · exact ⟨nofun, fun _ => g2, g3, Or.inl rfl, g4, g5, g6, g7⟩
    · exact ⟨fun _ => g1, nofun, g3, Or.inr rfl, g4, g5, g6, g7⟩
  | @fsuf_step v c q q' t r _ hv hc hn ht sw _ ih ihr =>
    have hcS := hS c hc
    rcases hv with rfl | rfl
    · have b := stepS_bound sw ihr (by omega)
      exact ⟨nofun, fun _ => b.1, tb t ht .west, Or.inl rfl, by omega, by omega, by omega,
        by omega⟩
    · have b := stepN_bound sw ihr (by omega)
      exact ⟨fun _ => b.1, nofun, tb t ht .west, Or.inr rfl, by omega, by omega, by omega,
        by omega⟩
  | @tr v c q a q' j j' t r hv _ hc hn ht hw sw _ _ hj hj' ihp ihr _ =>
    have hcS := hS c hc
    obtain ⟨p1, p2, -⟩ := ihp
    have nq := num_le a q
    have nq' := num_le t.east q'
    have hj1 : j ≤ q + 1 := by
      by_cases hs : IStart S v c
      · have := hj.1 hs; omega
      · have := hj.2 hs; omega
    have hj2 : j' ≤ q' + 1 := by
      by_cases he : IEnd S v c
      · have := hj'.1 he; omega
      · have := hj'.2 he; omega
    rcases hv with rfl | rfl
    · have b := stepS_bound sw ihr (by omega)
      have := p2 rfl
      exact ⟨nofun, fun _ => ⟨by omega, by omega⟩, tb t ht .north, Or.inl rfl,
        by omega, by omega, by omega, by omega⟩
    · have b := stepN_bound sw ihr (by omega)
      have := p1 rfl
      exact ⟨fun _ => ⟨by omega, by omega⟩, nofun, tb t ht .south, Or.inr rfl,
        by omega, by omega, by omega, by omega⟩

end Bound

end Tiling.Wang4
