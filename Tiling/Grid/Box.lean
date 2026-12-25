module

public import Tiling.Grid.Rank
import Lean.Elab.Tactic.Omega

/-!
# Regions inside a box

A set of cells that lies strictly inside the box `[0, N]²` has a connected complement in the
grid if and only if its complement in the box is connected: the outer layer of the box is a
connected ring that avoids the set, and every cell outside the box is joined to this ring.
Consequently, such a set is a region if and only if it has a root and two tables of ranks, one
for its cells and one for the other cells of the box; the ranks decrease toward the root and
toward a corner of the box.
-/

@[expose] public section

namespace Tiling

/-- The box `[0, N]²`. -/
def InBox (N : Nat) (c : Cell) : Prop := 0 ≤ c.1 ∧ c.1 ≤ N ∧ 0 ≤ c.2 ∧ c.2 ≤ N

/-- The cells of the box `[0, N]²`. -/
def boxCells (N : Nat) : List Cell :=
  (List.range (N + 1)).flatMap
    (fun (x : Nat) => (List.range (N + 1)).map (fun (y : Nat) => ((x : Int), (y : Int))))

theorem mem_boxCells (N : Nat) (c : Cell) : c ∈ boxCells N ↔ InBox N c := by
  unfold boxCells InBox
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    dsimp only
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨c.1.toNat, by omega, c.2.toNat, by omega, ?_⟩
    have e1 : ((c.1.toNat : Nat) : Int) = c.1 := Int.toNat_of_nonneg h1
    have e2 : ((c.2.toNat : Nat) : Int) = c.2 := Int.toNat_of_nonneg h3
    rw [e1, e2]

theorem length_boxCells (N : Nat) : (boxCells N).length = (N + 1) * (N + 1) := by
  unfold boxCells
  have : ∀ (l : List Nat) (n : Nat),
      (l.flatMap (fun (x : Nat) =>
        (List.range n).map (fun (y : Nat) => ((x : Int), (y : Int))))).length = l.length * n := by
    intro l n
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_range,
        List.length_cons, Nat.succ_mul]
      omega
  rw [this]
  simp

/-- The nearest value to `x` in the interval `[0, N]`. -/
def clamp (N : Nat) (x : Int) : Int := if x < 0 then 0 else if (N : Int) < x then N else x

theorem clamp_cases (N : Nat) (x : Int) :
    (x < 0 ∧ clamp N x = 0) ∨ ((N : Int) < x ∧ clamp N x = N) ∨
      (0 ≤ x ∧ x ≤ N ∧ clamp N x = x) := by
  unfold clamp
  by_cases h1 : x < 0
  · exact Or.inl ⟨h1, by simp [h1]⟩
  · by_cases h2 : (N : Int) < x
    · exact Or.inr (Or.inl ⟨h2, by simp [h1, h2]⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, by simp [h1, h2]⟩)

section box

variable (S : Cell → Prop) (N : Nat)
  (hin : ∀ c, S c → 1 ≤ c.1 ∧ c.1 < N ∧ 1 ≤ c.2 ∧ c.2 < N)
include hin

/-- A cell of the outer layer of the box is joined to the corner within the complement of `S`
in the box. -/
theorem joined_ring (c : Cell) (hc : InBox N c)
    (hring : c.1 = 0 ∨ c.1 = N ∨ c.2 = 0 ∨ c.2 = N) :
    Joined (fun c => InBox N c ∧ ¬ S c) (0, 0) c := by
  obtain ⟨cx, cy⟩ := c
  unfold InBox at hc
  dsimp only at hc hring
  have hbox : ∀ c : Cell, InBox N c → (c.1 = 0 ∨ c.1 = N ∨ c.2 = 0 ∨ c.2 = N) →
      (InBox N c ∧ ¬ S c) := by
    intro c hc hr
    refine ⟨hc, fun hs => ?_⟩
    have := hin c hs
    omega
  -- walks along the four sides
  have east : ∀ (y : Int), (y = 0 ∨ y = N) → ∀ k : Nat, k ≤ N →
      Joined (fun c => InBox N c ∧ ¬ S c) (0, y) ((k : Int), y) := by
    intro y hy k hk
    have := joined_east (fun c => InBox N c ∧ ¬ S c) 0 y k (by
      intro i h1 h2
      apply hbox
      · unfold InBox; dsimp only; omega
      · dsimp only; omega)
    simpa using this
  have south : ∀ (x : Int), (x = 0 ∨ x = N) → ∀ k : Nat, k ≤ N →
      Joined (fun c => InBox N c ∧ ¬ S c) (x, 0) (x, (k : Int)) := by
    intro x hx k hk
    have := joined_south (fun c => InBox N c ∧ ¬ S c) x 0 k (by
      intro i h1 h2
      apply hbox
      · unfold InBox; dsimp only; omega
      · dsimp only; omega)
    simpa using this
  have ex : ((cx.toNat : Nat) : Int) = cx := Int.toNat_of_nonneg hc.1
  have ey : ((cy.toNat : Nat) : Int) = cy := Int.toNat_of_nonneg hc.2.2.1
  rcases hring with h | h | h | h
  · -- west side
    subst h
    have := south 0 (Or.inl rfl) cy.toNat (by omega)
    rw [ey] at this
    exact this
  · -- east side: along the north side, then down
    subst h
    have h1 := east 0 (Or.inl rfl) N (Nat.le_refl _)
    have h2 := south (N : Int) (Or.inr rfl) cy.toNat (by omega)
    rw [ey] at h2
    exact h1.trans h2
  · -- north side
    subst h
    have := east 0 (Or.inl rfl) cx.toNat (by omega)
    rw [ex] at this
    exact this
  · -- south side: down the west side, then along
    subst h
    have h1 := south 0 (Or.inl rfl) N (Nat.le_refl _)
    have h2 := east (N : Int) (Or.inr rfl) cx.toNat (by omega)
    rw [ex] at h2
    exact h1.trans h2

/-- If the complement of `S` in the grid is connected, every cell of the box outside `S` is
joined to the corner within the box. -/
theorem joined_corner_of_connected (hconn : Connected (fun c => ¬ S c)) (c : Cell)
    (hc : InBox N c) (hcS : ¬ S c) : Joined (fun c => InBox N c ∧ ¬ S c) (0, 0) c := by
  have h00 : ¬ S ((0, 0) : Cell) := by
    intro hs; have := hin _ hs; dsimp only at this; omega
  have hpath := hconn (0, 0) c h00 hcS
  have key : ∀ x, Joined (fun c => ¬ S c) (0, 0) x → InBox N x →
      Joined (fun c => InBox N c ∧ ¬ S c) (0, 0) x := by
    intro x hx
    induction hx with
    | refl => intro _; exact .refl _
    | @step d e path adj mem ih =>
      intro he
      by_cases hd : InBox N d
      · exact .step (ih hd) adj ⟨he, mem⟩
      · apply joined_ring S N hin e he
        unfold InBox at hd he
        unfold Adjacent at adj
        omega
  exact key c hpath hc

/-- If every cell of the box outside `S` is joined to the corner within the box, the
complement of `S` in the grid is connected. -/
theorem connected_compl_of_box
    (h : ∀ c, InBox N c → ¬ S c → Joined (fun c => InBox N c ∧ ¬ S c) (0, 0) c) :
    Connected (fun c => ¬ S c) := by
  have h00 : ¬ S ((0, 0) : Cell) := by
    intro hs; have := hin _ hs; dsimp only at this; omega
  apply connected_of_joined_root _ (0, 0) h00
  intro c hc
  obtain ⟨cx, cy⟩ := c
  have hout : ∀ c : Cell, ¬ InBox N c → ¬ S c := by
    intro c hc hs
    have := hin c hs
    exact hc ⟨by omega, by omega, by omega, by omega⟩
  -- clamp the cell into the box, then walk out along a row and a column
  have hbx := clamp_cases N cx
  have hby := clamp_cases N cy
  generalize clamp N cx = bx at hbx
  generalize clamp N cy = by' at hby
  have hb : InBox N (bx, by') := by unfold InBox; dsimp only; omega
  have hbS : ¬ S (bx, by') := by
    intro hs
    have := hin _ hs
    dsimp only at this
    rcases hbx with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩
    · omega
    · omega
    · rcases hby with ⟨_, e'⟩ | ⟨_, e'⟩ | ⟨_, _, e'⟩
      · omega
      · omega
      · rw [e, e'] at hs; exact hc hs
  have h1 := (h (bx, by') hb hbS).mono (fun _ h => h.2)
  have h2 : Joined (fun c => ¬ S c) (bx, by') (cx, by') := by
    rcases hbx with ⟨hlt, e⟩ | ⟨hgt, e⟩ | ⟨_, _, e⟩
    · have hk : (((-cx).toNat : Nat) : Int) = -cx := Int.toNat_of_nonneg (by omega)
      have := joined_west (fun c => ¬ S c) bx by' (-cx).toNat (by
        intro i h1 h2
        apply hout
        unfold InBox; dsimp only
        omega)
      have e2 : bx - -cx = cx := by omega
      rw [hk, e2] at this
      exact this
    · have hk : (((cx - N).toNat : Nat) : Int) = cx - N := Int.toNat_of_nonneg (by omega)
      have := joined_east (fun c => ¬ S c) bx by' (cx - N).toNat (by
        intro i h1 h2
        apply hout
        unfold InBox; dsimp only
        omega)
      have e2 : bx + (cx - N) = cx := by omega
      rw [hk, e2] at this
      exact this
    · rw [e]; exact .refl _
  have h3 : Joined (fun c => ¬ S c) (cx, by') (cx, cy) := by
    rcases hby with ⟨hlt, e⟩ | ⟨hgt, e⟩ | ⟨_, _, e⟩
    · have hk : (((-cy).toNat : Nat) : Int) = -cy := Int.toNat_of_nonneg (by omega)
      have := joined_north (fun c => ¬ S c) cx by' (-cy).toNat (by
        intro i h1 h2
        apply hout
        unfold InBox; dsimp only
        omega)
      have e2 : by' - -cy = cy := by omega
      rw [hk, e2] at this
      exact this
    · have hk : (((cy - N).toNat : Nat) : Int) = cy - N := Int.toNat_of_nonneg (by omega)
      have := joined_south (fun c => ¬ S c) cx by' (cy - N).toNat (by
        intro i h1 h2
        apply hout
        unfold InBox; dsimp only
        omega)
      have e2 : by' + (cy - N) = cy := by omega
      rw [hk, e2] at this
      exact this
    · rw [e]; exact .refl _
  exact (h1.trans h2).trans h3

/-- **A region inside a box, from ranks.** A set strictly inside the box `[0, N]²` is a region
if it has a root, ranks for its cells that decrease toward the root, and ranks for the other
cells of the box that decrease toward the corner `(0, 0)`. -/
theorem isRegion_of_ranks (r : Cell) (hr : S r) (rankS rankC : Cell → Nat)
    (hS : ∀ c, S c → c ≠ r → ∃ c', S c' ∧ Adjacent c' c ∧ rankS c' < rankS c)
    (hC : ∀ c, InBox N c → ¬ S c → c ≠ (0, 0) →
      ∃ c', InBox N c' ∧ ¬ S c' ∧ Adjacent c' c ∧ rankC c' < rankC c) : IsRegion S := by
  have hSbox : ∀ c, S c → InBox N c := by
    intro c hc
    have := hin c hc
    exact ⟨by omega, by omega, by omega, by omega⟩
  refine ⟨⟨r, hr⟩, ⟨boxCells N, fun c hc => (mem_boxCells N c).mpr (hSbox c hc)⟩,
    connected_of_rank S r hr rankS hS, ?_⟩
  apply connected_compl_of_box S N hin
  intro c hc hcS
  apply joined_root_of_rank (fun c => InBox N c ∧ ¬ S c) (0, 0) rankC _ c ⟨hc, hcS⟩
  intro c hc hc0
  obtain ⟨c', hb, hs, adj, hlt⟩ := hC c hc.1 hc.2 hc0
  exact ⟨c', ⟨hb, hs⟩, adj, hlt⟩

/-- **Ranks of a region inside a box.** A region strictly inside the box `[0, N]²` has a root
and ranks as in `isRegion_of_ranks`, all of them at most `(N + 1)²`. -/
theorem exists_ranks_of_isRegion (h : IsRegion S) :
    ∃ r, S r ∧ ∃ rankS rankC : Cell → Nat,
      (∀ c, rankS c ≤ (N + 1) * (N + 1)) ∧ (∀ c, rankC c ≤ (N + 1) * (N + 1)) ∧
      (∀ c, S c → c ≠ r → ∃ c', S c' ∧ Adjacent c' c ∧ rankS c' < rankS c) ∧
      (∀ c, InBox N c → ¬ S c → c ≠ (0, 0) →
        ∃ c', InBox N c' ∧ ¬ S c' ∧ Adjacent c' c ∧ rankC c' < rankC c) := by
  have hSbox : ∀ c, S c → InBox N c := by
    intro c hc
    have := hin c hc
    exact ⟨by omega, by omega, by omega, by omega⟩
  have h00 : ¬ S ((0, 0) : Cell) := by
    intro hs; have := hin _ hs; dsimp only at this; omega
  obtain ⟨⟨r, hr⟩, _, hconn, hcompl⟩ := h
  refine ⟨r, hr, ?_⟩
  classical
  -- ranks for the cells of `S`
  obtain ⟨rankS, hbS, hS⟩ := exists_rank ((boxCells N).filter (fun c => decide (S c))) S
    (by
      intro c
      rw [List.mem_filter, mem_boxCells]
      constructor
      · intro hc; exact ⟨hSbox c hc, by simpa using hc⟩
      · intro hc; simpa using hc.2)
    r hr (fun c hc => hconn r c hr hc)
  -- ranks for the other cells of the box
  obtain ⟨rankC, hbC, hC⟩ := exists_rank ((boxCells N).filter (fun c => decide (¬ S c)))
    (fun c => InBox N c ∧ ¬ S c)
    (by
      intro c
      rw [List.mem_filter, mem_boxCells]
      constructor
      · intro hc; exact ⟨hc.1, by simpa using hc.2⟩
      · intro hc; exact ⟨hc.1, by simpa using hc.2⟩)
    (0, 0) ⟨by unfold InBox; dsimp only; omega, h00⟩
    (fun c hc => joined_corner_of_connected S N hin hcompl c hc.1 hc.2)
  have hlen : ∀ p : Cell → Bool, ((boxCells N).filter p).length ≤ (N + 1) * (N + 1) := by
    intro p
    rw [← length_boxCells]
    exact List.length_filter_le _ _
  refine ⟨rankS, rankC, fun c => Nat.le_trans (hbS c) (hlen _),
    fun c => Nat.le_trans (hbC c) (hlen _), hS, ?_⟩
  intro c hc hcS hc0
  obtain ⟨c', hc', adj, hlt⟩ := hC c ⟨hc, hcS⟩ hc0
  exact ⟨c', hc'.1, hc'.2, adj, hlt⟩

end box

end Tiling
