module

public import Tiling.Grid.Box
import Lean.Elab.Tactic.Omega

/-!
# Certificates of regions

The set of cells that a word describes lies strictly inside the box `[0, N]²`, where `N` is
the length of the word. It is a region if and only if it has a certificate: a root in the
set and, for every other cell of the box except the corner `(0, 0)`, a direction and a rank
such that the neighbor in this direction is a cell of the box of the same kind (in the set
or outside it) with a smaller rank.
-/

@[expose] public section

namespace Tiling

/-- The bit of the cell `(x, y)` in the word `u`. -/
def cellBit (u : List Bool) (x y : Nat) : Bool :=
  decide (1 ≤ x ∧ 1 ≤ y ∧ u[2 * pair x y]? = some true)

theorem wordCells_natCast (u : List Bool) (x y : Nat) :
    wordCells u ((x : Int), (y : Int)) ↔ cellBit u x y = true := by
  unfold wordCells cellBit
  simp only [Int.toNat_natCast, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩

theorem pair_ge (a b : Nat) : a + b ≤ pair a b := by
  unfold pair
  have := Nat.le_mul_self (a + b)
  omega

/-- The cells of a word lie strictly inside the box whose side is the length of the word. -/
theorem wordCells_bound (u : List Bool) (c : Cell) (h : wordCells u c) :
    1 ≤ c.1 ∧ c.1 < u.length ∧ 1 ≤ c.2 ∧ c.2 < u.length := by
  obtain ⟨h1, h2, h3⟩ := h
  have hlt : 2 * pair c.1.toNat c.2.toNat < u.length := by
    rcases List.getElem?_eq_some_iff.mp h3 with ⟨hlt, _⟩
    exact hlt
  have := pair_ge c.1.toNat c.2.toNat
  omega

/-- The cell `(px, py)` is the neighbor of `(x, y)` in the direction `d`: `0` is north, `1`
east, `2` south and `3` west. -/
def IsParent (d x y px py : Nat) : Prop :=
  (d = 0 ∧ px = x ∧ py + 1 = y) ∨ (d = 1 ∧ px = x + 1 ∧ py = y) ∨
    (d = 2 ∧ px = x ∧ py = y + 1) ∨ (d = 3 ∧ px + 1 = x ∧ py = y)

/-- The local condition of a certificate at the cell `(x, y)`: the neighbor in the direction
`dir x y` lies in the box, is of the same kind, and has a smaller rank. -/
def ParentOK (N : Nat) (inS : Nat → Nat → Bool) (dir rank : Nat → Nat → Nat) (x y : Nat) : Prop :=
  ∃ px py, px ≤ N ∧ py ≤ N ∧ IsParent (dir x y) x y px py ∧ inS px py = inS x y ∧
    rank px py < rank x y

/-- The local condition of a certificate, written out for the four directions. -/
theorem parentOK_iff (N : Nat) (inS : Nat → Nat → Bool) (dir rank : Nat → Nat → Nat)
    (x y : Nat) :
    ParentOK N inS dir rank x y ↔
      dir x y ≤ 3 ∧
      (dir x y = 0 → 1 ≤ y ∧ (inS x (y - 1) = inS x y ∧ x ≤ N ∧ y - 1 ≤ N ∧
        rank x (y - 1) < rank x y)) ∧
      (dir x y = 1 → (inS (x + 1) y = inS x y ∧ x + 1 ≤ N ∧ y ≤ N ∧
        rank (x + 1) y < rank x y)) ∧
      (dir x y = 2 → (inS x (y + 1) = inS x y ∧ x ≤ N ∧ y + 1 ≤ N ∧
        rank x (y + 1) < rank x y)) ∧
      (dir x y = 3 → 1 ≤ x ∧ (inS (x - 1) y = inS x y ∧ x - 1 ≤ N ∧ y ≤ N ∧
        rank (x - 1) y < rank x y)) := by
  constructor
  · rintro ⟨px, py, hpx, hpy, hpar, hsame, hlt⟩
    unfold IsParent at hpar
    rcases hpar with ⟨hd, e1, e2⟩ | ⟨hd, e1, e2⟩ | ⟨hd, e1, e2⟩ | ⟨hd, e1, e2⟩
    · have e3 : y - 1 = py := by omega
      subst e1
      refine ⟨by omega, fun _ => ?_, fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
      rw [e3]
      exact ⟨by omega, hsame, hpx, hpy, hlt⟩
    · subst e1 e2
      exact ⟨by omega, fun h => absurd h (by omega), fun _ => ⟨hsame, hpx, hpy, hlt⟩,
        fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · subst e1 e2
      exact ⟨by omega, fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun _ => ⟨hsame, hpx, hpy, hlt⟩, fun h => absurd h (by omega)⟩
    · have e3 : x - 1 = px := by omega
      subst e2
      refine ⟨by omega, fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => ?_⟩
      rw [e3]
      exact ⟨by omega, hsame, hpx, hpy, hlt⟩
  · rintro ⟨hd, h0, h1, h2, h3⟩
    have hcases : dir x y = 0 ∨ dir x y = 1 ∨ dir x y = 2 ∨ dir x y = 3 := by omega
    rcases hcases with h | h | h | h
    · obtain ⟨hy, hs, hx', hy', hl⟩ := h0 h
      exact ⟨x, y - 1, hx', hy', Or.inl ⟨h, rfl, by omega⟩, hs, hl⟩
    · obtain ⟨hs, hx', hy', hl⟩ := h1 h
      exact ⟨x + 1, y, hx', hy', Or.inr (Or.inl ⟨h, rfl, rfl⟩), hs, hl⟩
    · obtain ⟨hs, hx', hy', hl⟩ := h2 h
      exact ⟨x, y + 1, hx', hy', Or.inr (Or.inr (Or.inl ⟨h, rfl, rfl⟩)), hs, hl⟩
    · obtain ⟨hx, hs, hx', hy', hl⟩ := h3 h
      exact ⟨x - 1, y, hx', hy', Or.inr (Or.inr (Or.inr ⟨h, by omega, rfl⟩)), hs, hl⟩

/-- A certificate of a region inside the box `[0, N]²`: the root `(rx, ry)` is in the set, and
the local condition holds at every cell of the box other than the root and the corner. -/
structure RegionCert (N : Nat) (inS : Nat → Nat → Bool) (rx ry : Nat)
    (dir rank : Nat → Nat → Nat) : Prop where
  root : inS rx ry = true
  parent : ∀ x y, x ≤ N → y ≤ N → ¬ (x = rx ∧ y = ry) → ¬ (x = 0 ∧ y = 0) →
    ParentOK N inS dir rank x y

/-- A certificate depends on the directions and ranks only inside the box. -/
theorem RegionCert.congr {N : Nat} {inS : Nat → Nat → Bool} {rx ry : Nat}
    {dir rank dir' rank' : Nat → Nat → Nat}
    (hd : ∀ a b, a ≤ N → b ≤ N → dir' a b = dir a b)
    (hr : ∀ a b, a ≤ N → b ≤ N → rank' a b = rank a b)
    (h : RegionCert N inS rx ry dir rank) : RegionCert N inS rx ry dir' rank' := by
  refine ⟨h.root, fun x y hx hy hroot h0 => ?_⟩
  obtain ⟨px, py, hpx, hpy, hpar, hsame, hlt⟩ := h.parent x y hx hy hroot h0
  refine ⟨px, py, hpx, hpy, ?_, hsame, ?_⟩
  · rw [hd x y hx hy]; exact hpar
  · rw [hr px py hpx hpy, hr x y hx hy]; exact hlt

section cert

variable (S : Cell → Prop) (N : Nat) (inS : Nat → Nat → Bool)
  (hS : ∀ x y : Nat, S ((x : Int), (y : Int)) ↔ inS x y = true)
  (hin : ∀ c, S c → 1 ≤ c.1 ∧ c.1 < N ∧ 1 ≤ c.2 ∧ c.2 < N)
include hS hin

/-- A set with a certificate is a region. -/
theorem isRegion_of_regionCert {rx ry : Nat} {dir rank : Nat → Nat → Nat}
    (h : RegionCert N inS rx ry dir rank) : IsRegion S := by
  apply isRegion_of_ranks S N hin ((rx : Int), (ry : Int)) ((hS rx ry).mpr h.root)
    (fun c => rank c.1.toNat c.2.toNat) (fun c => rank c.1.toNat c.2.toNat)
  · rintro ⟨cx, cy⟩ hc hne
    have hb := hin _ hc
    dsimp only at hb
    obtain ⟨x, rfl⟩ : ∃ x : Nat, cx = (x : Int) := ⟨cx.toNat, by omega⟩
    obtain ⟨y, rfl⟩ : ∃ y : Nat, cy = (y : Int) := ⟨cy.toNat, by omega⟩
    have hxy : inS x y = true := (hS x y).mp hc
    obtain ⟨px, py, _, _, hpar, hsame, hlt⟩ := h.parent x y (by omega) (by omega)
      (by rintro ⟨rfl, rfl⟩; exact hne rfl) (by omega)
    refine ⟨((px : Int), (py : Int)), (hS px py).mpr (by rw [hsame, hxy]), ?_, ?_⟩
    · unfold IsParent at hpar
      unfold Adjacent
      dsimp only
      omega
    · simpa using hlt
  · rintro ⟨cx, cy⟩ hb hc hne
    unfold InBox at hb
    dsimp only at hb
    obtain ⟨x, rfl⟩ : ∃ x : Nat, cx = (x : Int) := ⟨cx.toNat, by omega⟩
    obtain ⟨y, rfl⟩ : ∃ y : Nat, cy = (y : Int) := ⟨cy.toNat, by omega⟩
    have hxy : ¬ inS x y = true := fun h' => hc ((hS x y).mpr h')
    obtain ⟨px, py, hpx, hpy, hpar, hsame, hlt⟩ := h.parent x y (by omega) (by omega)
      (by rintro ⟨rfl, rfl⟩; exact hxy h.root)
      (by rintro ⟨rfl, rfl⟩; exact hne rfl)
    refine ⟨((px : Int), (py : Int)), ?_, ?_, ?_, ?_⟩
    · unfold InBox; dsimp only; omega
    · intro h'; exact hxy (by rw [← hsame]; exact (hS px py).mp h')
    · unfold IsParent at hpar
      unfold Adjacent
      dsimp only
      omega
    · simpa using hlt

/-- A region has a certificate, with directions at most `3` and ranks at most `(N + 1)²`. -/
theorem exists_regionCert (h : IsRegion S) :
    ∃ rx ry dir rank, RegionCert N inS rx ry dir rank ∧ (∀ x y, dir x y ≤ 3) ∧
      (∀ x y, rank x y ≤ (N + 1) * (N + 1)) := by
  obtain ⟨⟨rcx, rcy⟩, hr, rankS, rankC, hbS, hbC, hS', hC'⟩ := exists_ranks_of_isRegion S N hin h
  have hrb := hin _ hr
  dsimp only at hrb
  obtain ⟨rx, rfl⟩ : ∃ x : Nat, rcx = (x : Int) := ⟨rcx.toNat, by omega⟩
  obtain ⟨ry, rfl⟩ : ∃ y : Nat, rcy = (y : Int) := ⟨rcy.toNat, by omega⟩
  let rank : Nat → Nat → Nat := fun x y =>
    if inS x y = true then rankS ((x : Int), (y : Int)) else rankC ((x : Int), (y : Int))
  have hdir : ∀ p : Nat × Nat, ∃ d, d ≤ 3 ∧ (p.1 ≤ N → p.2 ≤ N → ¬ (p.1 = rx ∧ p.2 = ry) →
      ¬ (p.1 = 0 ∧ p.2 = 0) → ∃ px py, px ≤ N ∧ py ≤ N ∧ IsParent d p.1 p.2 px py ∧
        inS px py = inS p.1 p.2 ∧ rank px py < rank p.1 p.2) := by
    rintro ⟨x, y⟩
    dsimp only
    by_cases hx : x ≤ N
    · by_cases hy : y ≤ N
      · by_cases hroot : x = rx ∧ y = ry
        · exact ⟨0, by omega, fun _ _ h' _ => absurd hroot h'⟩
        · by_cases h0 : x = 0 ∧ y = 0
          · exact ⟨0, by omega, fun _ _ _ h' => absurd h0 h'⟩
          · -- the cell has a neighbor of smaller rank
            have key : ∃ d px py, d ≤ 3 ∧ px ≤ N ∧ py ≤ N ∧ IsParent d x y px py ∧
                inS px py = inS x y ∧ rank px py < rank x y := by
              by_cases hxy : inS x y = true
              · obtain ⟨⟨qx, qy⟩, hq, adj, hlt⟩ := hS' ((x : Int), (y : Int)) ((hS x y).mpr hxy)
                  (by
                    intro heq
                    have h1 := congrArg Prod.fst heq
                    have h2 := congrArg Prod.snd heq
                    dsimp only at h1 h2
                    exact hroot ⟨by omega, by omega⟩)
                have hqb := hin _ hq
                dsimp only at hqb
                obtain ⟨px, rfl⟩ : ∃ a : Nat, qx = (a : Int) := ⟨qx.toNat, by omega⟩
                obtain ⟨py, rfl⟩ : ∃ a : Nat, qy = (a : Int) := ⟨qy.toNat, by omega⟩
                have hpxy : inS px py = true := (hS px py).mp hq
                have hr1 : rank px py = rankS ((px : Int), (py : Int)) := ite_eq_left hpxy
                have hr2 : rank x y = rankS ((x : Int), (y : Int)) := ite_eq_left hxy
                unfold Adjacent at adj
                dsimp only at adj
                unfold IsParent
                rcases adj with ⟨a1, a2 | a2⟩ | ⟨a1, a2 | a2⟩
                · exact ⟨0, px, py, by omega, by omega, by omega, by omega,
                    by rw [hpxy, hxy], by rw [hr1, hr2]; exact hlt⟩
                · exact ⟨2, px, py, by omega, by omega, by omega, by omega,
                    by rw [hpxy, hxy], by rw [hr1, hr2]; exact hlt⟩
                · exact ⟨3, px, py, by omega, by omega, by omega, by omega,
                    by rw [hpxy, hxy], by rw [hr1, hr2]; exact hlt⟩
                · exact ⟨1, px, py, by omega, by omega, by omega, by omega,
                    by rw [hpxy, hxy], by rw [hr1, hr2]; exact hlt⟩
              · obtain ⟨⟨qx, qy⟩, hqb, hq, adj, hlt⟩ := hC' ((x : Int), (y : Int))
                  (by unfold InBox; dsimp only; omega) (fun h' => hxy ((hS x y).mp h'))
                  (by
                    intro heq
                    have h1 := congrArg Prod.fst heq
                    have h2 := congrArg Prod.snd heq
                    dsimp only at h1 h2
                    exact h0 ⟨by omega, by omega⟩)
                unfold InBox at hqb
                dsimp only at hqb
                obtain ⟨px, rfl⟩ : ∃ a : Nat, qx = (a : Int) := ⟨qx.toNat, by omega⟩
                obtain ⟨py, rfl⟩ : ∃ a : Nat, qy = (a : Int) := ⟨qy.toNat, by omega⟩
                have hpxy : ¬ inS px py = true := fun h' => hq ((hS px py).mpr h')
                have hsame : inS px py = inS x y := by
                  cases h1 : inS px py <;> cases h2 : inS x y <;> simp_all
                have hr1 : rank px py = rankC ((px : Int), (py : Int)) := ite_eq_right hpxy
                have hr2 : rank x y = rankC ((x : Int), (y : Int)) := ite_eq_right hxy
                unfold Adjacent at adj
                dsimp only at adj
                unfold IsParent
                rcases adj with ⟨a1, a2 | a2⟩ | ⟨a1, a2 | a2⟩
                · exact ⟨0, px, py, by omega, by omega, by omega, by omega, hsame,
                    by rw [hr1, hr2]; exact hlt⟩
                · exact ⟨2, px, py, by omega, by omega, by omega, by omega, hsame,
                    by rw [hr1, hr2]; exact hlt⟩
                · exact ⟨3, px, py, by omega, by omega, by omega, by omega, hsame,
                    by rw [hr1, hr2]; exact hlt⟩
                · exact ⟨1, px, py, by omega, by omega, by omega, by omega, hsame,
                    by rw [hr1, hr2]; exact hlt⟩
            obtain ⟨d, px, py, hd, h1, h2, h3, h4, h5⟩ := key
            exact ⟨d, hd, fun _ _ _ _ => ⟨px, py, h1, h2, h3, h4, h5⟩⟩
      · exact ⟨0, by omega, fun _ h' _ _ => absurd h' hy⟩
    · exact ⟨0, by omega, fun h' _ _ _ => absurd h' hx⟩
  obtain ⟨dirf, hdirf⟩ := Classical.axiomOfChoice hdir
  refine ⟨rx, ry, fun x y => dirf (x, y), rank, ⟨(hS rx ry).mp hr, ?_⟩,
    fun x y => (hdirf (x, y)).1, ?_⟩
  · intro x y hx hy hroot h0
    exact (hdirf (x, y)).2 hx hy hroot h0
  · intro x y
    simp only [rank]
    split
    · exact hbS _
    · exact hbC _

end cert

end Tiling
