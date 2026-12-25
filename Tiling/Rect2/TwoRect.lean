module

public import Tiling.Rect2.BarDecide
import Lean.Elab.Tactic.Omega

/-!
# Two rectangles without common factors and with a side of length one

Let `(m, n)` and `(r, s)` have positive sides, `gcd(m, r) = gcd(n, s) = 1`.

* If one of them is the unit square, every finite set has a tiling.
* If both have height one, the rows are tiled independently (`rowsDecide`).
* If one of them is a bar `m × 1` with `m ≥ 2` and the other has height `s ≥ 2`, the procedure
  for a bar and a second rectangle decides (`barDecide`).
* If a width is one, the same holds after exchanging the two coordinates (`trSizes`,
  `Topo.transpose`).
* If all four sides are at least two, the decision is left to a procedure `gen` for this case,
  assumed to be correct (`GenCorrect`).

`pairDecide_correct`: `pairDecide gen m n r s L` decides whether the set of the cells of `L`
has a tiling by `(m, n)` and `(r, s)`, for every list whose components are regions.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-! ### Exchanging the two coordinates -/

/-- The sizes with width and height exchanged. -/
def trSizes (sizes : List (Nat × Nat)) : List (Nat × Nat) := sizes.map (fun z => (z.2, z.1))

/-- A cell with its coordinates exchanged. -/
def swapC (c : Cell) : Cell := (c.2, c.1)

theorem inRect_transpose (w h : Nat) (p c : Cell) :
    InRect h w (p.2, p.1) (c.2, c.1) ↔ InRect w h p c := by
  unfold InRect; dsimp only; omega

theorem tileable_transpose {sizes : List (Nat × Nat)} {D : Cell → Prop}
    (h : Tileable sizes D) : Tileable (trSizes sizes) (Topo.transpose D) := by
  obtain ⟨placed, hp⟩ := h
  refine ⟨placed.map (fun t => (t.2.1, t.1, (t.2.2.2, t.2.2.1))), fun t ht => ?_, ?_,
    fun c => ?_⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact List.mem_map.mpr ⟨_, tiling_size hp ht', rfl⟩
  · refine List.pairwise_map.mpr (hp.2.1.imp (fun {t t'} hdis c hc => hdis (c.2, c.1) ⟨?_, ?_⟩))
    · have := hc.1
      unfold InRect at this ⊢; dsimp only at this ⊢; omega
    · have := hc.2
      unfold InRect at this ⊢; dsimp only at this ⊢; omega
  · unfold Topo.transpose
    rw [hp.2.2 (c.2, c.1)]
    constructor
    · rintro ⟨t, ht, hc⟩
      refine ⟨_, List.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
      unfold InRect at hc ⊢; dsimp only at hc ⊢; omega
    · rintro ⟨t', ht', hc⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
      refine ⟨t, ht, ?_⟩
      unfold InRect at hc ⊢; dsimp only at hc ⊢; omega

theorem trSizes_trSizes (sizes : List (Nat × Nat)) : trSizes (trSizes sizes) = sizes := by
  unfold trSizes
  rw [List.map_map]
  conv => rhs; rw [← List.map_id sizes]
  rfl

theorem transpose_transpose (D : Cell → Prop) : Topo.transpose (Topo.transpose D) = D := rfl

theorem tileable_transpose_iff {sizes : List (Nat × Nat)} {D : Cell → Prop} :
    Tileable sizes D ↔ Tileable (trSizes sizes) (Topo.transpose D) := by
  refine ⟨tileable_transpose, fun h => ?_⟩
  have := tileable_transpose h
  rwa [trSizes_trSizes, transpose_transpose] at this

theorem mem_map_swapC (L : List Cell) (c : Cell) : c ∈ L.map swapC ↔ (c.2, c.1) ∈ L := by
  constructor
  · intro h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
    exact hd
  · intro h
    exact List.mem_map.mpr ⟨_, h, rfl⟩

theorem transpose_mem (L : List Cell) : Topo.transpose (· ∈ L) = (· ∈ L.map swapC) :=
  funext fun c => propext (mem_map_swapC L c).symm

theorem adjacent_swap {c d : Cell} (h : Adjacent c d) : Adjacent (c.2, c.1) (d.2, d.1) := by
  unfold Adjacent at h ⊢; dsimp only; omega

theorem joined_transpose {S : Cell → Prop} {a b : Cell} (h : Joined S a b) :
    Joined (Topo.transpose S) (a.2, a.1) (b.2, b.1) := by
  induction h with
  | refl => exact .refl _
  | step _ adj mem ih => exact .step ih (adjacent_swap adj) mem

/-- The components of the transposed set are the transposed components. -/
theorem comp_transpose (S : Cell → Prop) (c : Cell) :
    comp (Topo.transpose S) c = Topo.transpose (comp S (c.2, c.1)) := by
  funext d
  apply propext
  constructor
  · rintro ⟨hc, hj⟩
    exact ⟨hc, joined_transpose hj⟩
  · rintro ⟨hc, hj⟩
    exact ⟨hc, joined_transpose hj⟩

theorem regions_transpose {L : List Cell} (h : ∀ c, c ∈ L → IsRegion (comp (· ∈ L) c)) :
    ∀ c, c ∈ L.map swapC → IsRegion (comp (· ∈ L.map swapC) c) := by
  intro c hc
  rw [← transpose_mem, comp_transpose]
  exact Topo.isRegion_transpose (h _ ((mem_map_swapC L c).mp hc))

/-! ### Rows -/

/-- Every row of `L` has a length of the form `α m + β r`. -/
def rowsDecide (m r : Nat) (L : List Cell) : Bool :=
  L.all (fun c => decide ((c.1 - 1, c.2) ∈ L) || isCombB m r (rowLen L c))

theorem rowsDecide_correct {m r : Nat} (hm : 0 < m) (hr : 0 < r) (L : List Cell) :
    rowsDecide m r L = true ↔ Tileable [(m, 1), (r, 1)] (· ∈ L) := by
  rw [tileable_rows_iff m r hm hr _ ⟨L, fun c hc => hc⟩]
  constructor
  · intro h x y ℓ hrow
    by_cases hℓ : ℓ = 0
    · exact ⟨0, 0, by rw [hℓ, Nat.zero_mul, Nat.zero_mul]⟩
    · have hc : ((x, y) : Cell) ∈ L := by
        have := hrow.1 0 (by omega)
        rwa [show x + ((0 : Nat) : Int) = x by omega] at this
      have := List.all_eq_true.mp h (x, y) hc
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with h1 | h1
      · exact absurd h1 hrow.2.1
      · rw [rowLen_of_isRow hrow (by omega)] at h1
        exact (isComb_iff m r ℓ hm hr).mpr h1
  · intro h
    apply List.all_eq_true.mpr
    intro c hc
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    by_cases hw : (c.1 - 1, c.2) ∈ L
    · exact Or.inl hw
    · exact Or.inr ((isComb_iff m r _ hm hr).mp (h c.1 c.2 _ (isRow_rowLen hc hw)))

/-! ### The pair -/

/-- A decision procedure for pairs `(m, n)`, `(r, s)` whose four sides are at least two. -/
abbrev GenDecide := Nat → Nat → Nat → Nat → List Cell → Bool

/-- The procedure for pairs whose four sides are at least two is correct: for coprime widths
and coprime heights, it decides tileability for every list whose components are regions. -/
def GenCorrect (gen : GenDecide) : Prop :=
  ∀ m n r s : Nat, 2 ≤ m → 2 ≤ n → 2 ≤ r → 2 ≤ s → Nat.Coprime m r → Nat.Coprime n s →
    ∀ L : List Cell, (∀ c, c ∈ L → IsRegion (comp (· ∈ L) c)) →
      (gen m n r s L = true ↔ Tileable [(m, n), (r, s)] (· ∈ L))

/-- The decision for a pair with positive sides, coprime widths and coprime heights. -/
def pairDecide (gen : GenDecide) (m n r s : Nat) (L : List Cell) : Bool :=
  if (m = 1 ∧ n = 1) ∨ (r = 1 ∧ s = 1) then true
  else if n = 1 ∧ s = 1 then rowsDecide m r L
  else if m = 1 ∧ r = 1 then rowsDecide n s (L.map swapC)
  else if n = 1 then barDecide m r s L.length L
  else if s = 1 then barDecide r m n L.length L
  else if m = 1 then barDecide n s r (L.map swapC).length (L.map swapC)
  else if r = 1 then barDecide s n m (L.map swapC).length (L.map swapC)
  else gen m n r s L

theorem barDecide_iff {m r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r)
    (hmr : Nat.Coprime m r) (L : List Cell) (hreg : ∀ c, c ∈ L → IsRegion (comp (· ∈ L) c)) :
    barDecide m r s L.length L = true ↔ Tileable (barSizes m r s) (· ∈ L) :=
  ⟨barDecide_sound hm hs hr _ L, barDecide_complete hm hs hr hmr _ L (Nat.le_refl _) hreg⟩

theorem tileable_pair_swap {a b : Nat × Nat} {D : Cell → Prop} :
    Tileable [a, b] D ↔ Tileable [b, a] D :=
  ⟨fun h => h.mono_sizes (fun z hz => by simp at hz ⊢; exact hz.symm),
    fun h => h.mono_sizes (fun z hz => by simp at hz ⊢; exact hz.symm)⟩

theorem trSizes_pair (m n r s : Nat) : trSizes [(m, n), (r, s)] = [(n, m), (s, r)] := rfl

/-- **The pairs with a side of length one.** -/
theorem pairDecide_correct (gen : GenDecide) (hgen : GenCorrect gen) {m n r s : Nat}
    (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s) (hmr : Nat.Coprime m r)
    (hns : Nat.Coprime n s) (L : List Cell) (hreg : ∀ c, c ∈ L → IsRegion (comp (· ∈ L) c)) :
    pairDecide gen m n r s L = true ↔ Tileable [(m, n), (r, s)] (· ∈ L) := by
  have hfin : IsFinite (· ∈ L) := ⟨L, fun c hc => hc⟩
  have htr : Tileable [(m, n), (r, s)] (· ∈ L) ↔
      Tileable [(n, m), (s, r)] (· ∈ L.map swapC) := by
    rw [tileable_transpose_iff, trSizes_pair, transpose_mem]
  have hreg' := regions_transpose hreg
  unfold pairDecide
  by_cases h1 : (m = 1 ∧ n = 1) ∨ (r = 1 ∧ s = 1)
  · rw [ite_eq_left h1]
    refine ⟨fun _ => tileable_of_unit_mem ?_ _ hfin, fun _ => rfl⟩
    rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; exact List.mem_cons_self
    · rw [e1, e2]; exact List.mem_cons_of_mem _ List.mem_cons_self
  rw [ite_eq_right h1]
  by_cases h2 : n = 1 ∧ s = 1
  · rw [ite_eq_left h2, h2.1, h2.2]
    exact rowsDecide_correct hm hr L
  rw [ite_eq_right h2]
  by_cases h3 : m = 1 ∧ r = 1
  · rw [ite_eq_left h3, htr, h3.1, h3.2]
    exact rowsDecide_correct hn hs _
  rw [ite_eq_right h3]
  by_cases h4 : n = 1
  · rw [ite_eq_left h4, h4]
    exact barDecide_iff (by omega) (by omega) hr hmr L hreg
  rw [ite_eq_right h4]
  by_cases h5 : s = 1
  · rw [ite_eq_left h5, h5, tileable_pair_swap]
    exact barDecide_iff (by omega) (by omega) hm (Nat.Coprime.symm hmr) L hreg
  rw [ite_eq_right h5]
  by_cases h6 : m = 1
  · rw [ite_eq_left h6, htr, h6]
    exact barDecide_iff (by omega) (by omega) hs hns _ hreg'
  rw [ite_eq_right h6]
  by_cases h7 : r = 1
  · rw [ite_eq_left h7, htr, h7, tileable_pair_swap]
    exact barDecide_iff (by omega) (by omega) hn (Nat.Coprime.symm hns) _ hreg'
  rw [ite_eq_right h7]
  exact hgen m n r s (by omega) (by omega) (by omega) (by omega) hmr hns L hreg

end Tiling.Rect2
