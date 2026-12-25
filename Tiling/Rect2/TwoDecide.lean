module

public import Tiling.Rect2.TwoRect
import Lean.Elab.Tactic.Omega

/-!
# At most two rectangles: the decision procedure, given the case of four sides at least two

`twoDecide gen sizes L` decides whether a region given as a list `L` has a tiling by the
rectangles of `sizes` (at most two of them):

* rectangles with a side of length zero place no cells and are dropped (`posSizes`);
* no rectangle: only the empty set has a tiling; one rectangle: the greedy procedure;
* two rectangles `(m, n)` and `(r, s)`: the region is cut into bricks `a × b` with
  `a = gcd(m, r)` and `b = gcd(n, s)` by the greedy procedure; every class of bricks gives a
  finite set whose components are regions, to be tiled by `(m / a, n / b)` and `(r / a, s / b)`,
  which have coprime widths and coprime heights (`reducedDecide`); `pairDecide` decides these
  sets, using `gen` for pairs whose four sides are at least two.

`twoDecide_correct`: if `gen` is correct for pairs whose four sides are at least two
(`GenCorrect gen`), then `twoDecide gen sizes L = true` exactly if the region has a tiling, for
every list `sizes` of at most two sizes.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-! ### The classes of bricks -/

/-- The indices of the bricks of the class `(i, j)` of the brick tiling `B`. -/
def classList (a b : Nat) (B : List (Nat × Nat × Cell)) (i j : Nat) : List Cell :=
  B.filterMap (fun t => if t.2.2.1 % (a : Int) = i ∧ t.2.2.2 % (b : Int) = j then
    some (brickOf a b i j t.2.2) else none)

theorem mem_classList {a b : Nat} (ha : 0 < a) (hb : 0 < b) {B : List (Nat × Nat × Cell)}
    (hB : ∀ t, t ∈ B → t.1 = a ∧ t.2.1 = b) {i j : Nat} (hi : i < a) (hj : j < b) (Z : Cell) :
    Z ∈ classList a b B i j ↔ classSet a b B i j Z := by
  unfold classList classSet
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, hf⟩
    by_cases hc : t.2.2.1 % (a : Int) = i ∧ t.2.2.2 % (b : Int) = j
    · rw [ite_eq_left hc] at hf
      cases hf
      rw [brickAt_brickOf_of_class a b ha hb hc.1 hc.2]
      have e := hB t ht
      rw [show ((a, b, t.2.2) : Nat × Nat × Cell) = t by rw [← e.1, ← e.2]]
      exact ht
    · rw [ite_eq_right hc] at hf
      cases hf
  · intro h
    refine ⟨_, h, ?_⟩
    have hc := class_brickAt a b (i := (i : Int)) (j := (j : Int)) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ Z
    dsimp only
    rw [ite_eq_left hc, brickOf_brickAt a b ha hb]

/-- The decision for two rectangles with positive sides, after the reduction by bricks. -/
def reducedDecide (gen : GenDecide) (m n r s : Nat) (L : List Cell) : Bool :=
  match greedy (Nat.gcd m r) (Nat.gcd n s) L with
  | none => false
  | some B => (List.range (Nat.gcd m r)).all (fun i => (List.range (Nat.gcd n s)).all (fun j =>
      pairDecide gen (m / Nat.gcd m r) (n / Nat.gcd n s) (r / Nat.gcd m r) (s / Nat.gcd n s)
        (classList (Nat.gcd m r) (Nat.gcd n s) B i j)))

theorem reducedDecide_correct (gen : GenDecide) (hgen : GenCorrect gen) {m n r s : Nat}
    (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s) (L : List Cell)
    (hL : IsRegion (· ∈ L)) :
    reducedDecide gen m n r s L = true ↔ Tileable [(m, n), (r, s)] (· ∈ L) := by
  have ha : 0 < Nat.gcd m r := Nat.gcd_pos_of_pos_left r hm
  have hb : 0 < Nat.gcd n s := Nat.gcd_pos_of_pos_left s hn
  have hdiv : ∀ z, z ∈ [(m, n), (r, s)] → Nat.gcd m r ∣ z.1 ∧ Nat.gcd n s ∣ z.2 := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact ⟨Nat.gcd_dvd_left m r, Nat.gcd_dvd_left n s⟩
    · exact ⟨Nat.gcd_dvd_right m r, Nat.gcd_dvd_right n s⟩
  unfold reducedDecide
  cases hg : greedy (Nat.gcd m r) (Nat.gcd n s) L with
  | none =>
    simp only
    constructor
    · intro h; cases h
    · intro h
      have := (tileable_one_iff _ _ L).mp (tileable_bricks _ _ ha hb hdiv h)
      rw [hg] at this
      cases this
  | some B =>
    simp only
    have hB := greedy_sound _ _ L B hg
    have hBs : ∀ t, t ∈ B → t.1 = Nat.gcd m r ∧ t.2.1 = Nat.gcd n s := fun t ht => by
      have := List.mem_singleton.mp (tiling_size hB ht)
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    obtain ⟨hiff, hreg⟩ := tileable_iff_class_components _ _ ha hb hdiv hL hB
    rw [hiff, List.all_eq_true]
    have hpos1 : 0 < m / Nat.gcd m r :=
      Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m r)) ha
    have hpos2 : 0 < n / Nat.gcd n s :=
      Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n s)) hb
    have hpos3 : 0 < r / Nat.gcd m r :=
      Nat.div_pos (Nat.le_of_dvd hr (Nat.gcd_dvd_right m r)) ha
    have hpos4 : 0 < s / Nat.gcd n s :=
      Nat.div_pos (Nat.le_of_dvd hs (Nat.gcd_dvd_right n s)) hb
    -- one class
    have hclass : ∀ i j : Nat, i < Nat.gcd m r → j < Nat.gcd n s →
        (pairDecide gen (m / Nat.gcd m r) (n / Nat.gcd n s) (r / Nat.gcd m r) (s / Nat.gcd n s)
          (classList (Nat.gcd m r) (Nat.gcd n s) B i j) = true ↔
        ∀ Z, classSet (Nat.gcd m r) (Nat.gcd n s) B i j Z →
          Tileable (reduceSizes (Nat.gcd m r) (Nat.gcd n s) [(m, n), (r, s)])
            (comp (classSet (Nat.gcd m r) (Nat.gcd n s) B i j) Z)) := by
      intro i j hi hj
      have heq : (· ∈ classList (Nat.gcd m r) (Nat.gcd n s) B i j) =
          classSet (Nat.gcd m r) (Nat.gcd n s) B i j :=
        funext fun Z => propext (mem_classList ha hb hBs hi hj Z)
      rw [pairDecide_correct gen hgen hpos1 hpos2 hpos3 hpos4
        (Nat.coprime_div_gcd_div_gcd ha) (Nat.coprime_div_gcd_div_gcd hb) _ (fun Z hZ => by
          rw [heq]; exact hreg i j Z (by rw [← heq]; exact hZ)), heq]
      exact tileable_iff_comp (isFinite_classSet _ _ ha hb _ _)
    constructor
    · intro h i j hi hj
      have := List.all_eq_true.mp (h i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
      exact (hclass i j hi hj).mp this
    · intro h i hi
      apply List.all_eq_true.mpr
      intro j hj
      exact (hclass i j (List.mem_range.mp hi) (List.mem_range.mp hj)).mpr
        (h i j (List.mem_range.mp hi) (List.mem_range.mp hj))

/-! ### Sizes with a side of length zero, and the final procedure -/

/-- The sizes with positive sides. -/
def posSizes (sizes : List (Nat × Nat)) : List (Nat × Nat) :=
  sizes.filter (fun z => decide (0 < z.1 ∧ 0 < z.2))

theorem tileable_posSizes {sizes : List (Nat × Nat)} {D : Cell → Prop} :
    Tileable sizes D ↔ Tileable (posSizes sizes) D := by
  constructor
  · rintro ⟨placed, hp⟩
    refine ⟨placed.filter (fun t => decide (0 < t.1 ∧ 0 < t.2.1)), fun t ht => ?_,
      hp.2.1.filter _, fun c => ?_⟩
    · obtain ⟨ht, hpos⟩ := List.mem_filter.mp ht
      exact List.mem_filter.mpr ⟨tiling_size hp ht, hpos⟩
    · rw [hp.2.2 c]
      constructor
      · rintro ⟨t, ht, hc⟩
        refine ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true ?_⟩, hc⟩
        unfold InRect at hc
        omega
      · rintro ⟨t, ht, hc⟩
        exact ⟨t, (List.mem_filter.mp ht).1, hc⟩
  · intro h
    exact h.mono_sizes (fun z hz => (List.mem_filter.mp hz).1)

/-- **The procedure for at most two rectangles**, given a procedure `gen` for pairs whose four
sides are at least two. -/
def twoDecide (gen : GenDecide) (sizes : List (Nat × Nat)) (L : List Cell) : Bool :=
  match posSizes sizes with
  | [] => L.isEmpty
  | [(a, b)] => (greedy a b L).isSome
  | (m, n) :: (r, s) :: _ =>
    if (m, n) = (r, s) then (greedy m n L).isSome else reducedDecide gen m n r s L

/-- **At most two rectangles.** If `gen` decides the tiling problem for pairs whose four sides
are at least two (with coprime widths and coprime heights), then `twoDecide gen sizes` decides
it for every list `sizes` of at most two rectangles, on regions given as lists of cells. -/
theorem twoDecide_correct (gen : GenDecide) (hgen : GenCorrect gen)
    (sizes : List (Nat × Nat)) (hlen : sizes.length ≤ 2) (L : List Cell)
    (hL : IsRegion (· ∈ L)) :
    twoDecide gen sizes L = true ↔ Tileable sizes (· ∈ L) := by
  rw [tileable_posSizes]
  have hplen : (posSizes sizes).length ≤ 2 :=
    Nat.le_trans (List.length_filter_le _ _) hlen
  have hpos : ∀ z, z ∈ posSizes sizes → 0 < z.1 ∧ 0 < z.2 := fun z hz =>
    of_decide_eq_true (List.mem_filter.mp hz).2
  unfold twoDecide
  generalize posSizes sizes = ps at hplen hpos ⊢
  rcases ps with _ | ⟨⟨a, b⟩, _ | ⟨⟨r, s⟩, rest⟩⟩
  · simp only
    constructor
    · intro h
      rw [List.isEmpty_iff.mp h]
      exact tileable_of_empty _ _ (fun c hc => by simp at hc)
    · rintro ⟨placed, hp⟩
      apply List.isEmpty_iff.mpr
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro c hc
      obtain ⟨t, ht, _⟩ := tiling_cover hp hc
      have := tiling_size hp ht
      simp at this
  · simp only
    exact (tileable_one_iff a b L).symm
  · have hrest : rest = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_cons] at hplen
      omega
    subst hrest
    simp only
    by_cases he : (a, b) = (r, s)
    · rw [ite_eq_left he, ← he]
      rw [← tileable_one_iff a b L]
      exact ⟨fun h => h.mono_sizes (fun z hz => by simp at hz ⊢; exact hz),
        fun h => h.mono_sizes (fun z hz => by simp at hz ⊢; exact hz)⟩
    · rw [ite_eq_right he]
      have h1 := hpos (a, b) List.mem_cons_self
      have h2 := hpos (r, s) (List.mem_cons_of_mem _ List.mem_cons_self)
      exact reducedDecide_correct gen hgen h1.1 h1.2 h2.1 h2.2 L hL

end Tiling.Rect2
