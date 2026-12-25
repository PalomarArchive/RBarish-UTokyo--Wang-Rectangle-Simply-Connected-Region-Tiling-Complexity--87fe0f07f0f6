module

public import Tiling.Wang4.Criteria
import Lean.Elab.Tactic.Omega

/-!
# Three tiles, and two colors on each axis

Two combinatorial lemmas that reduce the sets of at most four tiles to binary palettes.

* **At most three tiles** (`criteria_of_length_le_three`). If `T` has at most three tiles,
  some corner separates the tiles or some side is functional. Two different tiles differ on
  some side, and every corner with this side separates them. For three different tiles: if
  all three have the same color on a side, the opposite side is functional; otherwise at most
  one pair of tiles agrees on each side, every corner is shown by such a pair, and following
  the four corners around the square shows that one pair agrees on all four sides, which is
  impossible.
* **Two colors** (`two_colors`). If `T` has at most four tiles, no separating corner and no
  functional side, then for each side `d` there are two colors `c₀ ≠ c₁` such that every tile
  has one of them on `d` and one of them on the opposite side, and both sides show both
  colors. The proof first shows that no side shows three colors (`not_threeValues`): with
  three colors on a side `d`, the color on `d` determines the colors on the two sides adjacent
  to `d` (`determined_of_three`), the conflicts at these two sides produce three colors on the
  opposite side as well, and then the conflicts at `d` and at the opposite side would have to
  be the same pair of tiles.
* **Renaming to `0` and `1`** (`binary_of_no_criteria`). Under these hypotheses, renaming the
  two vertical and the two horizontal colors to `0` and `1` turns `T` into a set of binary
  tiles, without changing the tiling problem (the renaming is injective).

The underlying counting fact is a pigeonhole principle: a set of at most four tiles in which
three tiles have pairwise different values of a function `f` contains at most one pair of
different tiles with equal values of `f` (`unique_pair`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling

/-! ## Pigeonhole -/

/-- A list of at most four tiles does not contain five different tiles. -/
theorem not_five_distinct {T : List WangTile} (hT : T.length ≤ 4) {a b c d e : WangTile}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T) (he : e ∈ T)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d)
    (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) : False := by
  have hnd : [a, b, c, d, e].Nodup := by
    simp [List.nodup_cons, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde]
  have := length_le_of_nodup_subset hnd (l := T) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
  simp only [List.length_cons, List.length_nil] at this
  omega

/-- A list of at most three tiles does not contain four different tiles. -/
theorem not_four_distinct {T : List WangTile} (hT : T.length ≤ 3) {a b c d : WangTile}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    False := by
  have hnd : [a, b, c, d].Nodup := by
    simp [List.nodup_cons, hab, hac, had, hbc, hbd, hcd]
  have := length_le_of_nodup_subset hnd (l := T) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  simp only [List.length_cons, List.length_nil] at this
  omega

/-- Three tiles of `T` have pairwise different values of `f`. -/
def ThreeValues {α : Type} (T : List WangTile) (f : WangTile → α) : Prop :=
  ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, f a ≠ f b ∧ f a ≠ f c ∧ f b ≠ f c

section UniquePair

variable {α : Type} {T : List WangTile} (f : WangTile → α) {a b c : WangTile}

/-- The shape of a pair of different tiles with equal values of `f`, when `a`, `b`, `c` have
pairwise different values: one tile of the pair, `z`, is none of `a`, `b`, `c`, and the
other one, `w`, is one of them. -/
theorem pair_shape (hT : T.length ≤ 4) (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hab : f a ≠ f b) (hac : f a ≠ f c) (hbc : f b ≠ f c)
    {p q : WangTile} (hp : p ∈ T) (hq : q ∈ T) (hpq : p ≠ q) (hf : f p = f q) :
    ∃ z w, ((z = p ∧ w = q) ∨ (z = q ∧ w = p)) ∧ z ≠ a ∧ z ≠ b ∧ z ≠ c ∧
      (w = a ∨ w = b ∨ w = c) := by
  have hab' : a ≠ b := fun e => hab (e ▸ rfl)
  have hac' : a ≠ c := fun e => hac (e ▸ rfl)
  have hbc' : b ≠ c := fun e => hbc (e ▸ rfl)
  by_cases hp3 : p = a ∨ p = b ∨ p = c
  · by_cases hq3 : q = a ∨ q = b ∨ q = c
    · exfalso
      rcases hp3 with rfl | rfl | rfl <;> rcases hq3 with rfl | rfl | rfl <;>
        first | exact hpq rfl | exact hab hf | exact hab hf.symm | exact hac hf |
          exact hac hf.symm | exact hbc hf | exact hbc hf.symm
    · simp only [not_or] at hq3
      exact ⟨q, p, Or.inr ⟨rfl, rfl⟩, hq3.1, hq3.2.1, hq3.2.2, hp3⟩
  · simp only [not_or] at hp3
    by_cases hq3 : q = a ∨ q = b ∨ q = c
    · exact ⟨p, q, Or.inl ⟨rfl, rfl⟩, hp3.1, hp3.2.1, hp3.2.2, hq3⟩
    · exfalso
      simp only [not_or] at hq3
      exact not_five_distinct hT ha hb hc hp hq hab' hac' (Ne.symm hp3.1) (Ne.symm hq3.1) hbc'
        (Ne.symm hp3.2.1) (Ne.symm hq3.2.1) (Ne.symm hp3.2.2) (Ne.symm hq3.2.2) hpq

/-- **Pigeonhole for pairs.** In a list of at most four tiles in which three tiles have
pairwise different values of `f`, at most one pair of different tiles has equal values of
`f`. -/
theorem unique_pair (hT : T.length ≤ 4) (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hab : f a ≠ f b) (hac : f a ≠ f c) (hbc : f b ≠ f c)
    {p q p' q' : WangTile} (hp : p ∈ T) (hq : q ∈ T) (hpq : p ≠ q) (hf : f p = f q)
    (hp' : p' ∈ T) (hq' : q' ∈ T) (hpq' : p' ≠ q') (hf' : f p' = f q') :
    (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  have hab' : a ≠ b := fun e => hab (e ▸ rfl)
  have hac' : a ≠ c := fun e => hac (e ▸ rfl)
  have hbc' : b ≠ c := fun e => hbc (e ▸ rfl)
  obtain ⟨z, w, hzw, hza, hzb, hzc, hw⟩ := pair_shape f hT ha hb hc hab hac hbc hp hq hpq hf
  obtain ⟨z', w', hzw', hza', hzb', hzc', hw'⟩ :=
    pair_shape f hT ha hb hc hab hac hbc hp' hq' hpq' hf'
  have hzT : z ∈ T := by rcases hzw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have hzT' : z' ∈ T := by rcases hzw' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have hfzw : f z = f w := by rcases hzw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hf]
  have hfzw' : f z' = f w' := by rcases hzw' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hf']
  have hzz : z = z' := by
    refine Classical.byContradiction fun hne => ?_
    exact not_five_distinct hT ha hb hc hzT hzT' hab' hac' (Ne.symm hza) (Ne.symm hza') hbc'
      (Ne.symm hzb) (Ne.symm hzb') (Ne.symm hzc) (Ne.symm hzc') hne
  subst hzz
  have hww : w = w' := by
    have hfw : f w = f w' := hfzw.symm.trans hfzw'
    rcases hw with rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl <;>
      first | rfl | exact absurd hfw hab | exact absurd hfw.symm hab | exact absurd hfw hac |
        exact absurd hfw.symm hac | exact absurd hfw hbc | exact absurd hfw.symm hbc
  subst hww
  rcases hzw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hzw' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp_all

end UniquePair

/-! ## At most three tiles -/

/-- Among three tiles, if not all three agree on a side, at most one pair of different tiles
of `T` agrees on it (when `T` consists of these three tiles). -/
theorem unique_pair_three {T : List WangTile} {a b c : WangTile}
    (hT : ∀ t ∈ T, t = a ∨ t = b ∨ t = c) {s : Side}
    (hs : ¬ (a.color s = b.color s ∧ a.color s = c.color s))
    {p q p' q' : WangTile} (hp : p ∈ T) (hq : q ∈ T) (hpq : p ≠ q) (hf : p.color s = q.color s)
    (hp' : p' ∈ T) (hq' : q' ∈ T) (hpq' : p' ≠ q') (hf' : p'.color s = q'.color s) :
    (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  rcases hT p hp with rfl | rfl | rfl <;> rcases hT q hq with rfl | rfl | rfl <;>
    rcases hT p' hp' with rfl | rfl | rfl <;> rcases hT q' hq' with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hpq
    | exact absurd rfl hpq'
    | (left; exact ⟨rfl, rfl⟩)
    | (right; exact ⟨rfl, rfl⟩)
    | (exfalso; apply hs; omega)

/-- **At most three tiles.** If `T` has at most three tiles, some corner separates the tiles
or some side is functional. -/
theorem criteria_of_length_le_three {T : List WangTile} (hT : T.length ≤ 3) :
    HasSeparatingCorner T ∨ HasFunctionalSide T := by
  refine Classical.byContradiction fun hcon => ?_
  simp only [not_or] at hcon
  obtain ⟨hsep, hfun⟩ := hcon
  -- two different tiles
  have h2 : ∃ a ∈ T, ∃ b ∈ T, a ≠ b := by
    refine Classical.byContradiction fun h => ?_
    simp only [not_exists, not_and, Classical.not_not] at h
    exact hsep ⟨.north, .east, by decide, fun t ht u hu _ _ => h t ht u hu⟩
  obtain ⟨a, ha, b, hb, hab⟩ := h2
  obtain ⟨d, hd⟩ := WangTile.ne_iff.mp hab
  -- a third tile, from the corner of `d` and the next side
  have h3 : ∃ c ∈ T, c ≠ a ∧ c ≠ b := by
    obtain ⟨p, hp, q, hq, hpq, hpd, -⟩ :=
      not_separates (not_separates_of_not_corner hsep (sidesAdj_nextSide d))
    by_cases hpa : p = a
    · subst hpa
      refine ⟨q, hq, Ne.symm hpq, fun e => hd (e ▸ hpd)⟩
    · by_cases hpb : p = b
      · subst hpb
        by_cases hqa : q = a
        · subst hqa; exact absurd hpd.symm hd
        · exact ⟨q, hq, hqa, Ne.symm hpq⟩
      · exact ⟨p, hp, hpa, hpb⟩
  obtain ⟨c, hc, hca, hcb⟩ := h3
  have hall : ∀ t ∈ T, t = a ∨ t = b ∨ t = c := by
    intro t ht
    refine Classical.byContradiction fun h => ?_
    simp only [not_or] at h
    exact not_four_distinct hT ha hb hc ht hab (Ne.symm hca) (Ne.symm h.1) (Ne.symm hcb)
      (Ne.symm h.2.1) (Ne.symm h.2.2)
  -- no side is constant
  have hnc : ∀ s, ¬ (a.color s = b.color s ∧ a.color s = c.color s) := by
    intro s hs
    apply hfun
    refine ⟨s.opposite, ?_⟩
    have := functional_of_constant (T := T) (d := s) (k := a.color s) (by
      intro t ht
      rcases hall t ht with rfl | rfl | rfl
      · rfl
      · exact hs.1.symm
      · exact hs.2.symm)
    exact this
  -- the pair at each corner
  have corner : ∀ s, ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ p.color s = q.color s ∧
      p.color (nextSide s) = q.color (nextSide s) := fun s =>
    not_separates (not_separates_of_not_corner hsep (sidesAdj_nextSide s))
  obtain ⟨p, hp, q, hq, hpq, hn, he⟩ := corner .north
  obtain ⟨p₁, hp₁, q₁, hq₁, hpq₁, he₁, hs₁⟩ := corner .east
  obtain ⟨p₂, hp₂, q₂, hq₂, hpq₂, hs₂, hw₂⟩ := corner .south
  simp only [nextSide] at he hs₁ hw₂
  -- the same pair agrees on the east, south and west sides
  have hs : p.color .south = q.color .south := by
    rcases unique_pair_three hall (hnc .east) hp hq hpq he hp₁ hq₁ hpq₁ he₁ with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hs₁
    · exact hs₁.symm
  have hw : p.color .west = q.color .west := by
    rcases unique_pair_three hall (hnc .south) hp hq hpq hs hp₂ hq₂ hpq₂ hs₂ with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hw₂
    · exact hw₂.symm
  exact hpq (WangTile.ext_color (forall_side.mpr ⟨hn, he, hs, hw⟩))

/-- If `T` has at most three different tiles, some corner separates the tiles or some side is
functional. -/
theorem criteria_of_dedup_le_three {T : List WangTile} (hT : (dedupList T).length ≤ 3) :
    HasSeparatingCorner T ∨ HasFunctionalSide T := by
  have hsame : SameTiles (dedupList T) T := fun t => mem_dedupList
  rw [← hasSeparatingCorner_congr hsame, ← hasFunctionalSide_congr hsame]
  exact criteria_of_length_le_three hT

/-! ## Two colors on each axis -/

section TwoColors

variable {T : List WangTile} (hT : T.length ≤ 4) (hsep : ¬ HasSeparatingCorner T)
  (hfun : ¬ HasFunctionalSide T)

include hT hsep in
/-- With three colors on the side `d`, the color on `d` determines the colors on a side `v`
adjacent to `d` and on the side opposite to `v`. -/
theorem determined_of_three {d v : Side} (hadj : SidesAdj d v)
    (h3 : ThreeValues T (fun t => t.color d)) {p q : WangTile} (hp : p ∈ T) (hq : q ∈ T)
    (he : p.color d = q.color d) :
    p.color v = q.color v ∧ p.color v.opposite = q.color v.opposite := by
  by_cases hpq : p = q
  · subst hpq; exact ⟨rfl, rfl⟩
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := h3
  have side_eq : ∀ v', SidesAdj d v' → p.color v' = q.color v' := by
    intro v' hadj'
    obtain ⟨p', hp', q', hq', hpq', hd', hv'⟩ :=
      not_separates (not_separates_of_not_corner hsep hadj')
    rcases unique_pair (fun t => t.color d) hT ha hb hc hab hac hbc hp hq hpq he
        hp' hq' hpq' hd' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hv'
    · exact hv'.symm
  exact ⟨side_eq v hadj, side_eq v.opposite hadj.opposite_right⟩

include hT hsep hfun in
/-- **No side shows three colors** when there is no separating corner and no functional
side. -/
theorem not_threeValues (d : Side) : ¬ ThreeValues T (fun t => t.color d) := by
  intro h3
  have hadj : SidesAdj d (nextSide d) := sidesAdj_nextSide d
  generalize nextSide d = v at hadj
  -- a conflict at `v` and a conflict at the side opposite to `v`
  obtain ⟨x, hx, y, hy, hrxy, hxv, hxv'⟩ :=
    conflict_of_not_functional (d := v) (fun h => hfun ⟨_, h⟩)
  obtain ⟨a₀, ha₀, b₀, hb₀, hrab₀, hab₀v', hab₀v⟩ :=
    conflict_of_not_functional (d := v.opposite) (fun h => hfun ⟨_, h⟩)
  rw [opposite_opposite] at hab₀v
  -- one of the two tiles of the second conflict differs from `x` on `v`
  obtain ⟨a, ha, b, hb, hrab, habv, haxv⟩ : ∃ a ∈ T, ∃ b ∈ T, Rivals T a b ∧
      a.color v ≠ b.color v ∧ a.color v ≠ x.color v := by
    by_cases h : a₀.color v = x.color v
    · exact ⟨b₀, hb₀, a₀, ha₀, hrab₀.symm, Ne.symm hab₀v, fun e => hab₀v (h.trans e.symm)⟩
    · exact ⟨a₀, ha₀, b₀, hb₀, hrab₀, hab₀v, h⟩
  have det : ∀ {p q : WangTile}, p ∈ T → q ∈ T → p.color d = q.color d →
      p.color v = q.color v ∧ p.color v.opposite = q.color v.opposite :=
    fun hp hq he => determined_of_three hT hsep hadj h3 hp hq he
  -- `x`, `y`, `a` have three different colors on `d`
  have hxy : x.color d ≠ y.color d := fun e => hxv' (det hx hy e).2
  have hxa : x.color d ≠ a.color d := fun e => haxv (det hx ha e).1.symm
  have hya : y.color d ≠ a.color d := fun e => haxv ((det hy ha e).1.symm.trans hxv.symm)
  have hab : a.color d ≠ b.color d := fun e => habv (det ha hb e).1
  -- these three colors occur on the opposite side
  obtain ⟨⟨p, hp, hpe⟩, ⟨q, hq, hqe⟩⟩ := hrxy d hxy
  obtain ⟨⟨r, hr, hre⟩, -⟩ := hrab d hab
  have h3' : ThreeValues T (fun t => t.color d.opposite) :=
    ⟨p, hp, q, hq, r, hr, by dsimp only; rw [hpe, hqe]; exact hxy,
      by dsimp only; rw [hpe, hre]; exact hxa, by dsimp only; rw [hqe, hre]; exact hya⟩
  have det' : ∀ {p q : WangTile}, p ∈ T → q ∈ T → p.color d.opposite = q.color d.opposite →
      p.color v = q.color v ∧ p.color v.opposite = q.color v.opposite :=
    fun hp hq he => determined_of_three hT hsep hadj.opposite_left h3' hp hq he
  -- the pairs of colors on `v` and the opposite side take three values
  have hg3 : ThreeValues T (fun t => (t.color v, t.color v.opposite)) := by
    refine ⟨x, hx, y, hy, a, ha, ?_, ?_, ?_⟩
    · intro e; exact hxv' (Prod.mk.inj e).2
    · intro e; exact haxv (Prod.mk.inj e).1.symm
    · intro e; exact haxv ((Prod.mk.inj e).1.symm.trans hxv.symm)
  obtain ⟨x₃, hx₃, y₃, hy₃, a₃, ha₃, hg1, hg2, hg3'⟩ := hg3
  -- the conflicts at `d` and at the opposite side
  obtain ⟨i, hi, j, hj, -, hij, hij'⟩ :=
    conflict_of_not_functional (d := d.opposite) (fun h => hfun ⟨_, h⟩)
  rw [opposite_opposite] at hij'
  obtain ⟨i', hi', j', hj', -, hij₂, hij₂'⟩ :=
    conflict_of_not_functional (d := d) (fun h => hfun ⟨_, h⟩)
  have hne : i ≠ j := fun e => hij' (e ▸ rfl)
  have hne' : i' ≠ j' := fun e => hij₂' (e ▸ rfl)
  have hgij : (i.color v, i.color v.opposite) = (j.color v, j.color v.opposite) := by
    have := det' hi hj hij; rw [this.1, this.2]
  have hgij' : (i'.color v, i'.color v.opposite) = (j'.color v, j'.color v.opposite) := by
    have := det hi' hj' hij₂; rw [this.1, this.2]
  rcases unique_pair (fun t => (t.color v, t.color v.opposite)) hT hx₃ hy₃ ha₃ hg1 hg2 hg3'
      hi hj hne hgij hi' hj' hne' hgij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hij₂' hij
  · exact hij₂' hij.symm

include hT hsep hfun in
/-- **Two colors on each axis.** If `T` has at most four tiles, no separating corner and no
functional side, then for every side `d` there are two different colors `c₀` and `c₁` such
that every tile has one of them on `d` and one of them on the opposite side, and each of the
two sides shows both colors. -/
theorem two_colors (d : Side) :
    ∃ c₀ c₁, c₀ ≠ c₁ ∧
      (∀ t ∈ T, (t.color d = c₀ ∨ t.color d = c₁) ∧
        (t.color d.opposite = c₀ ∨ t.color d.opposite = c₁)) ∧
      Shows T d c₀ ∧ Shows T d c₁ ∧ Shows T d.opposite c₀ ∧ Shows T d.opposite c₁ := by
  obtain ⟨i, hi, j, hj, hrij, -, hij⟩ :=
    conflict_of_not_functional (d := d.opposite) (fun h => hfun ⟨_, h⟩)
  rw [opposite_opposite] at hij
  obtain ⟨⟨p, hp, hpe⟩, ⟨q, hq, hqe⟩⟩ := hrij d hij
  have h3 := not_threeValues hT hsep hfun d
  have h3' := not_threeValues hT hsep hfun d.opposite
  refine ⟨i.color d, j.color d, hij, fun t ht => ⟨?_, ?_⟩, ⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩,
    ⟨p, hp, hpe⟩, ⟨q, hq, hqe⟩⟩
  · refine Classical.byContradiction fun h => ?_
    simp only [not_or] at h
    exact h3 ⟨i, hi, j, hj, t, ht, hij, Ne.symm h.1, Ne.symm h.2⟩
  · refine Classical.byContradiction fun h => ?_
    simp only [not_or] at h
    refine h3' ⟨p, hp, q, hq, t, ht, ?_, ?_, ?_⟩
    · dsimp only; rw [hpe, hqe]; exact hij
    · dsimp only; rw [hpe]; exact Ne.symm h.1
    · dsimp only; rw [hqe]; exact Ne.symm h.2

include hT hsep hfun in
/-- **Renaming to the colors `0` and `1`.** If `T` has at most four tiles, no separating
corner and no functional side, an injective renaming of the vertical and of the horizontal
colors turns `T` into a set of binary tiles. -/
theorem binary_of_no_criteria :
    ∃ κ : ColorMap, κ.Injective ∧ ∀ t ∈ tilesImg GridMap.id κ T, IsBinary t := by
  obtain ⟨v₀, v₁, -, hv, -⟩ := two_colors hT hsep hfun .north
  obtain ⟨h₀, h₁, -, hh, -⟩ := two_colors hT hsep hfun .east
  refine ⟨⟨toBinary v₀ v₁, toBinary h₀ h₁⟩, ⟨fun _ _ e => toBinary_injective e,
    fun _ _ e => toBinary_injective e⟩, fun t' ht' => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
  obtain ⟨hn, hs⟩ := hv t ht
  obtain ⟨he, hw⟩ := hh t ht
  exact ⟨toBinary_le hn, toBinary_le he, toBinary_le hs, toBinary_le hw⟩

end TwoColors

end Tiling.Wang4
