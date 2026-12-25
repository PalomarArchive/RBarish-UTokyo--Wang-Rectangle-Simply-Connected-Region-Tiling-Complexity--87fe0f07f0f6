module

public import Tiling.Rect2.GenHeight
public import Tiling.Rect2.BarExchange
import Lean.Elab.Tactic.Omega

/-!
# Minimal labeled tilings and exchanges of tiles

**Minimal labeled tilings.** For a labeled tiling of `D` by `R = m × n` and `T = r × s` (a tiling
with a labeling in `G₁`, `LabTiling`), the *level* `ℓ(t)` of a tile `t` is the height of the
node of its vertical sides if `t` is a copy of `R`, and the height of the node of its horizontal
sides if `t` is a copy of `T` (opposite sides have the same node because `H^m = V^s = 1`). The
*primary sum* is `Σ area(t) ℓ(t)` over the tiles (`LabTiling.prim`); the *secondary sum* is the
sum of the ordinates of the bottoms of the copies of `T` and of the abscissas of the left sides
of the copies of `R` (`LabTiling.sec`), measured from a lower bound `B` of the coordinates of
the cells, so that it is a natural number. A labeled tiling is *minimal* if no labeled tiling
with the same labels at the boundary points has a smaller primary sum, or the same primary sum
and a smaller secondary sum (`LabTiling.IsMin`). Every labeled tiling has a minimal one with the
same labels at the boundary points (`exists_isMin`).

**Exchanges.** Let a rectangle `Q` be a union of tiles of a labeled tiling, and let `new` be
another tiling of `Q`. Keeping the labels at all points that are not strictly inside `Q` and
prescribing labels `L` inside that agree with the old ones on the perimeter of `Q` and satisfy
the rules of the new tiles gives a labeled tiling (`isLabeling_exchange`, `LabTiling.exchange`).
Its labels at the boundary points of `D` are the old ones, and its primary and secondary sums
differ from the old ones by the contributions of the old and the new tiles of `Q`.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-! ### Exchanging tiles with labels -/

/-- The tiles of a tiling by rectangles with positive sides are pairwise distinct. -/
theorem nodup_of_tiling {sizes : List (Nat × Nat)} {S : Cell → Prop}
    {placed : List (Nat × Nat × Cell)} (h : IsRectTiling sizes S placed)
    (hpos : ∀ z, z ∈ sizes → 0 < z.1 ∧ 0 < z.2) : placed.Nodup := by
  refine List.Pairwise.imp_of_mem (fun {t t'} ht _ hd e => ?_) h.2.1
  subst e
  exact hd t.2.2 ⟨covers_anchor h hpos ht, covers_anchor h hpos ht⟩

/-- **Exchange with labels.** Let the rectangle `Q` of width `w` and height `h` at `(x₀, y₀)` be
a union of tiles of a tiling with a labeling `lam`, let `new` be a tiling of `Q`, and let `L i j`
be an element of the group for all offsets `(i, j)`, such that `L` agrees with `lam` on the
perimeter of `Q` and satisfies the rules of the tiles `new` in `Q`. Then the labels that are `L`
strictly inside `Q` and `lam` elsewhere form a labeling of the tiling in which the tiles in `Q`
are replaced by `new`. -/
theorem isLabeling_exchange {a b : Nat} {sizes : List (Nat × Nat)}
    (hpos : ∀ z, z ∈ sizes → 0 < z.1 ∧ 0 < z.2) {D : Cell → Prop}
    {placed : List (Nat × Nat × Cell)} (hT : IsRectTiling sizes D placed) {lam : Cell → FP a b}
    (hl : IsLabeling D placed lam) {x₀ y₀ : Int} {w h : Nat}
    (hold : ∀ c, InRect w h (x₀, y₀) c →
      ∃ t, t ∈ placed ∧ Covers t c ∧ ∀ d, Covers t d → InRect w h (x₀, y₀) d)
    {new : List (Nat × Nat × Cell)} (L : Int → Int → FP a b)
    (hper : ∀ i j : Int, 0 ≤ i → i ≤ w → 0 ≤ j → j ≤ h → (i = 0 ∨ i = w ∨ j = 0 ∨ j = h) →
      lam (x₀ + i, y₀ + j) = L i j)
    (hL1 : ∀ i j : Int, 0 ≤ i → i < w → 0 ≤ j → j ≤ h →
      ¬ SameTile new (x₀ + i, y₀ + j) (x₀ + i, y₀ + j - 1) → L (i + 1) j = (L i j).hz 1)
    (hL2 : ∀ i j : Int, 0 ≤ i → i ≤ w → 0 ≤ j → j < h →
      ¬ SameTile new (x₀ + i, y₀ + j) (x₀ + i - 1, y₀ + j) → L i (j + 1) = (L i j).vz 1) :
    IsLabeling D (placed.filter (fun t => !decide (InRect w h (x₀, y₀) t.2.2)) ++ new)
      (fun p => if x₀ < p.1 ∧ p.1 < x₀ + w ∧ y₀ < p.2 ∧ p.2 < y₀ + h then
        L (p.1 - x₀) (p.2 - y₀) else lam p) := by
  obtain ⟨_, hsub⟩ := union_old hT hpos hold
  let placed' := placed.filter (fun t => !decide (InRect w h (x₀, y₀) t.2.2)) ++ new
  let lam' : Cell → FP a b := fun p =>
    if x₀ < p.1 ∧ p.1 < x₀ + w ∧ y₀ < p.2 ∧ p.2 < y₀ + h then L (p.1 - x₀) (p.2 - y₀)
    else lam p
  have hclosed : ∀ x y, x₀ ≤ x → x ≤ x₀ + w → y₀ ≤ y → y ≤ y₀ + h →
      lam' (x, y) = L (x - x₀) (y - y₀) := by
    intro x y h1 h2 h3 h4
    show (if x₀ < x ∧ x < x₀ + w ∧ y₀ < y ∧ y < y₀ + h then L (x - x₀) (y - y₀)
      else lam (x, y)) = _
    by_cases hin : x₀ < x ∧ x < x₀ + w ∧ y₀ < y ∧ y < y₀ + h
    · rw [ite_eq_left hin]
    · rw [ite_eq_right hin]
      have := hper (x - x₀) (y - y₀) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [show x₀ + (x - x₀) = x by omega, show y₀ + (y - y₀) = y by omega] at this
      exact this
  have hout : ∀ x y, ¬ (x₀ < x ∧ x < x₀ + w ∧ y₀ < y ∧ y < y₀ + h) → lam' (x, y) = lam (x, y) := by
    intro x y hn
    show (if x₀ < x ∧ x < x₀ + w ∧ y₀ < y ∧ y < y₀ + h then L (x - x₀) (y - y₀)
      else lam (x, y)) = _
    rw [ite_eq_right hn]
  have hmem_new : ∀ t, t ∈ new → t ∈ placed' := fun t ht => List.mem_append_right _ ht
  have hmem_old : ∀ t, t ∈ placed → ¬ InRect w h (x₀, y₀) t.2.2 → t ∈ placed' := by
    intro t ht hn
    apply List.mem_append_left
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨ht, hn⟩
  refine ⟨?_, ?_⟩
  · intro x y hh
    show lam' (x + 1, y) = (lam' (x, y)).hz 1
    by_cases hA : x₀ ≤ x ∧ x < x₀ + w ∧ y₀ ≤ y ∧ y ≤ y₀ + h
    · rw [hclosed (x + 1) y (by omega) (by omega) (by omega) (by omega),
        hclosed x y (by omega) (by omega) (by omega) (by omega),
        show x + 1 - x₀ = x - x₀ + 1 by omega]
      apply hL1 (x - x₀) (y - y₀) (by omega) (by omega) (by omega) (by omega)
      rintro ⟨q, hq, h1, h2⟩
      rw [show x₀ + (x - x₀) = x by omega, show y₀ + (y - y₀) = y by omega] at h1 h2
      exact hh.2 ⟨q, hmem_new _ hq, h1, h2⟩
    · rw [hout (x + 1) y (by omega), hout x y (by omega)]
      apply hl.east
      refine ⟨hh.1, ?_⟩
      rintro ⟨q, hq, h1, h2⟩
      by_cases hqQ : InRect w h (x₀, y₀) q.2.2
      · have k1 := hsub _ hq hqQ _ h1
        have k2 := hsub _ hq hqQ _ h2
        apply hA
        unfold InRect at k1 k2
        dsimp only at k1 k2
        omega
      · exact hh.2 ⟨q, hmem_old _ hq hqQ, h1, h2⟩
  · intro x y hv
    show lam' (x, y + 1) = (lam' (x, y)).vz 1
    by_cases hA : x₀ ≤ x ∧ x ≤ x₀ + w ∧ y₀ ≤ y ∧ y < y₀ + h
    · rw [hclosed x (y + 1) (by omega) (by omega) (by omega) (by omega),
        hclosed x y (by omega) (by omega) (by omega) (by omega),
        show y + 1 - y₀ = y - y₀ + 1 by omega]
      apply hL2 (x - x₀) (y - y₀) (by omega) (by omega) (by omega) (by omega)
      rintro ⟨q, hq, h1, h2⟩
      rw [show x₀ + (x - x₀) = x by omega, show y₀ + (y - y₀) = y by omega] at h1 h2
      exact hv.2 ⟨q, hmem_new _ hq, h1, h2⟩
    · rw [hout x (y + 1) (by omega), hout x y (by omega)]
      apply hl.north
      refine ⟨hv.1, ?_⟩
      rintro ⟨q, hq, h1, h2⟩
      by_cases hqQ : InRect w h (x₀, y₀) q.2.2
      · have k1 := hsub _ hq hqQ _ h1
        have k2 := hsub _ hq hqQ _ h2
        apply hA
        unfold InRect at k1 k2
        dsimp only at k1 k2
        omega
      · exact hv.2 ⟨q, hmem_old _ hq hqQ, h1, h2⟩

/-! ### The primary and the secondary sum -/

/-- The *level* of a tile: the height of the node of its vertical sides for a copy of `R` (width
`m`), and the height of the node of its horizontal sides otherwise, read at its lower left
corner. -/
def level {m s : Nat} (ρ : Bool) (lam : Cell → FP m s) (t : Nat × Nat × Cell) : Nat :=
  if t.1 = m then height ρ (nodeOf false (lam t.2.2)) else height ρ (nodeOf true (lam t.2.2))

/-- The contribution `area(t) ℓ(t)` of a tile to the primary sum. -/
def primTerm {m s : Nat} (ρ : Bool) (lam : Cell → FP m s) (t : Nat × Nat × Cell) : Nat :=
  t.1 * t.2.1 * level ρ lam t

/-- The contribution of a tile to the secondary sum: the abscissa of the left side of a copy of
`R` (width `m`), and the ordinate of the bottom of a copy of `T`, measured from `B`. -/
def secTerm (m : Nat) (B : Int) (t : Nat × Nat × Cell) : Nat :=
  if t.1 = m then (t.2.2.1 - B).toNat else (t.2.2.2 - B).toNat

namespace LabTiling

variable {m n r s : Nat} {D : Cell → Prop}

/-- The primary sum `Σ area(t) ℓ(t)`. -/
def prim (ρ : Bool) (T : LabTiling m n r s D) : Nat := lsum (primTerm ρ T.lam) T.placed

/-- The secondary sum. -/
def sec (B : Int) (T : LabTiling m n r s D) : Nat := lsum (secTerm m B) T.placed

/-- **Minimal labeled tilings.** Among the labeled tilings with the same labels at the boundary
points of `D`, `T` has the least primary sum, and among those with the least primary sum the
least secondary sum. -/
def IsMin (ρ : Bool) (B : Int) (T : LabTiling m n r s D) : Prop :=
  ∀ T' : LabTiling m n r s D, (∀ x y, IsBoundaryPoint D x y → T'.lam (x, y) = T.lam (x, y)) →
    T.prim ρ < T'.prim ρ ∨ (T.prim ρ = T'.prim ρ ∧ T.sec B ≤ T'.sec B)

/-- A labeled tiling with a smaller primary sum, or the same primary sum and a smaller secondary
sum, and the same labels at the boundary points, contradicts minimality. -/
theorem IsMin.not_lt {ρ : Bool} {B : Int} {T : LabTiling m n r s D} (hT : T.IsMin ρ B)
    (T' : LabTiling m n r s D) (hb : ∀ x y, IsBoundaryPoint D x y → T'.lam (x, y) = T.lam (x, y))
    (h : T'.prim ρ < T.prim ρ ∨ (T'.prim ρ = T.prim ρ ∧ T'.sec B < T.sec B)) : False := by
  rcases hT T' hb with h1 | h1 <;> omega

end LabTiling

/-- **Minimal labeled tilings exist**: every labeled tiling has a minimal one with the same
labels at the boundary points. -/
theorem exists_isMin {m n r s : Nat} {D : Cell → Prop} (ρ : Bool) (B : Int)
    (T₀ : LabTiling m n r s D) :
    ∃ T : LabTiling m n r s D, T.IsMin ρ B ∧
      ∀ x y, IsBoundaryPoint D x y → T.lam (x, y) = T₀.lam (x, y) := by
  let Fits : LabTiling m n r s D → Prop :=
    fun T => ∀ x y, IsBoundaryPoint D x y → T.lam (x, y) = T₀.lam (x, y)
  obtain ⟨P, hP, hP'⟩ := exists_first (fun k => ¬ ∃ T, Fits T ∧ T.prim ρ = k)
    ⟨T₀.prim ρ, fun hn => hn ⟨T₀, fun _ _ _ => rfl, rfl⟩⟩
  obtain ⟨T₁, hT₁, hP₁⟩ := Classical.not_not.mp hP
  obtain ⟨S, hS, hS'⟩ := exists_first (fun k => ¬ ∃ T, Fits T ∧ T.prim ρ = P ∧ T.sec B = k)
    ⟨T₁.sec B, fun hn => hn ⟨T₁, hT₁, hP₁, rfl⟩⟩
  obtain ⟨T, hT, hTP, hTS⟩ := Classical.not_not.mp hS
  refine ⟨T, fun T' hT' => ?_, hT⟩
  have hfit : Fits T' := fun x y hp => by rw [hT' x y hp, hT x y hp]
  by_cases hlt : T.prim ρ < T'.prim ρ
  · exact Or.inl hlt
  · right
    have hge : P ≤ T'.prim ρ := by
      apply Classical.byContradiction
      intro h
      exact hP' _ (by omega) ⟨T', hfit, rfl⟩
    have heq : T'.prim ρ = P := by omega
    refine ⟨by omega, ?_⟩
    apply Classical.byContradiction
    intro h
    exact hS' _ (by omega) ⟨T', hfit, heq, rfl⟩

/-! ### Exchanges in labeled tilings -/

/-- The sum over the tiles of a tiling whose lower left cell lies in a set is the sum over a
list without repetitions of the same tiles. -/
theorem lsum_filter_eq {α : Type} (f : α → Nat) {placed old : List α} (hp : placed.Nodup)
    (ho : old.Nodup) (P : α → Bool) (hmem : ∀ t, t ∈ old ↔ t ∈ placed ∧ P t = true) :
    lsum f (placed.filter P) = lsum f old := by
  apply lsum_perm
  apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ hp) ho).mpr
  intro t
  rw [List.mem_filter, hmem]

namespace LabTiling

variable {m n r s : Nat} {D : Cell → Prop}

/-- The sides of `R = m × n` and `T = r × s` are positive. -/
theorem genSizes_pos (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s) :
    ∀ z, z ∈ genSizes m n r s → 0 < z.1 ∧ 0 < z.2 := by
  intro z hz
  simp only [genSizes, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨hm, hn⟩
  · exact ⟨hr, hs⟩

/-- **Exchange in a labeled tiling.** Let the rectangle `Q` of width `w` and height `h` at
`(x₀, y₀)` be the union of the tiles of the list `old` (tiles of `T` without repetitions), let
`new` be a tiling of `Q` by `R` and `T`, and let `L` agree with the labels of `T` on the perimeter
of `Q` and satisfy the rules of the tiles `new`. Then there is a labeled tiling `T'` whose tiles
are those of `T` outside `Q` together with `new`, whose labels are `L` strictly inside `Q` and
the old ones elsewhere (in particular at the boundary points of `D`), and whose primary and
secondary sums satisfy `prim T' + Σ_old area ℓ = prim T + Σ_new area ℓ'` and
`sec T' + Σ_old = sec T + Σ_new`. -/
theorem exchange (T : LabTiling m n r s D) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    {x₀ y₀ : Int} {w h : Nat} {old : List (Nat × Nat × Cell)}
    (hold : ∀ u, u ∈ old → u ∈ T.placed ∧ ∀ d, Covers u d → InRect w h (x₀, y₀) d)
    (hcov : ∀ c, InRect w h (x₀, y₀) c → ∃ u, u ∈ old ∧ Covers u c) (hnd : old.Nodup)
    {new : List (Nat × Nat × Cell)}
    (hnew : IsRectTiling (genSizes m n r s) (InRect w h (x₀, y₀)) new)
    (L : Int → Int → FP m s)
    (hper : ∀ i j : Int, 0 ≤ i → i ≤ w → 0 ≤ j → j ≤ h → (i = 0 ∨ i = w ∨ j = 0 ∨ j = h) →
      T.lam (x₀ + i, y₀ + j) = L i j)
    (hL1 : ∀ i j : Int, 0 ≤ i → i < w → 0 ≤ j → j ≤ h →
      ¬ SameTile new (x₀ + i, y₀ + j) (x₀ + i, y₀ + j - 1) → L (i + 1) j = (L i j).hz 1)
    (hL2 : ∀ i j : Int, 0 ≤ i → i ≤ w → 0 ≤ j → j < h →
      ¬ SameTile new (x₀ + i, y₀ + j) (x₀ + i - 1, y₀ + j) → L i (j + 1) = (L i j).vz 1)
    (ρ : Bool) (B : Int) :
    ∃ T' : LabTiling m n r s D,
      (∀ x y, T'.lam (x, y) = if x₀ < x ∧ x < x₀ + w ∧ y₀ < y ∧ y < y₀ + h then
        L (x - x₀) (y - y₀) else T.lam (x, y)) ∧
      (∀ x y, IsBoundaryPoint D x y → T'.lam (x, y) = T.lam (x, y)) ∧
      T'.prim ρ + lsum (primTerm ρ T.lam) old = T.prim ρ + lsum (primTerm ρ T'.lam) new ∧
      T'.sec B + lsum (secTerm m B) old = T.sec B + lsum (secTerm m B) new := by
  have hpos := genSizes_pos hm hn hr hs
  have hold' : ∀ c, InRect w h (x₀, y₀) c →
      ∃ t, t ∈ T.placed ∧ Covers t c ∧ ∀ d, Covers t d → InRect w h (x₀, y₀) d := by
    intro c hc
    obtain ⟨u, hu, huc⟩ := hcov c hc
    exact ⟨u, (hold u hu).1, huc, (hold u hu).2⟩
  obtain ⟨hQ, _⟩ := union_old T.tiling hpos hold'
  let P : Nat × Nat × Cell → Bool := fun t => decide (InRect w h (x₀, y₀) t.2.2)
  let lam' : Cell → FP m s := fun p =>
    if x₀ < p.1 ∧ p.1 < x₀ + w ∧ y₀ < p.2 ∧ p.2 < y₀ + h then L (p.1 - x₀) (p.2 - y₀)
    else T.lam p
  have htil := tiling_exchange T.tiling P hQ hnew
  have hlab := isLabeling_exchange hpos T.tiling T.label hold' L hper hL1 hL2
  let T' : LabTiling m n r s D := ⟨_, lam', htil, hlab⟩
  have hQD : ∀ c, InRect w h (x₀, y₀) c → D c := by
    intro c hc
    obtain ⟨u, hu, huc⟩ := hcov c hc
    exact tiling_mem T.tiling (hold u hu).1 huc
  -- the old tiles of `Q`
  have hmemQ : ∀ t, t ∈ old ↔ t ∈ T.placed ∧ P t = true := by
    intro t
    constructor
    · intro ht
      exact ⟨(hold t ht).1, decide_eq_true ((hold t ht).2 _ (covers_anchor T.tiling hpos
        (hold t ht).1))⟩
    · rintro ⟨ht, hP⟩
      obtain ⟨u, hu, huc⟩ := hcov _ (of_decide_eq_true hP)
      have e := tiling_eq_of_covers T.tiling ht (hold u hu).1 (covers_anchor T.tiling hpos ht) huc
      rw [e]; exact hu
  have hnd' := nodup_of_tiling T.tiling hpos
  have hfilt : ∀ f : Nat × Nat × Cell → Nat, lsum f (T.placed.filter P) = lsum f old :=
    fun f => lsum_filter_eq f hnd' hnd P hmemQ
  -- the tiles outside `Q` keep the labels at their lower left corners
  have hkeep : ∀ t, t ∈ T.placed.filter (fun t => !P t) → lam' t.2.2 = T.lam t.2.2 := by
    intro t ht
    have hn : ¬ InRect w h (x₀, y₀) t.2.2 := by
      have := (List.mem_filter.mp ht).2
      simp only [P, Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this
    show (if x₀ < t.2.2.1 ∧ t.2.2.1 < x₀ + w ∧ y₀ < t.2.2.2 ∧ t.2.2.2 < y₀ + h then
      L (t.2.2.1 - x₀) (t.2.2.2 - y₀) else T.lam t.2.2) = _
    rw [ite_eq_right (fun hin => hn (by unfold InRect; dsimp only; omega))]
  refine ⟨T', fun x y => rfl, ?_, ?_, ?_⟩
  · intro x y hp
    show (if x₀ < x ∧ x < x₀ + w ∧ y₀ < y ∧ y < y₀ + h then L (x - x₀) (y - y₀)
      else T.lam (x, y)) = _
    rw [ite_eq_right]
    intro hin
    apply hp.2
    refine ⟨hQD _ ?_, hQD _ ?_, hQD _ ?_, hQD _ ?_⟩ <;> (unfold InRect; dsimp only; omega)
  · show lsum (primTerm ρ lam') (T.placed.filter (fun t => !P t) ++ new) +
        lsum (primTerm ρ T.lam) old =
      lsum (primTerm ρ T.lam) T.placed + lsum (primTerm ρ lam') new
    rw [lsum_append, lsum_filter_add (primTerm ρ T.lam) P T.placed, hfilt]
    have e : lsum (primTerm ρ lam') (T.placed.filter (fun t => !P t)) =
        lsum (primTerm ρ T.lam) (T.placed.filter (fun t => !P t)) := by
      apply lsum_congr
      intro t ht
      unfold primTerm level
      rw [hkeep t ht]
    rw [e]
    omega
  · show lsum (secTerm m B) (T.placed.filter (fun t => !P t) ++ new) + _ =
      lsum (secTerm m B) T.placed + _
    rw [lsum_append, lsum_filter_add (secTerm m B) P T.placed, hfilt]
    omega

end LabTiling

end Tiling.Rect2
