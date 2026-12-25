module

public import Tiling.Rect2.Greedy
public import Tiling.Rect2.Components
import Lean.Elab.Tactic.Omega

/-!
# Common factors: the reduction by bricks

Let `a, b` be positive, and let every rectangle of a list `sizes` have a width divisible by
`a` and a height divisible by `b` (for two rectangles `(m, n)` and `(r, s)` one takes
`a = gcd m r` and `b = gcd n s`). A translate of the rectangle `a × b` is a *brick*. Every
tile is a union of bricks, so a tiling of a finite set `D` refines to a tiling of `D` by
bricks, and by the uniqueness of tilings by one rectangle this is the only brick tiling `B` of
`D`.

For `0 ≤ i < a` and `0 ≤ j < b` the bricks of the *grid of class `(i, j)`* are the bricks with
lower left cell `brickAt a b i j Z = (i + a X, j + b Y)`, for `Z = (X, Y)`, and
`classSet a b B i j` is the set of the `Z` whose brick belongs to `B`. The bricks of one tile
belong to one class and form a translate of the reduced tile in the class set. Hence
(`tileable_iff_classes`): `D` has a tiling by `sizes` exactly if every class set has a tiling
by the reduced sizes `(w / a, h / b)`.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-! ### Arithmetic -/

theorem div_mod_pos (a : Nat) (ha : 0 < a) (x : Int) :
    x = a * (x / a) + x % a ∧ 0 ≤ x % a ∧ x % a < a := by
  have h1 := Int.mul_ediv_add_emod x a
  have h2 := Int.emod_nonneg x (b := (a : Int)) (by omega)
  have h3 := Int.emod_lt_of_pos x (b := (a : Int)) (by omega)
  omega

/-- Uniqueness of division with remainder. -/
theorem mul_add_unique (a : Nat) {X X' u u' : Int} (hu : 0 ≤ u ∧ u < a)
    (hu' : 0 ≤ u' ∧ u' < a) (h : a * X + u = a * X' + u') : X = X' ∧ u = u' := by
  have key : ∀ {X X' u u' : Int}, 0 ≤ u ∧ u < a → 0 ≤ u' ∧ u' < a →
      (a : Int) * X + u = a * X' + u' → ¬ X < X' := by
    intro X X' u u' hu hu' h hlt
    have : (a : Int) * (X + 1) ≤ a * X' := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_add, Int.mul_one] at this
    omega
  have h1 := key hu hu' h
  have h2 := key hu' hu h.symm
  have hX : X = X' := by omega
  subst hX
  omega

/-- An interval of length `a w` starting at `i + a P` is the disjoint union of the intervals of
length `a` starting at `i + a Z` for `P ≤ Z < P + w`. -/
theorem interval_decomp (a : Nat) (ha : 0 < a) (i P w x : Int) :
    (i + a * P ≤ x ∧ x < i + a * P + a * w) ↔
      ∃ Z, P ≤ Z ∧ Z < P + w ∧ i + a * Z ≤ x ∧ x < i + a * Z + a := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨e, hu1, hu2⟩ := div_mod_pos a ha (x - i)
    refine ⟨(x - i) / a, ?_, ?_, by omega, by omega⟩
    · apply Classical.byContradiction
      intro hlt
      have : (a : Int) * ((x - i) / a + 1) ≤ a * P :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [Int.mul_add, Int.mul_one] at this
      omega
    · apply Classical.byContradiction
      intro hge
      have : (a : Int) * (P + w) ≤ a * ((x - i) / a) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [Int.mul_add] at this
      omega
  · rintro ⟨Z, h1, h2, h3, h4⟩
    have e1 : (a : Int) * P ≤ a * Z := Int.mul_le_mul_of_nonneg_left h1 (by omega)
    have e2 : (a : Int) * (Z + 1) ≤ a * (P + w) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_add, Int.mul_one, Int.mul_add] at e2
    omega

/-- Two intervals of length `a` of the same grid whose points `x` and `x'` are at distance at
most one have indices at distance at most one; the same index if `x = x'`. -/
theorem grid_close (a : Nat) {i X X' x x' : Int} (h1 : i + a * X ≤ x ∧ x < i + a * X + a)
    (h2 : i + a * X' ≤ x' ∧ x' < i + a * X' + a) (hx : x' ≤ x + 1 ∧ x ≤ x' + 1) :
    X' ≤ X + 1 ∧ X ≤ X' + 1 ∧ (x = x' → X = X') := by
  have far : ∀ {X X' x x' : Int}, i + a * X ≤ x ∧ x < i + a * X + a →
      i + a * X' ≤ x' ∧ x' < i + a * X' + a → x' ≤ x + 1 → X' ≤ X + 1 := by
    intro X X' x x' h1 h2 hx
    apply Classical.byContradiction
    intro hlt
    have : (a : Int) * (X + 2) ≤ a * X' := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_add] at this
    omega
  refine ⟨far h1 h2 hx.1, far h2 h1 hx.2, fun e => ?_⟩
  subst e
  have := mul_add_unique a (u := x - i - a * X) (u' := x - i - a * X') (X := X) (X' := X')
    (by omega) (by omega) (by omega)
  exact this.1

/-! ### Grids of bricks -/

/-- The lower left cell of the brick with index `Z` in the grid of class `(i, j)`. -/
def brickAt (a b : Nat) (i j : Int) (Z : Cell) : Cell := (i + a * Z.1, j + b * Z.2)

/-- The index of the brick of the grid of class `(i, j)` that contains the cell `c`. -/
def brickOf (a b : Nat) (i j : Int) (c : Cell) : Cell := ((c.1 - i) / a, (c.2 - j) / b)

theorem inRect_brickOf (a b : Nat) (ha : 0 < a) (hb : 0 < b) (i j : Int) (c : Cell) :
    InRect a b (brickAt a b i j (brickOf a b i j c)) c := by
  obtain ⟨e1, u1, v1⟩ := div_mod_pos a ha (c.1 - i)
  obtain ⟨e2, u2, v2⟩ := div_mod_pos b hb (c.2 - j)
  unfold InRect brickAt brickOf
  dsimp only
  omega

/-- The brick of a grid that contains a cell is unique. -/
theorem brickOf_eq (a b : Nat) {i j : Int} {Z : Cell} {c : Cell}
    (h : InRect a b (brickAt a b i j Z) c) : brickOf a b i j c = Z := by
  unfold InRect brickAt at h
  dsimp only at h
  by_cases ha : 0 < a
  · by_cases hb : 0 < b
    · obtain ⟨e1, u1, v1⟩ := div_mod_pos a ha (c.1 - i)
      obtain ⟨e2, u2, v2⟩ := div_mod_pos b hb (c.2 - j)
      have k1 := mul_add_unique a (X := (c.1 - i) / a) (X' := Z.1) (u := (c.1 - i) % a)
        (u' := c.1 - i - a * Z.1) ⟨u1, v1⟩ (by omega) (by omega)
      have k2 := mul_add_unique b (X := (c.2 - j) / b) (X' := Z.2) (u := (c.2 - j) % b)
        (u' := c.2 - j - b * Z.2) ⟨u2, v2⟩ (by omega) (by omega)
      unfold brickOf
      rw [k1.1, k2.1]
    · omega
  · omega

theorem brickOf_brickAt (a b : Nat) (ha : 0 < a) (hb : 0 < b) (i j : Int) (Z : Cell) :
    brickOf a b i j (brickAt a b i j Z) = Z :=
  brickOf_eq a b (c := brickAt a b i j Z) (by unfold InRect brickAt; dsimp only; omega)

/-- A rectangle of size `a w × b h` on the grid of class `(i, j)` is the union of the bricks of
the grid whose indices lie in the rectangle `w × h`. -/
theorem inRect_scaled (a b : Nat) (ha : 0 < a) (hb : 0 < b) (i j : Int) (w h : Nat)
    (P c : Cell) :
    InRect (a * w) (b * h) (brickAt a b i j P) c ↔
      ∃ Z, InRect w h P Z ∧ InRect a b (brickAt a b i j Z) c := by
  unfold InRect brickAt
  simp only [Int.natCast_mul]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨X, hX1, hX2, hX3, hX4⟩ := (interval_decomp a ha i P.1 w c.1).mp ⟨h1, h2⟩
    obtain ⟨Y, hY1, hY2, hY3, hY4⟩ := (interval_decomp b hb j P.2 h c.2).mp ⟨h3, h4⟩
    exact ⟨(X, Y), ⟨hX1, hX2, hY1, hY2⟩, ⟨hX3, hX4, hY3, hY4⟩⟩
  · rintro ⟨Z, ⟨hX1, hX2, hY1, hY2⟩, ⟨hX3, hX4, hY3, hY4⟩⟩
    obtain ⟨k1, k2⟩ := (interval_decomp a ha i P.1 w c.1).mpr ⟨Z.1, hX1, hX2, hX3, hX4⟩
    obtain ⟨k3, k4⟩ := (interval_decomp b hb j P.2 h c.2).mpr ⟨Z.2, hY1, hY2, hY3, hY4⟩
    exact ⟨k1, k2, k3, k4⟩

/-- Every cell is the brick anchor of its class: `q = brickAt (q.1 % a) (q.2 % b) Z`. -/
theorem brickAt_class (a b : Nat) (q : Cell) :
    brickAt a b (q.1 % a) (q.2 % b) (q.1 / a, q.2 / b) = q := by
  have h1 := Int.mul_ediv_add_emod q.1 a
  have h2 := Int.mul_ediv_add_emod q.2 b
  unfold brickAt
  ext <;> dsimp only <;> omega

/-- The class of a brick anchor is unique. -/
theorem brickAt_inj (a b : Nat) {i j i' j' : Int} {Z Z' : Cell} (hi : 0 ≤ i ∧ i < a)
    (hj : 0 ≤ j ∧ j < b) (hi' : 0 ≤ i' ∧ i' < a) (hj' : 0 ≤ j' ∧ j' < b)
    (h : brickAt a b i j Z = brickAt a b i' j' Z') : i = i' ∧ j = j' ∧ Z = Z' := by
  unfold brickAt at h
  have e1 : (a : Int) * Z.1 + i = a * Z'.1 + i' := by
    have := congrArg Prod.fst h; dsimp only at this; omega
  have e2 : (b : Int) * Z.2 + j = b * Z'.2 + j' := by
    have := congrArg Prod.snd h; dsimp only at this; omega
  have k1 := mul_add_unique a hi hi' e1
  have k2 := mul_add_unique b hj hj' e2
  exact ⟨k1.2, k2.2, Prod.ext k1.1 k2.1⟩

/-- Cells in two bricks of the same grid that are adjacent lie in the same brick or in adjacent
bricks. -/
theorem brick_adjacent (a b : Nat) {i j : Int} {Z Z' c d : Cell}
    (hc : InRect a b (brickAt a b i j Z) c) (hd : InRect a b (brickAt a b i j Z') d)
    (hadj : Adjacent c d) : Z = Z' ∨ Adjacent Z Z' := by
  unfold InRect brickAt at hc hd
  dsimp only at hc hd
  have g1 := grid_close a (x := c.1) (x' := d.1) (X := Z.1) (X' := Z'.1) (i := i)
    ⟨hc.1, hc.2.1⟩ ⟨hd.1, hd.2.1⟩ (by unfold Adjacent at hadj; omega)
  have g2 := grid_close b (x := c.2) (x' := d.2) (X := Z.2) (X' := Z'.2) (i := j)
    ⟨hc.2.2.1, hc.2.2.2⟩ ⟨hd.2.2.1, hd.2.2.2⟩ (by unfold Adjacent at hadj; omega)
  unfold Adjacent at hadj ⊢
  rcases hadj with ⟨e, _⟩ | ⟨e, _⟩
  · have := g1.2.2 e
    by_cases e2 : Z.2 = Z'.2
    · exact Or.inl (Prod.ext this e2)
    · exact Or.inr (Or.inl ⟨this, by omega⟩)
  · have := g2.2.2 e
    by_cases e1 : Z.1 = Z'.1
    · exact Or.inl (Prod.ext e1 this)
    · exact Or.inr (Or.inr ⟨this, by omega⟩)

/-! ### Refinement into bricks -/

/-- The bricks of a placed rectangle whose sides are multiples of `a` and `b`. -/
def bricksOf (a b : Nat) (t : Nat × Nat × Cell) : List (Nat × Nat × Cell) :=
  (List.range (t.1 / a)).flatMap (fun (k : Nat) => (List.range (t.2.1 / b)).map
    (fun (l : Nat) => (a, b, (t.2.2.1 + a * (k : Int), t.2.2.2 + b * (l : Int)))))

theorem mem_bricksOf (a b : Nat) (t u : Nat × Nat × Cell) :
    u ∈ bricksOf a b t ↔ ∃ k l : Nat, k < t.1 / a ∧ l < t.2.1 / b ∧
      u = (a, b, (t.2.2.1 + a * (k : Int), t.2.2.2 + b * (l : Int))) := by
  unfold bricksOf
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨k, hk, l, hl, rfl⟩
    exact ⟨k, l, hk, hl, rfl⟩
  · rintro ⟨k, l, hk, hl, rfl⟩
    exact ⟨k, hk, l, hl, rfl⟩

/-- A placed rectangle is the union of its bricks. -/
theorem covers_bricksOf (a b : Nat) (ha : 0 < a) (hb : 0 < b) (t : Nat × Nat × Cell)
    (hw : a ∣ t.1) (hh : b ∣ t.2.1) (c : Cell) :
    Covers t c ↔ ∃ u, u ∈ bricksOf a b t ∧ Covers u c := by
  have ew : ((t.1 : Nat) : Int) = a * ((t.1 / a : Nat) : Int) := by
    rw [← Int.natCast_mul, Nat.mul_div_cancel' hw]
  have eh : ((t.2.1 : Nat) : Int) = b * ((t.2.1 / b : Nat) : Int) := by
    rw [← Int.natCast_mul, Nat.mul_div_cancel' hh]
  have dx := interval_decomp a ha t.2.2.1 0 ((t.1 / a : Nat) : Int) c.1
  have dy := interval_decomp b hb t.2.2.2 0 ((t.2.1 / b : Nat) : Int) c.2
  simp only [Int.mul_zero, Int.add_zero, Int.zero_add] at dx dy
  unfold Covers InRect
  rw [ew, eh]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨X, hX1, hX2, hX3, hX4⟩ := dx.mp ⟨h1, h2⟩
    obtain ⟨Y, hY1, hY2, hY3, hY4⟩ := dy.mp ⟨h3, h4⟩
    refine ⟨(a, b, (t.2.2.1 + a * ((X.toNat : Nat) : Int), t.2.2.2 + b * ((Y.toNat : Nat) : Int))),
      (mem_bricksOf a b t _).mpr ⟨X.toNat, Y.toNat, by omega, by omega, rfl⟩, ?_⟩
    have ex : ((X.toNat : Nat) : Int) = X := Int.toNat_of_nonneg hX1
    have ey : ((Y.toNat : Nat) : Int) = Y := Int.toNat_of_nonneg hY1
    dsimp only
    rw [ex, ey]
    omega
  · rintro ⟨u, hu, hcu⟩
    obtain ⟨k, l, hk, hl, rfl⟩ := (mem_bricksOf a b t u).mp hu
    dsimp only at hcu
    obtain ⟨k1, k2⟩ := dx.mpr ⟨k, by omega, by omega, hcu.1, hcu.2.1⟩
    obtain ⟨k3, k4⟩ := dy.mpr ⟨l, by omega, by omega, hcu.2.2.1, hcu.2.2.2⟩
    exact ⟨k1, k2, k3, k4⟩

theorem pairwise_bricksOf (a b : Nat) (ha : 0 < a) (hb : 0 < b) (t : Nat × Nat × Cell) :
    (bricksOf a b t).Pairwise (fun u u' => ∀ c, ¬ (Covers u c ∧ Covers u' c)) := by
  unfold bricksOf
  refine List.pairwise_flatMap.mpr ⟨fun k _ => ?_, ?_⟩
  · refine List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun {l l'} hll c hc => ?_))
    obtain ⟨⟨_, _, h3, h4⟩, ⟨_, _, h3', h4'⟩⟩ := hc
    dsimp only at h3 h4 h3' h4'
    have : (b : Int) * ((l : Int) + 1) ≤ b * (l' : Int) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_add, Int.mul_one] at this
    omega
  · apply List.Pairwise.imp ?_ List.pairwise_lt_range
    intro k k' hkk u hu u' hu' c hc
    simp only [List.mem_map, List.mem_range] at hu hu'
    obtain ⟨l, _, rfl⟩ := hu
    obtain ⟨l', _, rfl⟩ := hu'
    obtain ⟨⟨h1, h2, _, _⟩, ⟨h1', h2', _, _⟩⟩ := hc
    dsimp only at h1 h2 h1' h2'
    have : (a : Int) * ((k : Int) + 1) ≤ a * (k' : Int) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_add, Int.mul_one] at this
    omega

/-- **Refinement.** A tiling by rectangles whose widths are multiples of `a` and heights
multiples of `b` refines to a tiling by bricks. -/
theorem refine_tiling (a b : Nat) (ha : 0 < a) (hb : 0 < b) {sizes : List (Nat × Nat)}
    (hdiv : ∀ z, z ∈ sizes → a ∣ z.1 ∧ b ∣ z.2) {S : Cell → Prop}
    {placed : List (Nat × Nat × Cell)} (h : IsRectTiling sizes S placed) :
    IsRectTiling [(a, b)] S (placed.flatMap (bricksOf a b)) := by
  have hdt : ∀ t, t ∈ placed → a ∣ t.1 ∧ b ∣ t.2.1 := fun t ht => hdiv _ (tiling_size h ht)
  refine ⟨fun u hu => ?_, ?_, fun c => ?_⟩
  · obtain ⟨t, _, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨k, l, _, _, rfl⟩ := (mem_bricksOf a b t u).mp hu
    exact List.mem_singleton.mpr rfl
  · refine List.pairwise_flatMap.mpr ⟨fun t _ => pairwise_bricksOf a b ha hb t, ?_⟩
    refine h.2.1.imp_of_mem (fun {t t'} ht ht' hdis u hu u' hu' c hc => ?_)
    have h1 := (covers_bricksOf a b ha hb t (hdt t ht).1 (hdt t ht).2 c).mpr ⟨u, hu, hc.1⟩
    have h2 := (covers_bricksOf a b ha hb t' (hdt t' ht').1 (hdt t' ht').2 c).mpr ⟨u', hu', hc.2⟩
    exact hdis c ⟨h1, h2⟩
  · rw [h.2.2 c]
    constructor
    · rintro ⟨t, ht, hc⟩
      obtain ⟨u, hu, hcu⟩ := (covers_bricksOf a b ha hb t (hdt t ht).1 (hdt t ht).2 c).mp hc
      exact ⟨u, List.mem_flatMap.mpr ⟨t, ht, hu⟩, hcu⟩
    · rintro ⟨u, hu, hcu⟩
      obtain ⟨t, ht, hu⟩ := List.mem_flatMap.mp hu
      exact ⟨t, ht, (covers_bricksOf a b ha hb t (hdt t ht).1 (hdt t ht).2 c).mpr ⟨u, hu, hcu⟩⟩

/-! ### The classes -/

/-- The reduced sizes `(w / a, h / b)`. -/
def reduceSizes (a b : Nat) (sizes : List (Nat × Nat)) : List (Nat × Nat) :=
  sizes.map (fun z => (z.1 / a, z.2 / b))

/-- The class set of `(i, j)`: the indices `Z` of the bricks of the grid of class `(i, j)` that
belong to the brick tiling `B`. -/
def classSet (a b : Nat) (B : List (Nat × Nat × Cell)) (i j : Int) (Z : Cell) : Prop :=
  (a, b, brickAt a b i j Z) ∈ B

/-- The tile of the class set that corresponds to a tile of the class `(i, j)`. -/
def scaleDown (a b : Nat) (i j : Int) (t : Nat × Nat × Cell) : Nat × Nat × Cell :=
  (t.1 / a, t.2.1 / b, brickOf a b i j t.2.2)

/-- The tile of the class `(i, j)` that corresponds to a tile of the class set. -/
def scaleUp (a b : Nat) (i j : Int) (t : Nat × Nat × Cell) : Nat × Nat × Cell :=
  (a * t.1, b * t.2.1, brickAt a b i j t.2.2)

theorem brickAt_brickOf_of_class (a b : Nat) (ha : 0 < a) (hb : 0 < b) {i j : Int} {p : Cell}
    (hi : p.1 % a = i) (hj : p.2 % b = j) : brickAt a b i j (brickOf a b i j p) = p := by
  have h1 := Int.mul_ediv_add_emod p.1 a
  have h2 := Int.mul_ediv_add_emod p.2 b
  have e1 : (p.1 - i) / a = p.1 / a := by
    rw [show p.1 - i = a * (p.1 / a) by omega, Int.mul_ediv_cancel_left _ (by omega)]
  have e2 : (p.2 - j) / b = p.2 / b := by
    rw [show p.2 - j = b * (p.2 / b) by omega, Int.mul_ediv_cancel_left _ (by omega)]
  unfold brickAt brickOf
  dsimp only
  rw [e1, e2]
  ext <;> dsimp only <;> omega

theorem class_brickAt (a b : Nat) {i j : Int} (hi : 0 ≤ i ∧ i < a) (hj : 0 ≤ j ∧ j < b)
    (Z : Cell) : (brickAt a b i j Z).1 % a = i ∧ (brickAt a b i j Z).2 % b = j := by
  unfold brickAt
  dsimp only
  rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt hi.1 hi.2, Int.emod_eq_of_lt hj.1 hj.2]
  exact ⟨rfl, rfl⟩

/-- A tiling of `D` gives a tiling of every class set by the reduced sizes. -/
theorem tileable_class (a b : Nat) (ha : 0 < a) (hb : 0 < b) {sizes : List (Nat × Nat)}
    (hdiv : ∀ z, z ∈ sizes → a ∣ z.1 ∧ b ∣ z.2) {D : Cell → Prop} (hfin : IsFinite D)
    {B : List (Nat × Nat × Cell)} (hB : IsRectTiling [(a, b)] D B) (hD : Tileable sizes D)
    {i j : Int} (hi : 0 ≤ i ∧ i < a) (hj : 0 ≤ j ∧ j < b) :
    Tileable (reduceSizes a b sizes) (classSet a b B i j) := by
  obtain ⟨placed, hp⟩ := hD
  obtain ⟨cells, hcells⟩ := hfin
  have hdt : ∀ t, t ∈ placed → a ∣ t.1 ∧ b ∣ t.2.1 := fun t ht => hdiv _ (tiling_size hp ht)
  have hR := refine_tiling a b ha hb hdiv hp
  have huniq := tiling_one_unique a b ha hb D cells hcells hB hR
  let P : Nat × Nat × Cell → Bool := fun t => decide (t.2.2.1 % a = i ∧ t.2.2.2 % b = j)
  have hP : ∀ t, P t = true ↔ t.2.2.1 % a = i ∧ t.2.2.2 % b = j := fun t => by
    simp [P]
  -- the brick of an index lies in a tile of the class exactly if the index lies in its
  -- scaled-down copy
  have hcov : ∀ t, P t = true → ∀ Z, (Covers (scaleDown a b i j t) Z ↔
      (a, b, brickAt a b i j Z) ∈ bricksOf a b t) := by
    intro t hPt Z
    obtain ⟨e1, e2⟩ := (hP t).mp hPt
    have hanc := brickAt_brickOf_of_class a b ha hb e1 e2
    generalize hQ : brickOf a b i j t.2.2 = Q at hanc
    have q1 : t.2.2.1 = i + a * Q.1 := by
      have := congrArg Prod.fst hanc; unfold brickAt at this; dsimp only at this; omega
    have q2 : t.2.2.2 = j + b * Q.2 := by
      have := congrArg Prod.snd hanc; unfold brickAt at this; dsimp only at this; omega
    rw [mem_bricksOf]
    unfold scaleDown Covers InRect
    rw [hQ]
    dsimp only
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨(Z.1 - Q.1).toNat, (Z.2 - Q.2).toNat, by omega, by omega, ?_⟩
      have ex : (((Z.1 - Q.1).toNat : Nat) : Int) = Z.1 - Q.1 := Int.toNat_of_nonneg (by omega)
      have ey : (((Z.2 - Q.2).toNat : Nat) : Int) = Z.2 - Q.2 := Int.toNat_of_nonneg (by omega)
      rw [ex, ey]
      unfold brickAt
      rw [Int.mul_sub, Int.mul_sub]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;> dsimp only <;> omega
    · rintro ⟨k, l, hk, hl, e⟩
      have e' := congrArg (fun u => u.2.2) e
      dsimp only at e'
      unfold brickAt at e'
      have f1 := congrArg Prod.fst e'
      have f2 := congrArg Prod.snd e'
      dsimp only at f1 f2
      have g1 : (a : Int) * Z.1 = a * (Q.1 + k) := by rw [Int.mul_add]; omega
      have g2 : (b : Int) * Z.2 = b * (Q.2 + l) := by rw [Int.mul_add]; omega
      have k1 := Int.eq_of_mul_eq_mul_left (by omega) g1
      have k2 := Int.eq_of_mul_eq_mul_left (by omega) g2
      omega
  refine ⟨(placed.filter P).map (scaleDown a b i j), ?_, ?_, fun Z => ?_⟩
  · intro t' ht'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
    have := tiling_size hp (List.mem_filter.mp ht).1
    exact List.mem_map.mpr ⟨_, this, rfl⟩
  · refine List.pairwise_map.mpr ((hp.2.1.filter P).imp_of_mem
      (fun {t t'} ht ht' hdis Z hZ => ?_))
    have hPt := (List.mem_filter.mp ht).2
    have hPt' := (List.mem_filter.mp ht').2
    have m1 := (hcov t hPt Z).mp hZ.1
    have m2 := (hcov t' hPt' Z).mp hZ.2
    have hself : InRect a b (brickAt a b i j Z) (brickAt a b i j Z) := by
      unfold InRect; omega
    have c1 := (covers_bricksOf a b ha hb t (hdt t (List.mem_filter.mp ht).1).1
      (hdt t (List.mem_filter.mp ht).1).2 _).mpr ⟨_, m1, hself⟩
    have c2 := (covers_bricksOf a b ha hb t' (hdt t' (List.mem_filter.mp ht').1).1
      (hdt t' (List.mem_filter.mp ht').1).2 _).mpr ⟨_, m2, hself⟩
    exact hdis _ ⟨c1, c2⟩
  · unfold classSet
    rw [huniq]
    constructor
    · intro hZ
      obtain ⟨t, ht, hu⟩ := List.mem_flatMap.mp hZ
      obtain ⟨k, l, _, _, e⟩ := (mem_bricksOf a b t _).mp hu
      -- the tile belongs to the class
      have e' := congrArg (fun u => u.2.2) e
      dsimp only at e'
      have cl := class_brickAt a b hi hj Z
      rw [e'] at cl
      dsimp only at cl
      rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left] at cl
      have hPt : P t = true := (hP t).mpr cl
      exact ⟨scaleDown a b i j t, List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, hPt⟩, rfl⟩,
        (hcov t hPt Z).mpr hu⟩
    · rintro ⟨t', ht', hZ⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
      have hPt := (List.mem_filter.mp ht).2
      exact List.mem_flatMap.mpr ⟨t, (List.mem_filter.mp ht).1, (hcov t hPt Z).mp hZ⟩

/-- Tilings of all class sets by the reduced sizes give a tiling of `D`. -/
theorem tileable_of_classes (a b : Nat) (ha : 0 < a) (hb : 0 < b) {sizes : List (Nat × Nat)}
    (hdiv : ∀ z, z ∈ sizes → a ∣ z.1 ∧ b ∣ z.2) {D : Cell → Prop}
    {B : List (Nat × Nat × Cell)} (hB : IsRectTiling [(a, b)] D B)
    (h : ∀ i j : Nat, i < a → j < b → Tileable (reduceSizes a b sizes) (classSet a b B i j)) :
    Tileable sizes D := by
  have hex : ∀ i j : Nat, ∃ σ : List (Nat × Nat × Cell), i < a → j < b →
      IsRectTiling (reduceSizes a b sizes) (classSet a b B i j) σ := by
    intro i j
    by_cases hij : i < a ∧ j < b
    · obtain ⟨σ, hσ⟩ := h i j hij.1 hij.2
      exact ⟨σ, fun _ _ => hσ⟩
    · exact ⟨[], fun h1 h2 => absurd ⟨h1, h2⟩ hij⟩
  let σ : Nat → Nat → List (Nat × Nat × Cell) := fun i j => Classical.choose (hex i j)
  have hσ : ∀ i j : Nat, i < a → j < b →
      IsRectTiling (reduceSizes a b sizes) (classSet a b B i j) (σ i j) :=
    fun i j => Classical.choose_spec (hex i j)
  -- a scaled-up tile is the union of the bricks of the indices in the tile
  have hup : ∀ (i j : Nat) t c, Covers (scaleUp a b i j t) c ↔
      ∃ Z, Covers t Z ∧ InRect a b (brickAt a b i j Z) c := by
    intro i j t c
    exact inRect_scaled a b ha hb i j t.1 t.2.1 t.2.2 c
  -- a tile of a class set lies in the class set
  have hmemZ : ∀ (i j : Nat), i < a → j < b → ∀ t, t ∈ σ i j → ∀ Z, Covers t Z →
      (a, b, brickAt a b i j Z) ∈ B :=
    fun i j hi hj t ht Z hZ => tiling_mem (hσ i j hi hj) ht hZ
  refine ⟨(List.range a).flatMap (fun i => (List.range b).flatMap
    (fun j => (σ i j).map (scaleUp a b i j))), ?_, ?_, fun c => ?_⟩
  · -- sizes
    intro u hu
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hu
    obtain ⟨i, hi, j, hj, t, ht, rfl⟩ := hu
    have hsz := tiling_size (hσ i j hi hj) ht
    obtain ⟨z, hz, ez⟩ := List.mem_map.mp hsz
    have e1 : t.1 = z.1 / a := (congrArg Prod.fst ez).symm
    have e2 : t.2.1 = z.2 / b := (congrArg Prod.snd ez).symm
    unfold scaleUp
    dsimp only
    rw [e1, e2, Nat.mul_div_cancel' (hdiv z hz).1, Nat.mul_div_cancel' (hdiv z hz).2]
    exact hz
  · -- pairwise disjoint
    -- two scaled-up tiles of the same class
    have same : ∀ i j : Nat, i < a → j < b →
        ((σ i j).map (scaleUp a b i j)).Pairwise
          (fun u u' => ∀ c, ¬ (Covers u c ∧ Covers u' c)) := by
      intro i j hi hj
      refine List.pairwise_map.mpr ((hσ i j hi hj).2.1.imp (fun {t t'} hdis c hc => ?_))
      obtain ⟨Z, hZ, hcZ⟩ := (hup i j t c).mp hc.1
      obtain ⟨Z', hZ', hcZ'⟩ := (hup i j t' c).mp hc.2
      have e1 := brickOf_eq a b hcZ
      have e2 := brickOf_eq a b hcZ'
      rw [e1] at e2
      subst e2
      exact hdis Z ⟨hZ, hZ'⟩
    -- two scaled-up tiles of different classes
    have diff : ∀ i j i' j' : Nat, i < a → j < b → i' < a → j' < b → (i, j) ≠ (i', j') →
        ∀ u, u ∈ (σ i j).map (scaleUp a b i j) → ∀ u', u' ∈ (σ i' j').map (scaleUp a b i' j') →
        ∀ c, ¬ (Covers u c ∧ Covers u' c) := by
      intro i j i' j' hi hj hi' hj' hne u hu u' hu' c hc
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hu'
      obtain ⟨Z, hZ, hcZ⟩ := (hup i j t c).mp hc.1
      obtain ⟨Z', hZ', hcZ'⟩ := (hup i' j' t' c).mp hc.2
      have m1 := hmemZ i j hi hj t ht Z hZ
      have m2 := hmemZ i' j' hi' hj' t' ht' Z' hZ'
      have e := tiling_eq_of_covers hB m1 m2 hcZ hcZ'
      have e' := congrArg (fun u => u.2.2) e
      dsimp only at e'
      have := brickAt_inj a b (by omega) (by omega) (by omega) (by omega) e'
      apply hne
      have k1 : i = i' := by omega
      have k2 : j = j' := by omega
      rw [k1, k2]
    refine List.pairwise_flatMap.mpr ⟨fun i hi => ?_, ?_⟩
    · have hi := List.mem_range.mp hi
      refine List.pairwise_flatMap.mpr ⟨fun j hj => same i j hi (List.mem_range.mp hj), ?_⟩
      refine List.pairwise_lt_range.imp_of_mem (fun {j j'} hj hj' hjj u hu u' hu' => ?_)
      exact diff i j i j' hi (List.mem_range.mp hj) hi (List.mem_range.mp hj')
        (by intro e; cases e; omega) u hu u' hu'
    · refine List.pairwise_lt_range.imp_of_mem (fun {i i'} hi hi' hii u hu u' hu' => ?_)
      obtain ⟨j, hj, hu⟩ := List.mem_flatMap.mp hu
      obtain ⟨j', hj', hu'⟩ := List.mem_flatMap.mp hu'
      exact diff i j i' j' (List.mem_range.mp hi) (List.mem_range.mp hj)
        (List.mem_range.mp hi') (List.mem_range.mp hj') (by intro e; cases e; omega) u hu u' hu'
  · -- union
    constructor
    · intro hc
      obtain ⟨q, hq, hcq⟩ := tiling_cover hB hc
      have hsz := List.mem_singleton.mp (tiling_size hB hq)
      have eq : q = (a, b, q.2.2) := by
        obtain ⟨q1, q2, q3⟩ := q
        have e1 : q1 = a := congrArg Prod.fst hsz
        have e2 : q2 = b := congrArg Prod.snd hsz
        rw [e1, e2]
      have hcl := brickAt_class a b q.2.2
      obtain ⟨_, u1, v1⟩ := div_mod_pos a ha q.2.2.1
      obtain ⟨_, u2, v2⟩ := div_mod_pos b hb q.2.2.2
      let i : Nat := (q.2.2.1 % a).toNat
      let j : Nat := (q.2.2.2 % b).toNat
      have ei : ((i : Nat) : Int) = q.2.2.1 % a := Int.toNat_of_nonneg u1
      have ej : ((j : Nat) : Int) = q.2.2.2 % b := Int.toNat_of_nonneg u2
      have hi : i < a := by omega
      have hj : j < b := by omega
      let Z : Cell := (q.2.2.1 / a, q.2.2.2 / b)
      have hqZ : brickAt a b i j Z = q.2.2 := by rw [ei, ej]; exact hcl
      have hZ : classSet a b B i j Z := by
        unfold classSet
        rw [hqZ, ← eq]
        exact hq
      obtain ⟨t, ht, hZt⟩ := tiling_cover (hσ i j hi hj) hZ
      refine ⟨scaleUp a b i j t, ?_, (hup i j t c).mpr ⟨Z, hZt, ?_⟩⟩
      · simp only [List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨i, hi, j, hj, t, ht, rfl⟩
      · rw [hqZ]
        rw [eq] at hcq
        exact hcq
    · rintro ⟨u, hu, hcu⟩
      simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hu
      obtain ⟨i, hi, j, hj, t, ht, rfl⟩ := hu
      obtain ⟨Z, hZ, hcZ⟩ := (hup i j t c).mp hcu
      exact tiling_mem hB (hmemZ i j hi hj t ht Z hZ) hcZ

/-- **The reduction by bricks.** Let every rectangle of `sizes` have a width divisible by `a`
and a height divisible by `b`, and let `B` be a tiling of the finite set `D` by bricks `a × b`.
Then `D` has a tiling by `sizes` exactly if every class set of `B` has a tiling by the reduced
sizes. -/
theorem tileable_iff_classes (a b : Nat) (ha : 0 < a) (hb : 0 < b) {sizes : List (Nat × Nat)}
    (hdiv : ∀ z, z ∈ sizes → a ∣ z.1 ∧ b ∣ z.2) {D : Cell → Prop} (hfin : IsFinite D)
    {B : List (Nat × Nat × Cell)} (hB : IsRectTiling [(a, b)] D B) :
    Tileable sizes D ↔
      ∀ i j : Nat, i < a → j < b → Tileable (reduceSizes a b sizes) (classSet a b B i j) := by
  constructor
  · intro hD i j hi hj
    exact tileable_class a b ha hb hdiv hfin hB hD (by omega) (by omega)
  · exact tileable_of_classes a b ha hb hdiv hB

/-- A tiling by rectangles with sides divisible by `a` and `b` implies a tiling by bricks. -/
theorem tileable_bricks (a b : Nat) (ha : 0 < a) (hb : 0 < b) {sizes : List (Nat × Nat)}
    (hdiv : ∀ z, z ∈ sizes → a ∣ z.1 ∧ b ∣ z.2) {D : Cell → Prop} (hD : Tileable sizes D) :
    Tileable [(a, b)] D := by
  obtain ⟨placed, hp⟩ := hD
  exact ⟨_, refine_tiling a b ha hb hdiv hp⟩

end Tiling.Rect2
