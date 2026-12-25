module

public import Tiling.Rect2.BarSides
public import Tiling.Rect2.Bricks
import Lean.Elab.Tactic.Omega

/-!
# A bar and a second rectangle: exchanging the tiles in a rectangle

Let a rectangle `Q` be a union of tiles of a tiling, and let another tiling of `Q` be given.
Replacing the tiles inside `Q` gives a tiling of the same set (`tiling_exchange`). For a labeled
tiling by bars and slabs, labels of the new tiling are obtained by keeping the old labels at
all points that are not strictly inside `Q` and prescribing new labels inside, provided that the
prescribed labels agree with the old ones on the perimeter of `Q` and satisfy the rules of the
new tiles inside `Q` (`LTiling.exchange`).

The *weight* of a labeling is the sum of the heights of the points of the set. Under an
exchange the weight changes by the difference of the sums of the heights of the points strictly
inside `Q` (`weight_exchange`); these sums are written as double sums over ranges (`rsum`).
The file also counts the slabs of a tiling (`nslabs`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-! ### Sums over ranges -/

/-- The sum of `g i` over `i < n`. -/
def rsum (n : Nat) (g : Nat → Nat) : Nat := lsum g (List.range n)

theorem rsum_zero (g : Nat → Nat) : rsum 0 g = 0 := rfl

theorem rsum_succ (n : Nat) (g : Nat → Nat) : rsum (n + 1) g = rsum n g + g n := by
  unfold rsum
  rw [List.range_succ, lsum_append, lsum_cons, lsum_nil]
  omega

theorem rsum_one (g : Nat → Nat) : rsum 1 g = g 0 := by
  rw [rsum_succ, rsum_zero]; omega

theorem rsum_congr {n : Nat} {g g' : Nat → Nat} (h : ∀ i, i < n → g i = g' i) :
    rsum n g = rsum n g' :=
  lsum_congr _ (fun i hi => h i (List.mem_range.mp hi))

theorem rsum_le {n : Nat} {g g' : Nat → Nat} (h : ∀ i, i < n → g i ≤ g' i) :
    rsum n g ≤ rsum n g' :=
  lsum_le _ (fun i hi => h i (List.mem_range.mp hi))

theorem rsum_const (n K : Nat) : rsum n (fun _ => K) = n * K := by
  induction n with
  | zero => rw [rsum_zero, Nat.zero_mul]
  | succ n ih => rw [rsum_succ, ih, Nat.succ_mul]

theorem rsum_add (a b : Nat) (g : Nat → Nat) :
    rsum (a + b) g = rsum a g + rsum b (fun i => g (a + i)) := by
  induction b with
  | zero => rw [Nat.add_zero, rsum_zero, Nat.add_zero]
  | succ b ih => rw [← Nat.add_assoc, rsum_succ, ih, rsum_succ]; omega

theorem lsum_map {α β : Type} (f : β → Nat) (g : α → β) (l : List α) :
    lsum f (l.map g) = lsum (fun a => f (g a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, lsum_cons, lsum_cons, ih]

theorem lsum_flatMap {α β : Type} (f : β → Nat) (g : α → List β) (l : List α) :
    lsum f (l.flatMap g) = lsum (fun a => lsum f (g a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, lsum_append, lsum_cons, ih]

theorem lsum_filter_add {α : Type} (f : α → Nat) (P : α → Bool) (l : List α) :
    lsum f l = lsum f (l.filter P) + lsum f (l.filter (fun a => !P a)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hP : P a
    · rw [List.filter_cons_of_neg (by rw [hP]; decide),
        List.filter_cons_of_pos (by rw [hP]; rfl), lsum_cons, lsum_cons, ih]
      omega
    · rw [List.filter_cons_of_pos hP,
        List.filter_cons_of_neg (by rw [hP]; decide), lsum_cons, lsum_cons, ih]
      omega

theorem le_lsum_of_mem {α : Type} (f : α → Nat) {l : List α} {a : α} (h : a ∈ l) :
    f a ≤ lsum f l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [lsum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-! ### The points strictly inside a rectangle -/

/-- The points strictly inside the rectangle of width `w` and height `h` at `(x₀, y₀)`. -/
def interior (x₀ y₀ : Int) (w h : Nat) : List Cell :=
  (List.range (h - 1)).flatMap (fun (j : Nat) =>
    (List.range (w - 1)).map (fun (i : Nat) => (x₀ + 1 + (i : Int), y₀ + 1 + (j : Int))))

theorem mem_interior (x₀ y₀ : Int) (w h : Nat) (p : Cell) :
    p ∈ interior x₀ y₀ w h ↔ x₀ < p.1 ∧ p.1 < x₀ + w ∧ y₀ < p.2 ∧ p.2 < y₀ + h := by
  unfold interior
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨j, hj, i, hi, rfl⟩
    dsimp only
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(p.2 - y₀ - 1).toNat, by omega, (p.1 - x₀ - 1).toNat, by omega, ?_⟩
    ext <;> dsimp only <;> omega

theorem nodup_interior (x₀ y₀ : Int) (w h : Nat) : (interior x₀ y₀ w h).Nodup := by
  unfold interior
  refine List.pairwise_flatMap.mpr ⟨fun j _ => ?_, ?_⟩
  · refine List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun {i i'} hlt e => ?_))
    have := congrArg Prod.fst e
    dsimp only at this
    omega
  · refine List.pairwise_lt_range.imp (fun {j j'} hlt p hp p' hp' e => ?_)
    simp only [List.mem_map, List.mem_range] at hp hp'
    obtain ⟨i, _, rfl⟩ := hp
    obtain ⟨i', _, rfl⟩ := hp'
    have := congrArg Prod.snd e
    dsimp only at this
    omega

/-- A sum over the points strictly inside a rectangle, as a double sum over the offsets. -/
theorem lsum_interior (g : Int → Int → Nat) (x₀ y₀ : Int) (w h : Nat) :
    lsum (fun p => g (p.1 - x₀) (p.2 - y₀)) (interior x₀ y₀ w h) =
      rsum (h - 1) (fun j => rsum (w - 1) (fun i => g (1 + (i : Int)) (1 + (j : Int)))) := by
  unfold interior rsum
  rw [lsum_flatMap]
  apply lsum_congr
  intro j _
  rw [lsum_map]
  apply lsum_congr
  intro i _
  dsimp only
  rw [show x₀ + 1 + (i : Int) - x₀ = 1 + i by omega, show y₀ + 1 + (j : Int) - y₀ = 1 + j by omega]

/-! ### Weight and number of slabs -/

/-- The weight of a labeling: the sum of the heights of the points of a list. -/
def weight {m s : Nat} (lam : Cell → FP m s) (pts : List Cell) : Nat :=
  lsum (fun p => (lam p).len) pts

/-- The number of slabs (tiles of height `s`) in a list of tiles. -/
def nslabs (s : Nat) (placed : List (Nat × Nat × Cell)) : Nat :=
  lsum (fun t => if t.2.1 = s then 1 else 0) placed

theorem nslabs_pos {s : Nat} {placed : List (Nat × Nat × Cell)} {t : Nat × Nat × Cell}
    (ht : t ∈ placed) (h : t.2.1 = s) : 1 ≤ nslabs s placed := by
  have := le_lsum_of_mem (fun t => if t.2.1 = s then 1 else 0) ht
  rw [ite_eq_left h] at this
  exact this

/-- The number of slabs after the tiles that satisfy `P` are replaced by the tiles `new`. -/
theorem nslabs_exchange (s : Nat) (placed new : List (Nat × Nat × Cell))
    (P : Nat × Nat × Cell → Bool) :
    nslabs s (placed.filter (fun t => !P t) ++ new) + nslabs s (placed.filter P) =
      nslabs s placed + nslabs s new := by
  unfold nslabs
  rw [lsum_append, lsum_filter_add _ P placed]
  omega

/-- **The weight under a local change.** If two labelings agree at all points that are not
strictly inside a rectangle that lies in `D`, their weights differ by the difference of the
sums of the heights of the points strictly inside the rectangle. Here `L` and `L'` give the
labels inside the rectangle in terms of the offsets from its lower left corner. -/
theorem weight_exchange {m s : Nat} {D : Cell → Prop} (lam lam' : Cell → FP m s)
    {pts : List Cell} (hpts : pts.Nodup) (hall : ∀ x y, IsPoint D x y → (x, y) ∈ pts)
    {x₀ y₀ : Int} {w h : Nat} (hQ : ∀ c, InRect w h (x₀, y₀) c → D c)
    (L L' : Int → Int → FP m s)
    (hin : ∀ x y, x₀ < x → x < x₀ + w → y₀ < y → y < y₀ + h →
      lam (x, y) = L (x - x₀) (y - y₀) ∧ lam' (x, y) = L' (x - x₀) (y - y₀))
    (hout : ∀ x y, ¬ (x₀ < x ∧ x < x₀ + w ∧ y₀ < y ∧ y < y₀ + h) → lam' (x, y) = lam (x, y)) :
    weight lam pts +
        rsum (h - 1) (fun j => rsum (w - 1) (fun i => (L' (1 + (i : Int)) (1 + (j : Int))).len)) =
      weight lam' pts +
        rsum (h - 1) (fun j => rsum (w - 1)
          (fun i => (L (1 + (i : Int)) (1 + (j : Int))).len)) := by
  have key := lsum_local (fun p => (lam p).len) (fun p => (lam' p).len) hpts
    (nodup_interior x₀ y₀ w h) (fun p hp => by
      have := (mem_interior x₀ y₀ w h p).mp hp
      exact hall p.1 p.2 (Or.inl (hQ _ (by unfold InRect; dsimp only; omega))))
    (fun p _ hp => by
      have := hout p.1 p.2 (fun hi => hp ((mem_interior x₀ y₀ w h p).mpr hi))
      show (lam p).len = (lam' p).len
      rw [show lam' p = lam p from this])
  have e1 : lsum (fun p => (lam' p).len) (interior x₀ y₀ w h) =
      lsum (fun p => (L' (p.1 - x₀) (p.2 - y₀)).len) (interior x₀ y₀ w h) := by
    apply lsum_congr
    intro p hp
    have := (mem_interior x₀ y₀ w h p).mp hp
    have h2 := (hin p.1 p.2 this.1 this.2.1 this.2.2.1 this.2.2.2).2
    show (lam' p).len = _
    rw [show lam' p = L' (p.1 - x₀) (p.2 - y₀) from h2]
  have e2 : lsum (fun p => (lam p).len) (interior x₀ y₀ w h) =
      lsum (fun p => (L (p.1 - x₀) (p.2 - y₀)).len) (interior x₀ y₀ w h) := by
    apply lsum_congr
    intro p hp
    have := (mem_interior x₀ y₀ w h p).mp hp
    have h2 := (hin p.1 p.2 this.1 this.2.1 this.2.2.1 this.2.2.2).1
    show (lam p).len = _
    rw [show lam p = L (p.1 - x₀) (p.2 - y₀) from h2]
  rw [e1, e2, lsum_interior (fun i j => (L' i j).len),
    lsum_interior (fun i j => (L i j).len)] at key
  unfold weight
  omega

/-! ### Exchanging tiles -/

/-- **Replacing the tiles inside a set.** If `Q` is the union of the tiles of a tiling of `D`
that satisfy `P` and `new` is a tiling of `Q`, the other tiles together with `new` form a
tiling of `D`. -/
theorem tiling_exchange {sizes : List (Nat × Nat)} {D Q : Cell → Prop}
    {placed new : List (Nat × Nat × Cell)} (h : IsRectTiling sizes D placed)
    (P : Nat × Nat × Cell → Bool)
    (hQ : ∀ c, Q c ↔ ∃ t, t ∈ placed ∧ P t = true ∧ Covers t c)
    (hnew : IsRectTiling sizes Q new) :
    IsRectTiling sizes D (placed.filter (fun t => !P t) ++ new) := by
  refine tiling_append (tiling_diff h P hQ) hnew (fun c hc hc' => hc.2 hc') (fun c => ?_)
  constructor
  · intro hc
    by_cases hq : Q c
    · exact Or.inr hq
    · exact Or.inl ⟨hc, hq⟩
  · rintro (hc | hc)
    · exact hc.1
    · obtain ⟨t, ht, _, hct⟩ := (hQ c).mp hc
      exact tiling_mem h ht hct

/-- The lower left cell of a tile with positive sides belongs to the tile. -/
theorem covers_anchor {sizes : List (Nat × Nat)} {S : Cell → Prop}
    {placed : List (Nat × Nat × Cell)} (h : IsRectTiling sizes S placed)
    (hpos : ∀ z, z ∈ sizes → 0 < z.1 ∧ 0 < z.2) {t : Nat × Nat × Cell} (ht : t ∈ placed) :
    Covers t t.2.2 := by
  have := hpos _ (tiling_size h ht)
  unfold Covers InRect
  dsimp only at this ⊢
  omega

/-- If a set `Q` is a union of tiles of a tiling with positive sides, it is the union of the
tiles whose lower left cell lies in `Q`, and each of these tiles lies in `Q`. -/
theorem union_old {sizes : List (Nat × Nat)} {S : Cell → Prop}
    {placed : List (Nat × Nat × Cell)} (h : IsRectTiling sizes S placed)
    (hpos : ∀ z, z ∈ sizes → 0 < z.1 ∧ 0 < z.2) {Q : Cell → Prop} [DecidablePred Q]
    (hold : ∀ c, Q c → ∃ t, t ∈ placed ∧ Covers t c ∧ ∀ d, Covers t d → Q d) :
    (∀ c, Q c ↔ ∃ t, t ∈ placed ∧ decide (Q t.2.2) = true ∧ Covers t c) ∧
      (∀ t, t ∈ placed → Q t.2.2 → ∀ d, Covers t d → Q d) := by
  have sub : ∀ t, t ∈ placed → Q t.2.2 → ∀ d, Covers t d → Q d := by
    intro t ht hq d hd
    obtain ⟨t', ht', hc', hsub⟩ := hold _ hq
    have e := tiling_eq_of_covers h ht ht' (covers_anchor h hpos ht) hc'
    rw [e] at hd
    exact hsub d hd
  refine ⟨fun c => ⟨fun hc => ?_, fun ⟨t, ht, hq, hc⟩ => sub t ht (of_decide_eq_true hq) c hc⟩,
    sub⟩
  obtain ⟨t, ht, hct, hsub⟩ := hold c hc
  exact ⟨t, ht, decide_eq_true (hsub _ (covers_anchor h hpos ht)), hct⟩

/-- The sides of a bar `m × 1` and of a slab `r × s` are positive. -/
theorem tile_pos {m r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r) :
    ∀ z, z ∈ barSizes m r s → 0 < z.1 ∧ 0 < z.2 := by
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  · exact ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- **Exchange with labels.** Let the rectangle `Q` of width `w` and height `h` at `(x₀, y₀)` be
a union of tiles of a labeled tiling, let `new` be a tiling of `Q` by bars and slabs, and let
`L i j` be an element of the group for all offsets `(i, j)`, such that `L` agrees with the
labels on the perimeter of `Q` and satisfies the rules of the tiles `new` in `Q`. Then the
tiles outside `Q` together with `new`, and the labels that are `L` strictly inside `Q` and the
old labels elsewhere, form a labeled tiling. -/
theorem LTiling.exchange {m r s : Nat} {D : Cell → Prop} (T : LTiling m r s D) (hm : 2 ≤ m)
    (hs : 2 ≤ s) (hr : 1 ≤ r) {x₀ y₀ : Int} {w h : Nat}
    (hold : ∀ c, InRect w h (x₀, y₀) c →
      ∃ t, t ∈ T.placed ∧ Covers t c ∧ ∀ d, Covers t d → InRect w h (x₀, y₀) d)
    {new : List (Nat × Nat × Cell)}
    (hnew : IsRectTiling (barSizes m r s) (InRect w h (x₀, y₀)) new) (L : Int → Int → FP m s)
    (hper : ∀ i j : Int, 0 ≤ i → i ≤ w → 0 ≤ j → j ≤ h → (i = 0 ∨ i = w ∨ j = 0 ∨ j = h) →
      T.lam (x₀ + i, y₀ + j) = L i j)
    (hL1 : ∀ i j : Int, 0 ≤ i → i < w → 0 ≤ j → j ≤ h →
      (¬ ∃ q, (r, s, q) ∈ new ∧ InRect r s q (x₀ + i, y₀ + j) ∧
        InRect r s q (x₀ + i, y₀ + j - 1)) → L (i + 1) j = (L i j).hz 1)
    (hL2 : ∀ i j : Int, 0 ≤ i → i ≤ w → 0 ≤ j → j < h →
      (¬ ∃ q, (m, 1, q) ∈ new ∧ InRect m 1 q (x₀ + i, y₀ + j) ∧
        InRect m 1 q (x₀ + i - 1, y₀ + j)) → L i (j + 1) = (L i j).vz 1) :
    ∃ T' : LTiling m r s D,
      T'.placed = T.placed.filter (fun t => !decide (InRect w h (x₀, y₀) t.2.2)) ++ new ∧
      ∀ x y, T'.lam (x, y) =
        if x₀ < x ∧ x < x₀ + w ∧ y₀ < y ∧ y < y₀ + h then L (x - x₀) (y - y₀)
        else T.lam (x, y) := by
  obtain ⟨hQ, hsub⟩ := union_old T.tiling (tile_pos hm hs hr) hold
  let placed' := T.placed.filter (fun t => !decide (InRect w h (x₀, y₀) t.2.2)) ++ new
  let lam' : Cell → FP m s := fun p =>
    if x₀ < p.1 ∧ p.1 < x₀ + w ∧ y₀ < p.2 ∧ p.2 < y₀ + h then L (p.1 - x₀) (p.2 - y₀)
    else T.lam p
  have htil : IsRectTiling (barSizes m r s) D placed' := tiling_exchange T.tiling _ hQ hnew
  have hclosed : ∀ x y, x₀ ≤ x → x ≤ x₀ + w → y₀ ≤ y → y ≤ y₀ + h →
      lam' (x, y) = L (x - x₀) (y - y₀) := by
    intro x y h1 h2 h3 h4
    show (if x₀ < x ∧ x < x₀ + w ∧ y₀ < y ∧ y < y₀ + h then L (x - x₀) (y - y₀)
      else T.lam (x, y)) = _
    by_cases hin : x₀ < x ∧ x < x₀ + w ∧ y₀ < y ∧ y < y₀ + h
    · rw [ite_eq_left hin]
    · rw [ite_eq_right hin]
      have := hper (x - x₀) (y - y₀) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [show x₀ + (x - x₀) = x by omega, show y₀ + (y - y₀) = y by omega] at this
      exact this
  have hout : ∀ x y, ¬ (x₀ < x ∧ x < x₀ + w ∧ y₀ < y ∧ y < y₀ + h) →
      lam' (x, y) = T.lam (x, y) := by
    intro x y hn
    show (if x₀ < x ∧ x < x₀ + w ∧ y₀ < y ∧ y < y₀ + h then L (x - x₀) (y - y₀)
      else T.lam (x, y)) = _
    rw [ite_eq_right hn]
  have hmem_new : ∀ t, t ∈ new → t ∈ placed' := fun t ht => List.mem_append_right _ ht
  have hmem_old : ∀ t, t ∈ T.placed → ¬ InRect w h (x₀, y₀) t.2.2 → t ∈ placed' := by
    intro t ht hn
    apply List.mem_append_left
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨ht, hn⟩
  refine ⟨⟨placed', lam', htil, ?_, ?_⟩, rfl, fun x y => rfl⟩
  · -- the rule along the edges to the east
    intro x y hh
    by_cases hA : x₀ ≤ x ∧ x < x₀ + w ∧ y₀ ≤ y ∧ y ≤ y₀ + h
    · rw [hclosed (x + 1) y (by omega) (by omega) (by omega) (by omega),
        hclosed x y (by omega) (by omega) (by omega) (by omega),
        show x + 1 - x₀ = x - x₀ + 1 by omega]
      apply hL1 (x - x₀) (y - y₀) (by omega) (by omega) (by omega) (by omega)
      rintro ⟨q, hq, h1, h2⟩
      rw [show x₀ + (x - x₀) = x by omega, show y₀ + (y - y₀) = y by omega] at h1 h2
      exact hh.2 ⟨q, hmem_new _ hq, h1, h2⟩
    · rw [hout (x + 1) y (by omega), hout x y (by omega)]
      apply T.hrule
      refine ⟨hh.1, ?_⟩
      rintro ⟨q, hq, h1, h2⟩
      by_cases hqQ : InRect w h (x₀, y₀) q
      · have k1 := hsub _ hq hqQ _ h1
        have k2 := hsub _ hq hqQ _ h2
        apply hA
        unfold InRect at k1 k2
        dsimp only at k1 k2
        omega
      · exact hh.2 ⟨q, hmem_old _ hq hqQ, h1, h2⟩
  · -- the rule along the edges to the north
    intro x y hv
    by_cases hA : x₀ ≤ x ∧ x ≤ x₀ + w ∧ y₀ ≤ y ∧ y < y₀ + h
    · rw [hclosed x (y + 1) (by omega) (by omega) (by omega) (by omega),
        hclosed x y (by omega) (by omega) (by omega) (by omega),
        show y + 1 - y₀ = y - y₀ + 1 by omega]
      apply hL2 (x - x₀) (y - y₀) (by omega) (by omega) (by omega) (by omega)
      rintro ⟨q, hq, h1, h2⟩
      rw [show x₀ + (x - x₀) = x by omega, show y₀ + (y - y₀) = y by omega] at h1 h2
      exact hv.2 ⟨q, hmem_new _ hq, h1, h2⟩
    · rw [hout x (y + 1) (by omega), hout x y (by omega)]
      apply T.vrule
      refine ⟨hv.1, ?_⟩
      rintro ⟨q, hq, h1, h2⟩
      by_cases hqQ : InRect w h (x₀, y₀) q
      · have k1 := hsub _ hq hqQ _ h1
        have k2 := hsub _ hq hqQ _ h2
        apply hA
        unfold InRect at k1 k2
        dsimp only at k1 k2
        omega
      · exact hv.2 ⟨q, hmem_old _ hq hqQ, h1, h2⟩

/-- The bricks of a rectangle whose sides are multiples of `a` and `b` tile the rectangle. -/
theorem bricksOf_tiling (a b : Nat) (ha : 0 < a) (hb : 0 < b) (t : Nat × Nat × Cell)
    (hw : a ∣ t.1) (hh : b ∣ t.2.1) : IsRectTiling [(a, b)] (Covers t) (bricksOf a b t) := by
  refine ⟨fun u hu => ?_, pairwise_bricksOf a b ha hb t,
    fun c => covers_bricksOf a b ha hb t hw hh c⟩
  obtain ⟨k, l, _, _, rfl⟩ := (mem_bricksOf a b t u).mp hu
  exact List.mem_singleton.mpr rfl

end Tiling.Rect2
