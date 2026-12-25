module

public import Tiling.Rect2.GenTrans
import Lean.Elab.Tactic.Omega

/-!
# Reflecting the vertical coordinate

The reflection of the vertical coordinate maps the cell `(x, y)` to `(x, -y - 1)`, the point
`(x, y)` to `(x, -y)`, and a rectangle `w × h` at `(x, y)` to the rectangle `w × h` at
`(x, -y - h)` (`rfD`, `rfTile`). It maps tilings to tilings (`tiling_rf`) and regions to regions
(`isRegion_rf`). A north step becomes a south step, so a labeling is transported with the
automorphism of `⟨H, V | H^a = V^b = 1⟩` that inverts `V` and fixes `H` (`FP.flip false`,
`isLabeling_rf`). This automorphism maps every coset `g⟨H⟩` or `g⟨V⟩` to the coset of the same
kind of the image of `g`, and it fixes both roots `⟨H⟩` and `⟨V⟩`; so it preserves the heights of
nodes (`height_flip`), and the reflection preserves the heights of edges (`htE_rf`, `htN_rf`) and
exchanges the exterior edges with the region below and with the region above them (`extE_rf`).

The file also records that the reflection in the diagonal maps regions to regions
(`isRegion_tr`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-! ### Inverting the generator of one kind -/

/-- `-x mod p` in terms of `x mod p`. -/
theorem rexp_neg {p : Nat} (hp : 0 < p) (x : Int) :
    rexp p (-x) = if rexp p x = 0 then 0 else p - rexp p x := by
  have h1 := rexp_cast hp x
  have h2 := rexp_cast hp (-x)
  have h3 := Int.emod_nonneg x (b := (p : Int)) (by omega)
  have h4 := Int.emod_lt_of_pos x (b := (p : Int)) (by omega)
  rw [Int.neg_emod, Int.natAbs_natCast] at h2
  by_cases hd : (p : Int) ∣ x
  · rw [ite_eq_left hd] at h2
    have : rexp p x = 0 := (rexp_eq_zero_iff hp x).mpr hd
    rw [ite_eq_left this]
    omega
  · rw [ite_eq_right hd] at h2
    have : rexp p x ≠ 0 := fun e => hd ((rexp_eq_zero_iff hp x).mp e)
    rw [ite_eq_right this]
    omega

namespace FP

variable {m s : Nat}

/-- The word with the exponent `e` of every syllable of the kind `k` replaced by `p - e`, where `p`
is the period of the kind `k`: the word of the image under the inversion of that generator. -/
def flipW (m s : Nat) (k : Bool) (w : List (Bool × Nat)) : List (Bool × Nat) :=
  w.map (fun x => if x.1 = k then (x.1, per m s x.1 - x.2) else x)

theorem flipW_cons (k : Bool) (x : Bool × Nat) (w : List (Bool × Nat)) :
    flipW m s k (x :: w) = (if x.1 = k then (x.1, per m s x.1 - x.2) else x) :: flipW m s k w :=
  rfl

theorem head_flipW (k : Bool) {w : List (Bool × Nat)} {y : Bool × Nat}
    (h : (flipW m s k w).head? = some y) : ∃ z, w.head? = some z ∧ z.1 = y.1 := by
  cases w with
  | nil => cases h
  | cons z w =>
    rw [flipW_cons] at h
    simp only [List.head?_cons, Option.some.injEq] at h
    refine ⟨z, rfl, ?_⟩
    rw [← h]
    by_cases hz : z.1 = k
    · rw [ite_eq_left hz]
    · rw [ite_eq_right hz]

theorem red_flipW (k : Bool) : ∀ {w : List (Bool × Nat)}, Red m s w → Red m s (flipW m s k w)
  | [], _ => trivial
  | x :: w, h => by
    have ih := red_flipW k h.2.2.2
    rw [flipW_cons]
    have hhead : ∀ y, (flipW m s k w).head? = some y →
        y.1 ≠ (if x.1 = k then (x.1, per m s x.1 - x.2) else x).1 := by
      intro y hy
      obtain ⟨z, hz, e⟩ := head_flipW k hy
      have := h.2.2.1 z hz
      by_cases hx : x.1 = k
      · rw [ite_eq_left hx]; dsimp only; rw [← e]; exact this
      · rw [ite_eq_right hx]; rw [← e]; exact this
    by_cases hx : x.1 = k
    · have hh : (if x.1 = k then (x.1, per m s x.1 - x.2) else x) = (x.1, per m s x.1 - x.2) :=
        ite_eq_left hx
      refine ⟨?_, ?_, hhead, ih⟩ <;> rw [hh] <;> dsimp only <;>
        (have := h.1; have := h.2.1; omega)
    · have hh : (if x.1 = k then (x.1, per m s x.1 - x.2) else x) = x := ite_eq_right hx
      refine ⟨?_, ?_, hhead, ih⟩ <;> rw [hh]
      · exact h.1
      · exact h.2.1

/-- The automorphism of `⟨H, V | H^m = V^s = 1⟩` that inverts the generator of the kind `k` and
fixes the other generator. -/
def flip (k : Bool) (g : FP m s) : FP m s := ⟨flipW m s k g.word, red_flipW k g.red⟩

theorem flipW_actW (k j : Bool) (a : Int) {w : List (Bool × Nat)} (hw : Red m s w) :
    flipW m s k (actW m s j a w) = actW m s j (if j = k then -a else a) (flipW m s k w) := by
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl]
    by_cases hp : per m s j = 0
    · -- no syllable of this kind
      have hne : ∀ y, w.head? = some y → y.1 ≠ j := by
        intro y hy e
        cases w with
        | nil => cases hy
        | cons x w =>
          simp only [List.head?_cons, Option.some.injEq] at hy
          subst hy
          have := hw.2.1; rw [e, hp] at this; omega
      have hne' : ∀ y, (flipW m s j w).head? = some y → y.1 ≠ j := by
        intro y hy
        obtain ⟨z, hz, e⟩ := head_flipW j hy
        rw [← e]; exact hne z hz
      rw [actW_ne j a hne, actW_ne j (-a) hne']
      unfold rexp
      rw [ite_eq_left hp, ite_eq_left hp]
      rfl
    · have hp' : 0 < per m s j := by omega
      cases w with
      | nil =>
        show flipW m s j (if 0 < rexp (per m s j) a then [(j, rexp (per m s j) a)] else []) =
          (if 0 < rexp (per m s j) (-a) then [(j, rexp (per m s j) (-a))] else [])
        rw [rexp_neg hp']
        by_cases h0 : rexp (per m s j) a = 0
        · rw [ite_eq_left h0, h0]; rfl
        · have := rexp_lt (show 0 < rexp (per m s j) a by omega)
          rw [ite_eq_right h0, ite_eq_left (show 0 < rexp (per m s j) a by omega),
            ite_eq_left (show 0 < per m s j - rexp (per m s j) a by omega)]
          show [(if j = j then (j, per m s j - rexp (per m s j) a) else _)] = _
          rw [ite_eq_left rfl]
      | cons x w' =>
        have hw' := hw.2.2.2
        rw [actW_cons, flipW_cons, actW_cons]
        by_cases hx : x.1 = j
        · have hxe : x.2 < per m s j := by rw [← hx]; exact hw.2.1
          rw [ite_eq_left hx, ite_eq_left hx]
          dsimp only
          rw [ite_eq_left hx]
          have hc : rexp (per m s j) (((per m s x.1 - x.2 : Nat) : Int) + -a) =
              rexp (per m s j) (-((x.2 : Int) + a)) := by
            apply rexp_congr
            rw [hx, show ((per m s j - x.2 : Nat) : Int) + -a =
              -((x.2 : Int) + a) + (per m s j : Int) by omega, Int.add_emod_right]
          rw [hc, rexp_neg hp']
          by_cases h0 : rexp (per m s j) ((x.2 : Int) + a) = 0
          · rw [ite_eq_left h0, h0, ite_eq_right (Nat.lt_irrefl 0), ite_eq_right (Nat.lt_irrefl 0)]
          · have := rexp_lt (show 0 < rexp (per m s j) ((x.2 : Int) + a) by omega)
            rw [ite_eq_right h0, ite_eq_left (show 0 < rexp (per m s j) ((x.2 : Int) + a) by omega),
              ite_eq_left (show 0 < per m s j - rexp (per m s j) ((x.2 : Int) + a) by omega),
              flipW_cons, ite_eq_left rfl]
        · rw [ite_eq_right hx, ite_eq_right hx]
          rw [ite_eq_right hx, rexp_neg hp']
          by_cases h0 : rexp (per m s j) a = 0
          · rw [ite_eq_left h0, h0, ite_eq_right (Nat.lt_irrefl 0), ite_eq_right (Nat.lt_irrefl 0),
              flipW_cons, ite_eq_right hx]
          · have := rexp_lt (show 0 < rexp (per m s j) a by omega)
            rw [ite_eq_right h0, ite_eq_left (show 0 < rexp (per m s j) a by omega),
              ite_eq_left (show 0 < per m s j - rexp (per m s j) a by omega),
              flipW_cons, flipW_cons, ite_eq_left rfl, ite_eq_right hx]
  · rw [ite_eq_right hjk]
    cases w with
    | nil =>
      show flipW m s k (if 0 < rexp (per m s j) a then [(j, rexp (per m s j) a)] else []) =
        (if 0 < rexp (per m s j) a then [(j, rexp (per m s j) a)] else [])
      by_cases h0 : 0 < rexp (per m s j) a
      · rw [ite_eq_left h0]
        show [(if j = k then _ else (j, rexp (per m s j) a))] = _
        rw [ite_eq_right hjk]
      · rw [ite_eq_right h0]; rfl
    | cons x w' =>
      rw [actW_cons, flipW_cons, actW_cons]
      by_cases hx : x.1 = k
      · have hxj : ¬ x.1 = j := by rw [hx]; exact fun e => hjk e.symm
        rw [ite_eq_right hxj, ite_eq_left hx]
        dsimp only
        rw [ite_eq_right hxj]
        by_cases h0 : 0 < rexp (per m s j) a
        · rw [ite_eq_left h0, ite_eq_left h0, flipW_cons, flipW_cons, ite_eq_right hjk,
            ite_eq_left hx]
        · rw [ite_eq_right h0, ite_eq_right h0, flipW_cons, ite_eq_left hx]
      · rw [ite_eq_right hx]
        by_cases hxj : x.1 = j
        · rw [ite_eq_left hxj, ite_eq_left hxj]
          by_cases h0 : 0 < rexp (per m s j) ((x.2 : Int) + a)
          · rw [ite_eq_left h0, ite_eq_left h0, flipW_cons, ite_eq_right hjk]
          · rw [ite_eq_right h0, ite_eq_right h0]
        · rw [ite_eq_right hxj, ite_eq_right hxj]
          by_cases h0 : 0 < rexp (per m s j) a
          · rw [ite_eq_left h0, ite_eq_left h0, flipW_cons, flipW_cons, ite_eq_right hjk,
              ite_eq_right hx]
          · rw [ite_eq_right h0, ite_eq_right h0, flipW_cons, ite_eq_right hx]

/-- The inversion of the generator of the kind `k` maps `g X^a` to `flip(g) X^(-a)` for the
generator `X` of the kind `k`, and `g Y^a` to `flip(g) Y^a` for the other generator. -/
theorem flip_act (k j : Bool) (g : FP m s) (a : Int) :
    flip k (g.act j a) = (flip k g).act j (if j = k then -a else a) :=
  ext' (flipW_actW k j a g.red)

theorem flip_hz_V (g : FP m s) (a : Int) : flip false (g.hz a) = (flip false g).hz a := by
  have := flip_act false true g a
  rw [ite_eq_right (by decide)] at this
  exact this

theorem flip_vz_V (g : FP m s) (b : Int) : flip false (g.vz b) = (flip false g).vz (-b) := by
  have := flip_act false false g b
  rw [ite_eq_left rfl] at this
  exact this

theorem len_flip (k : Bool) (g : FP m s) : (flip k g).len = g.len := by
  unfold len flip flipW
  exact List.length_map _

theorem stripW_flipW (k j : Bool) (w : List (Bool × Nat)) :
    stripW j (flipW m s k w) = flipW m s k (stripW j w) := by
  cases w with
  | nil => rfl
  | cons x w =>
    rw [flipW_cons, stripW_cons, stripW_cons]
    have e : (if x.1 = k then (x.1, per m s x.1 - x.2) else x).1 = x.1 := by
      by_cases hx : x.1 = k
      · rw [ite_eq_left hx]
      · rw [ite_eq_right hx]
    rw [e]
    by_cases hj : x.1 = j
    · rw [ite_eq_left hj, ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right hj, flipW_cons]

theorem strip_flip (k j : Bool) (g : FP m s) : strip j (flip k g) = flip k (strip j g) :=
  ext' (stripW_flipW k j g.word)

theorem firstKind_flip (k : Bool) (g : FP m s) : (flip k g).firstKind = g.firstKind := by
  unfold firstKind flip flipW
  dsimp only
  rw [List.getLast?_map, Option.map_map]
  congr 1
  funext x
  show (if x.1 = k then (x.1, per m s x.1 - x.2) else x).1 = x.1
  by_cases hx : x.1 = k
  · rw [ite_eq_left hx]
  · rw [ite_eq_right hx]

end FP

/-- **The inversion of a generator preserves heights**: it maps the coset of the kind `j` that
contains `g` to the coset of the kind `j` that contains its image, and the height is unchanged
(for both kinds of roots). -/
theorem height_flip {m s : Nat} (ρ k j : Bool) (g : FP m s) :
    height ρ (nodeOf j (FP.flip k g)) = height ρ (nodeOf j g) := by
  rw [height_nodeOf, height_nodeOf, FP.strip_flip]
  unfold htf
  rw [FP.len_flip, FP.firstKind_flip]

/-! ### Sets, tiles and labels -/

/-- The reflection of a set of cells in the horizontal line `y = 0`. -/
def rfD (D : Cell → Prop) : Cell → Prop := fun c => D (c.1, -c.2 - 1)

/-- The reflection of a placed rectangle in the horizontal line `y = 0`. -/
def rfTile (t : Nat × Nat × Cell) : Nat × Nat × Cell :=
  (t.1, t.2.1, (t.2.2.1, -t.2.2.2 - t.2.1))

theorem covers_rfTile (t : Nat × Nat × Cell) (c : Cell) :
    Covers (rfTile t) c ↔ Covers t (c.1, -c.2 - 1) := by
  unfold Covers InRect rfTile
  dsimp only
  constructor <;> intro h <;> omega

theorem sameTile_rf (placed : List (Nat × Nat × Cell)) (c c' : Cell) :
    SameTile (placed.map rfTile) c c' ↔ SameTile placed (c.1, -c.2 - 1) (c'.1, -c'.2 - 1) := by
  constructor
  · rintro ⟨u, hu, h1, h2⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    exact ⟨t, ht, (covers_rfTile t c).mp h1, (covers_rfTile t c').mp h2⟩
  · rintro ⟨t, ht, h1, h2⟩
    exact ⟨rfTile t, List.mem_map_of_mem ht, (covers_rfTile t c).mpr h1,
      (covers_rfTile t c').mpr h2⟩

/-- The reflected tiles tile the reflected set. -/
theorem tiling_rf {sizes : List (Nat × Nat)} {D D' : Cell → Prop}
    (hD : ∀ c, D' c ↔ D (c.1, -c.2 - 1)) {placed : List (Nat × Nat × Cell)}
    (h : IsRectTiling sizes D placed) : IsRectTiling sizes D' (placed.map rfTile) := by
  refine ⟨fun u hu => ?_, ?_, fun c => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    exact h.1 t ht
  · refine List.pairwise_map.mpr (h.2.1.imp (fun {t t'} hd c hc => ?_))
    exact hd (c.1, -c.2 - 1) ⟨(covers_rfTile t c).mp hc.1, (covers_rfTile t' c).mp hc.2⟩
  · rw [hD c, h.2.2 (c.1, -c.2 - 1)]
    constructor
    · rintro ⟨t, ht, hc⟩
      exact ⟨rfTile t, List.mem_map_of_mem ht, (covers_rfTile t c).mpr hc⟩
    · rintro ⟨u, hu, hc⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
      exact ⟨t, ht, (covers_rfTile t c).mp hc⟩

theorem sameTile_comm {placed : List (Nat × Nat × Cell)} {c c' : Cell} :
    SameTile placed c c' ↔ SameTile placed c' c :=
  ⟨fun ⟨t, ht, h1, h2⟩ => ⟨t, ht, h2, h1⟩, fun ⟨t, ht, h1, h2⟩ => ⟨t, ht, h2, h1⟩⟩

/-- A horizontal edge of the reflected tiling is the reflection of a horizontal edge. -/
theorem tEdgeE_rf {D D' : Cell → Prop} (hD : ∀ c, D' c ↔ D (c.1, -c.2 - 1))
    (placed : List (Nat × Nat × Cell)) (x y : Int) :
    TEdgeE D' (placed.map rfTile) x y ↔ TEdgeE D placed x (-y) := by
  unfold TEdgeE
  rw [hD, hD, sameTile_rf, sameTile_comm]
  dsimp only
  rw [show -y - 1 = -y - 1 from rfl, show -(y - 1) - 1 = -y by omega]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2⟩

/-- A vertical edge of the reflected tiling is the reflection of a vertical edge. -/
theorem tEdgeN_rf {D D' : Cell → Prop} (hD : ∀ c, D' c ↔ D (c.1, -c.2 - 1))
    (placed : List (Nat × Nat × Cell)) (x y : Int) :
    TEdgeN D' (placed.map rfTile) x y ↔ TEdgeN D placed x (-y - 1) := by
  unfold TEdgeN
  rw [hD, hD, sameTile_rf]

theorem extE_rf {D D' : Cell → Prop} (hD : ∀ c, D' c ↔ D (c.1, -c.2 - 1)) (x y : Int) :
    ExtE D' x y ↔ ExtE D x (-y) := by
  unfold ExtE
  rw [hD, hD]
  dsimp only
  rw [show -(y - 1) - 1 = -y by omega]
  constructor <;> rintro (h | h)
  · exact Or.inr ⟨h.2, h.1⟩
  · exact Or.inl ⟨h.2, h.1⟩
  · exact Or.inr ⟨h.2, h.1⟩
  · exact Or.inl ⟨h.2, h.1⟩

theorem extN_rf {D D' : Cell → Prop} (hD : ∀ c, D' c ↔ D (c.1, -c.2 - 1)) (x y : Int) :
    ExtN D' x y ↔ ExtN D x (-y - 1) := by
  unfold ExtN
  rw [hD, hD]

theorem isBoundaryPoint_rf {D D' : Cell → Prop} (hD : ∀ c, D' c ↔ D (c.1, -c.2 - 1)) (x y : Int) :
    IsBoundaryPoint D' x y ↔ IsBoundaryPoint D x (-y) := by
  unfold IsBoundaryPoint IsPoint IsInner
  rw [hD, hD, hD, hD]
  dsimp only
  rw [show -(y - 1) - 1 = -y by omega]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rcases h1 with h | h | h | h <;> simp only [h, true_or, or_true],
      fun ⟨a, b, c, d⟩ => h2 ⟨d, c, b, a⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rcases h1 with h | h | h | h <;> simp only [h, true_or, or_true],
      fun ⟨a, b, c, d⟩ => h2 ⟨d, c, b, a⟩⟩

/-- **Labelings under the reflection of the vertical coordinate**, with the generator `V`
inverted. -/
theorem isLabeling_rf {a b : Nat} {D D' : Cell → Prop} (hD : ∀ c, D' c ↔ D (c.1, -c.2 - 1))
    {placed : List (Nat × Nat × Cell)} {lam : Cell → FP a b} (hl : IsLabeling D placed lam) :
    IsLabeling D' (placed.map rfTile) (fun p => FP.flip false (lam (p.1, -p.2))) := by
  refine ⟨fun x y h => ?_, fun x y h => ?_⟩
  · have := hl.east x (-y) ((tEdgeE_rf hD placed x y).mp h)
    show FP.flip false (lam (x + 1, -y)) = (FP.flip false (lam (x, -y))).hz 1
    rw [this, FP.flip_hz_V]
  · have := hl.north x (-y - 1) ((tEdgeN_rf hD placed x y).mp h)
    show FP.flip false (lam (x, -(y + 1))) = (FP.flip false (lam (x, -y))).vz 1
    rw [show -y - 1 + 1 = -y by omega] at this
    rw [show -(y + 1) = -y - 1 by omega, this, FP.flip_vz_V, FP.vz_add,
      show -(1 : Int) + 1 = 0 by omega, FP.vz_zero]

theorem htE_rf {m s : Nat} (ρ : Bool) (lam : Cell → FP m s) (x y : Int) :
    htE ρ (fun p => FP.flip false (lam (p.1, -p.2))) x y = htE ρ lam x (-y) :=
  height_flip ρ false true (lam (x, -y))

theorem htN_rf {m s : Nat} (ρ : Bool) (lam : Cell → FP m s) (x y : Int) :
    htN ρ (fun p => FP.flip false (lam (p.1, -p.2))) x y = htN ρ lam x (-y) :=
  height_flip ρ false false (lam (x, -y))

/-! ### Regions -/

theorem joined_rf {S : Cell → Prop} {c d : Cell} (h : Joined S c d) :
    Joined (fun e => S (e.1, -e.2 - 1)) (c.1, -c.2 - 1) (d.1, -d.2 - 1) := by
  induction h with
  | refl => exact .refl _
  | @step d e _ adj mem ih =>
    refine .step ih ?_ ?_
    · unfold Adjacent at adj ⊢; dsimp only; omega
    · show S (e.1, -(-e.2 - 1) - 1)
      rw [show -(-e.2 - 1) - 1 = e.2 by omega]; exact mem

/-- **The reflection of a region is a region.** -/
theorem isRegion_rf {D : Cell → Prop} (h : IsRegion D) : IsRegion (rfD D) := by
  obtain ⟨⟨c, hc⟩, ⟨cells, hcells⟩, hconn, hcompl⟩ := h
  have hinv : ∀ e : Cell, ((e.1, -e.2 - 1).1, -(e.1, -e.2 - 1).2 - 1) = e := fun e =>
    Prod.ext rfl (by dsimp only; omega)
  refine ⟨⟨(c.1, -c.2 - 1), ?_⟩, ⟨cells.map (fun e => (e.1, -e.2 - 1)), fun d hd => ?_⟩, ?_, ?_⟩
  · show D ((c.1, -c.2 - 1).1, -(c.1, -c.2 - 1).2 - 1)
    rw [hinv]; exact hc
  · exact List.mem_map.mpr ⟨(d.1, -d.2 - 1), hcells _ hd, hinv d⟩
  · intro a b ha hb
    have := joined_rf (hconn _ _ ha hb)
    rw [hinv, hinv] at this
    exact this
  · intro a b ha hb
    have := joined_rf (S := fun c => ¬ D c) (hcompl _ _ ha hb)
    rw [hinv, hinv] at this
    exact this

/-- **The reflection in the diagonal of a region is a region.** -/
theorem isRegion_tr {D : Cell → Prop} (h : IsRegion D) : IsRegion (trD D) :=
  Topo.isRegion_transpose h

end Tiling.Rect2
