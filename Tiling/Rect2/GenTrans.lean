module

public import Tiling.Rect2.GenBlock
import Lean.Elab.Tactic.Omega

/-!
# Exchanging the coordinates and the names of the tiles

The reflection in the diagonal maps the cell `(x, y)` to `(y, x)` and a rectangle `w × h` at
`(x, y)` to the rectangle `h × w` at `(y, x)` (`trD`, `trTile`); it exchanges horizontal and
vertical edges. A tiling of `D` by `R = m × n` and `T = r × s` becomes a tiling of the reflected
set by `n × m` and `s × r`; with the names of the two tiles exchanged, the parameters
`(m, n, r, s)` become `(s, r, n, m)`. A labeling with values in `⟨H, V | H^a = V^b = 1⟩` becomes a
labeling with values in `⟨H, V | H^b = V^a = 1⟩` by the exchange of the generators (`FP.swap`,
`isLabeling_tr`).

The tree of cosets is carried along with the kinds of the nodes exchanged, so heights for the
root of the kind `ρ` become heights for the root of the kind `!ρ` (`height_swap`); a horizontal
edge of height `h` becomes a vertical edge of height `h`. The primary and the secondary sums are
preserved (`LabTiling.prim_trans`, `LabTiling.sec_trans`), and so are the labels at the boundary
points; hence a minimal labeled tiling is mapped to a minimal one (`LabTiling.IsMin.trans`), and
the hypotheses of the analysis of the largest height are preserved (`MaxCtx.trans`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-! ### Sets and tiles -/

/-- The reflection of a set of cells in the diagonal. -/
def trD (D : Cell → Prop) : Cell → Prop := fun c => D (c.2, c.1)

/-- The reflection of a placed rectangle in the diagonal. -/
def trTile (t : Nat × Nat × Cell) : Nat × Nat × Cell := (t.2.1, t.1, (t.2.2.2, t.2.2.1))

theorem covers_trTile (t : Nat × Nat × Cell) (c : Cell) :
    Covers (trTile t) c ↔ Covers t (c.2, c.1) := by
  unfold Covers InRect trTile
  dsimp only
  constructor <;> intro h <;> omega

theorem sameTile_tr (placed : List (Nat × Nat × Cell)) (c c' : Cell) :
    SameTile (placed.map trTile) c c' ↔ SameTile placed (c.2, c.1) (c'.2, c'.1) := by
  constructor
  · rintro ⟨u, hu, h1, h2⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    exact ⟨t, ht, (covers_trTile t c).mp h1, (covers_trTile t c').mp h2⟩
  · rintro ⟨t, ht, h1, h2⟩
    exact ⟨trTile t, List.mem_map_of_mem ht, (covers_trTile t c).mpr h1,
      (covers_trTile t c').mpr h2⟩

/-- The reflected tiles tile the reflected set. -/
theorem tiling_tr {sizes sizes' : List (Nat × Nat)} (hs : ∀ z, z ∈ sizes → (z.2, z.1) ∈ sizes')
    {D D' : Cell → Prop} (hD : ∀ c, D' c ↔ D (c.2, c.1)) {placed : List (Nat × Nat × Cell)}
    (h : IsRectTiling sizes D placed) : IsRectTiling sizes' D' (placed.map trTile) := by
  refine ⟨fun u hu => ?_, ?_, fun c => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    exact hs _ (h.1 t ht)
  · refine List.pairwise_map.mpr (h.2.1.imp (fun {t t'} hd c hc => ?_))
    exact hd (c.2, c.1) ⟨(covers_trTile t c).mp hc.1, (covers_trTile t' c).mp hc.2⟩
  · rw [hD c, h.2.2 (c.2, c.1)]
    constructor
    · rintro ⟨t, ht, hc⟩
      exact ⟨trTile t, List.mem_map_of_mem ht, (covers_trTile t c).mpr hc⟩
    · rintro ⟨u, hu, hc⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
      exact ⟨t, ht, (covers_trTile t c).mp hc⟩

theorem tEdgeE_tr {D D' : Cell → Prop} (hD : ∀ c, D' c ↔ D (c.2, c.1))
    (placed : List (Nat × Nat × Cell)) (x y : Int) :
    TEdgeE D' (placed.map trTile) x y ↔ TEdgeN D placed y x := by
  unfold TEdgeE TEdgeN
  rw [hD, hD, sameTile_tr]

theorem tEdgeN_tr {D D' : Cell → Prop} (hD : ∀ c, D' c ↔ D (c.2, c.1))
    (placed : List (Nat × Nat × Cell)) (x y : Int) :
    TEdgeN D' (placed.map trTile) x y ↔ TEdgeE D placed y x := by
  unfold TEdgeE TEdgeN
  rw [hD, hD, sameTile_tr]

theorem extE_tr {D D' : Cell → Prop} (hD : ∀ c, D' c ↔ D (c.2, c.1)) (x y : Int) :
    ExtE D' x y ↔ ExtN D y x := by
  unfold ExtE ExtN
  rw [hD, hD]

theorem extN_tr {D D' : Cell → Prop} (hD : ∀ c, D' c ↔ D (c.2, c.1)) (x y : Int) :
    ExtN D' x y ↔ ExtE D y x := by
  unfold ExtE ExtN
  rw [hD, hD]

theorem isBoundaryPoint_tr {D D' : Cell → Prop} (hD : ∀ c, D' c ↔ D (c.2, c.1)) (x y : Int) :
    IsBoundaryPoint D' x y ↔ IsBoundaryPoint D y x := by
  unfold IsBoundaryPoint IsPoint IsInner
  rw [hD, hD, hD, hD]
  dsimp only
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rcases h1 with h | h | h | h <;> simp only [h, true_or, or_true],
      fun ⟨a, b, c, d⟩ => h2 ⟨a, d, c, b⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rcases h1 with h | h | h | h <;> simp only [h, true_or, or_true],
      fun ⟨a, b, c, d⟩ => h2 ⟨a, d, c, b⟩⟩

/-! ### Labels -/

/-- **Labelings under the reflection.** The reflection of a labeling, with the generators
exchanged, is a labeling of the reflected tiling. -/
theorem isLabeling_tr {a b : Nat} {D D' : Cell → Prop} (hD : ∀ c, D' c ↔ D (c.2, c.1))
    {placed : List (Nat × Nat × Cell)} {lam : Cell → FP a b} (hl : IsLabeling D placed lam) :
    IsLabeling D' (placed.map trTile) (fun p => FP.swap (lam (p.2, p.1))) := by
  refine ⟨fun x y h => ?_, fun x y h => ?_⟩
  · have := hl.north y x ((tEdgeE_tr hD placed x y).mp h)
    show FP.swap (lam (y, x + 1)) = (FP.swap (lam (y, x))).hz 1
    rw [this, FP.swap_vz]
  · have := hl.east y x ((tEdgeN_tr hD placed x y).mp h)
    show FP.swap (lam (y + 1, x)) = (FP.swap (lam (y, x))).vz 1
    rw [this, FP.swap_hz]

namespace FP

variable {m s : Nat}

theorem stripW_swapW (k : Bool) (w : List (Bool × Nat)) :
    stripW (!k) (swapW w) = swapW (stripW k w) := by
  cases w with
  | nil => rfl
  | cons x w =>
    show stripW (!k) ((!x.1, x.2) :: swapW w) = swapW (stripW k (x :: w))
    rw [stripW_cons, stripW_cons]
    by_cases hx : x.1 = k
    · rw [ite_eq_left (by rw [hx]), ite_eq_left hx]
    · rw [ite_eq_right (by intro e; apply hx; cases h1 : x.1 <;> cases h2 : k <;>
        rw [h1, h2] at e <;> simp_all), ite_eq_right hx]
      rfl

theorem strip_swap (k : Bool) (g : FP m s) : strip (!k) (swap g) = swap (strip k g) :=
  ext' (stripW_swapW k g.word)

theorem firstKind_swap (g : FP m s) : (swap g).firstKind = g.firstKind.map (fun k => !k) := by
  unfold firstKind swap swapW
  dsimp only
  rw [List.getLast?_map, Option.map_map, Option.map_map]
  rfl

end FP

/-- **Heights under the exchange of the generators.** The coset of the kind `!k` that contains
`swap g` has, for the root of the kind `!ρ`, the height of the coset of the kind `k` that contains
`g` for the root of the kind `ρ`. -/
theorem height_swap {m s : Nat} (ρ k : Bool) (g : FP m s) :
    height (!ρ) (nodeOf (!k) (FP.swap g)) = height ρ (nodeOf k g) := by
  rw [height_nodeOf, height_nodeOf, FP.strip_swap]
  unfold htf
  rw [FP.len_swap, FP.firstKind_swap]
  cases hf : (FP.strip k g).firstKind with
  | none => cases k <;> cases ρ <;> simp
  | some b => cases k <;> cases ρ <;> cases b <;> simp

theorem htE_tr {m s : Nat} (ρ : Bool) (lam : Cell → FP m s) (x y : Int) :
    htE (!ρ) (fun p => FP.swap (lam (p.2, p.1))) x y = htN ρ lam y x :=
  height_swap ρ false (lam (y, x))

theorem htN_tr {m s : Nat} (ρ : Bool) (lam : Cell → FP m s) (x y : Int) :
    htN (!ρ) (fun p => FP.swap (lam (p.2, p.1))) x y = htE ρ lam y x :=
  height_swap ρ true (lam (y, x))

/-! ### Labeled tilings -/

/-- The parameters of the general case after the exchange of the coordinates and of the names of
the tiles. -/
theorem IsGenPair.trans {m n r s : Nat} (h : IsGenPair m n r s) : IsGenPair s r n m := by
  obtain ⟨hm, hn, hr, hs, hmr, hns⟩ := h
  exact ⟨hs, hr, hn, hm, Nat.Coprime.symm hns, Nat.Coprime.symm hmr⟩

theorem genSizes_tr (m n r s : Nat) :
    ∀ z, z ∈ genSizes m n r s → (z.2, z.1) ∈ genSizes s r n m := by
  intro z hz
  simp only [genSizes, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
  rcases hz with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

namespace LabTiling

variable {m n r s : Nat} {D : Cell → Prop}

/-- **The reflected labeled tiling**: tiles reflected in the diagonal, labels with the generators
exchanged; it is a labeled tiling of every set `D'` with `D' (x, y) ↔ D (y, x)`, by
`R' = s × r` (the reflected `T`) and `T' = n × m` (the reflected `R`). -/
def trans (T : LabTiling m n r s D) {D' : Cell → Prop} (hD : ∀ c, D' c ↔ D (c.2, c.1)) :
    LabTiling s r n m D' :=
  ⟨T.placed.map trTile, fun p => FP.swap (T.lam (p.2, p.1)),
    tiling_tr (genSizes_tr m n r s) hD T.tiling, isLabeling_tr hD T.label⟩

theorem trans_placed (T : LabTiling m n r s D) {D' : Cell → Prop}
    (hD : ∀ c, D' c ↔ D (c.2, c.1)) : (T.trans hD).placed = T.placed.map trTile := rfl

theorem trans_lam (T : LabTiling m n r s D) {D' : Cell → Prop}
    (hD : ∀ c, D' c ↔ D (c.2, c.1)) (x y : Int) :
    (T.trans hD).lam (x, y) = FP.swap (T.lam (y, x)) := rfl

/-- The primary sum is preserved. -/
theorem prim_trans (hg : IsGenPair m n r s) (T : LabTiling m n r s D) {D' : Cell → Prop}
    (hD : ∀ c, D' c ↔ D (c.2, c.1)) (ρ : Bool) : (T.trans hD).prim (!ρ) = T.prim ρ := by
  obtain ⟨hm, hn, hr, hs, hmr, hns⟩ := hg
  have hmr' : m ≠ r := by
    intro e; unfold Nat.Coprime at hmr; rw [e, Nat.gcd_self] at hmr; omega
  have hns' : n ≠ s := by
    intro e; unfold Nat.Coprime at hns; rw [e, Nat.gcd_self] at hns; omega
  unfold prim
  rw [trans_placed, lsum_map]
  apply lsum_congr
  intro t ht
  obtain ⟨w, h, x, y⟩ := t
  have hc := T.tile_cases ht
  dsimp only at hc
  unfold primTerm level trTile
  dsimp only
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ite_eq_right hns', ite_eq_left rfl, Nat.mul_comm h w]
    show w * h * height (!ρ) (nodeOf (!false) (FP.swap (T.lam (x, y)))) = _
    rw [height_swap]
  · rw [ite_eq_left rfl, ite_eq_right (Ne.symm hmr'), Nat.mul_comm h w]
    show w * h * height (!ρ) (nodeOf (!true) (FP.swap (T.lam (x, y)))) = _
    rw [height_swap]

/-- The secondary sum is preserved. -/
theorem sec_trans (hg : IsGenPair m n r s) (T : LabTiling m n r s D) {D' : Cell → Prop}
    (hD : ∀ c, D' c ↔ D (c.2, c.1)) (B : Int) : (T.trans hD).sec B = T.sec B := by
  obtain ⟨hm, hn, hr, hs, hmr, hns⟩ := hg
  have hmr' : m ≠ r := by
    intro e; unfold Nat.Coprime at hmr; rw [e, Nat.gcd_self] at hmr; omega
  have hns' : n ≠ s := by
    intro e; unfold Nat.Coprime at hns; rw [e, Nat.gcd_self] at hns; omega
  unfold sec
  rw [trans_placed, lsum_map]
  apply lsum_congr
  intro t ht
  obtain ⟨w, h, x, y⟩ := t
  have hc := T.tile_cases ht
  dsimp only at hc
  unfold secTerm trTile
  dsimp only
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ite_eq_right hns', ite_eq_left rfl]
  · rw [ite_eq_left rfl, ite_eq_right (Ne.symm hmr')]

/-- **Minimality is preserved** by the exchange of the coordinates and of the names of the
tiles, with the root of the other kind. -/
theorem IsMin.trans (hg : IsGenPair m n r s) {T : LabTiling m n r s D} {ρ : Bool} {B : Int}
    (hmin : T.IsMin ρ B) {D' : Cell → Prop} (hD : ∀ c, D' c ↔ D (c.2, c.1)) :
    (T.trans hD).IsMin (!ρ) B := by
  intro T'' hbd
  have hD' : ∀ c, D c ↔ D' (c.2, c.1) := fun c => by rw [hD]
  let T₃ : LabTiling m n r s D := T''.trans hD'
  have hb3 : ∀ x y, IsBoundaryPoint D x y → T₃.lam (x, y) = T.lam (x, y) := by
    intro x y hp
    show FP.swap (T''.lam (y, x)) = _
    rw [hbd y x ((isBoundaryPoint_tr hD y x).mpr hp), trans_lam, FP.swap_swap]
  have h1 := hmin T₃ hb3
  have e1 : T₃.prim ρ = T''.prim (!ρ) := by
    have := prim_trans hg.trans T'' hD' (!ρ)
    rw [not_not_bool] at this
    exact this
  have e2 : T₃.sec B = T''.sec B := sec_trans hg.trans T'' hD' B
  rw [prim_trans hg T hD ρ, sec_trans hg T hD B]
  rw [e1, e2] at h1
  exact h1

end LabTiling

/-- **The hypotheses on the heights are preserved** by the exchange of the coordinates and of the
names of the tiles, with the root of the other kind. -/
theorem MaxCtx.trans {m n r s : Nat} {D : Cell → Prop} {ρ : Bool} {T : LabTiling m n r s D}
    {K : Nat} (h : MaxCtx ρ T K) {D' : Cell → Prop} (hD : ∀ c, D' c ↔ D (c.2, c.1)) :
    MaxCtx (!ρ) (T.trans hD) K where
  gen := h.gen.trans
  two_le := h.two_le
  le_E x y he := by
    rw [LabTiling.trans_placed, tEdgeE_tr hD] at he
    exact (htE_tr ρ T.lam x y) ▸ h.le_N y x he
  le_N x y he := by
    rw [LabTiling.trans_placed, tEdgeN_tr hD] at he
    exact (htN_tr ρ T.lam x y) ▸ h.le_E y x he
  ext_E x y he := by
    rw [extE_tr hD] at he
    exact (htE_tr ρ T.lam x y) ▸ h.ext_N y x he
  ext_N x y he := by
    rw [extN_tr hD] at he
    exact (htN_tr ρ T.lam x y) ▸ h.ext_E y x he

end Tiling.Rect2
