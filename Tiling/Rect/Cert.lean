module

public import Tiling.Rect.Defs
public import Tiling.Grid.Cert
import Lean.Elab.Tactic.Omega

/-!
# Certificates of tilings by rectangles

A tiling of a set inside the box `[0, N]²` by rectangles is described cell by cell: every
cell of the set names its anchor, the north-west cell of its rectangle, and every anchor
names the size of its rectangle. The set has a tiling if and only if such a description
satisfies a local condition at every cell.
-/

@[expose] public section

namespace Tiling

theorem mul_add_div_mod {q B j : Nat} (hj : j < B) : (q * B + j) / B = q ∧ (q * B + j) % B = j := by
  have hB : 0 < B := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right j q hB, Nat.div_eq_of_lt hj, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-- The conditions of a rectangle of width `w` and height `h` with the anchor `(a, b)` that
contains the cell `(x, y)`: all cells of the rectangle belong to the set, lie in the box, and
name the anchor `(a, b)`. -/
def RectAt (N : Nat) (inS : Nat → Nat → Bool) (ax ay : Nat → Nat → Nat) (w h a b x y : Nat) :
    Prop :=
  a ≤ x ∧ x < a + w ∧ b ≤ y ∧ y < b + h ∧
    ∀ i j, i < w → j < h → (inS (a + i) (b + j) = true ∧ a + i ≤ N ∧ b + j ≤ N ∧
      ax (a + i) (b + j) = a ∧ ay (a + i) (b + j) = b)

/-- The local condition of a certificate of a tiling by rectangles at the cell `(x, y)`: the
anchor of the cell lies in the box and names a size of the list, and the conditions of
`RectAt` hold for this size. -/
def RectCellOK (sizes : List (Nat × Nat)) (N : Nat) (inS : Nat → Nat → Bool)
    (ax ay ty : Nat → Nat → Nat) (x y : Nat) : Prop :=
  ax x y ≤ N ∧ ay x y ≤ N ∧ ∃ w h, sizes[ty (ax x y) (ay x y)]? = some (w, h) ∧
    RectAt N inS ax ay w h (ax x y) (ay x y) x y

/-- The local condition depends on the anchors and the sizes only inside the box. -/
theorem RectCellOK.congr {sizes : List (Nat × Nat)} {N : Nat} {inS : Nat → Nat → Bool}
    {ax ay ty ax' ay' ty' : Nat → Nat → Nat} {x y : Nat} (hx : x ≤ N) (hy : y ≤ N)
    (hax : ∀ a b, a ≤ N → b ≤ N → ax' a b = ax a b)
    (hay : ∀ a b, a ≤ N → b ≤ N → ay' a b = ay a b)
    (hty : ∀ a b, a ≤ N → b ≤ N → ty' a b = ty a b)
    (h : RectCellOK sizes N inS ax ay ty x y) : RectCellOK sizes N inS ax' ay' ty' x y := by
  unfold RectCellOK RectAt at h
  obtain ⟨h1, h2, w, hh, hsz, hr1, hr2, hr3, hr4, hr5⟩ := h
  unfold RectCellOK RectAt
  rw [hax x y hx hy, hay x y hx hy, hty _ _ h1 h2]
  refine ⟨h1, h2, w, hh, hsz, hr1, hr2, hr3, hr4, fun i j hi hj => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := hr5 i j hi hj
  exact ⟨g1, g2, g3, by rw [hax _ _ g2 g3]; exact g4, by rw [hay _ _ g2 g3]; exact g5⟩

/-- The placed rectangle of the cell number `q` of the box, if this cell is an anchor. -/
def anchorRect (sizes : List (Nat × Nat)) (N : Nat) (inS : Nat → Nat → Bool)
    (ax ay ty : Nat → Nat → Nat) (q : Nat) : Option (Nat × Nat × Cell) :=
  if inS (q / (N + 1)) (q % (N + 1)) = true ∧ ax (q / (N + 1)) (q % (N + 1)) = q / (N + 1) ∧
      ay (q / (N + 1)) (q % (N + 1)) = q % (N + 1) then
    (sizes[ty (q / (N + 1)) (q % (N + 1))]?).map
      (fun p => (p.1, p.2, (((q / (N + 1) : Nat) : Int), ((q % (N + 1) : Nat) : Int))))
  else none

/-- Two placed rectangles of a pairwise disjoint list that share a cell are equal. -/
theorem eq_of_inRect_of_pairwise {placed : List (Nat × Nat × Cell)}
    (hpw : placed.Pairwise
      (fun t t' => ∀ c, ¬ (InRect t.1 t.2.1 t.2.2 c ∧ InRect t'.1 t'.2.1 t'.2.2 c)))
    {t t' : Nat × Nat × Cell} (ht : t ∈ placed) (ht' : t' ∈ placed) {c : Cell}
    (hc : InRect t.1 t.2.1 t.2.2 c) (hc' : InRect t'.1 t'.2.1 t'.2.2 c) : t = t' := by
  induction placed with
  | nil => simp at ht
  | cons a l ih =>
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp ht with rfl | h1
    · rcases List.mem_cons.mp ht' with rfl | h2
      · rfl
      · exact absurd ⟨hc, hc'⟩ (hpw.1 t' h2 c)
    · rcases List.mem_cons.mp ht' with rfl | h2
      · exact absurd ⟨hc', hc⟩ (hpw.1 t h1 c)
      · exact ih hpw.2 h1 h2

section cert

variable (sizes : List (Nat × Nat)) (S : Cell → Prop) (N : Nat) (inS : Nat → Nat → Bool)
  (hS : ∀ x y : Nat, S ((x : Int), (y : Int)) ↔ inS x y = true)
  (hin : ∀ c, S c → 1 ≤ c.1 ∧ c.1 < N ∧ 1 ≤ c.2 ∧ c.2 < N)
include hS hin

/-- A set with a certificate has a tiling. -/
theorem isRectTiling_of_cert (ax ay ty : Nat → Nat → Nat)
    (H : ∀ x y, x ≤ N → y ≤ N → inS x y = true → RectCellOK sizes N inS ax ay ty x y) :
    ∃ placed, IsRectTiling sizes S placed := by
  -- what an anchor knows
  have F2 : ∀ q t, q < (N + 1) * (N + 1) → anchorRect sizes N inS ax ay ty q = some t →
      ∃ w h, t = (w, h, (((q / (N + 1) : Nat) : Int), ((q % (N + 1) : Nat) : Int))) ∧
        (w, h) ∈ sizes ∧
        RectAt N inS ax ay w h (q / (N + 1)) (q % (N + 1)) (q / (N + 1)) (q % (N + 1)) := by
    intro q t hq ht
    unfold anchorRect at ht
    split at ht
    · next hcond =>
      obtain ⟨hin', hax, hay⟩ := hcond
      rw [Option.map_eq_some_iff] at ht
      obtain ⟨⟨w, h⟩, hsz, rfl⟩ := ht
      have hx : q / (N + 1) ≤ N := by
        have := (Nat.div_lt_iff_lt_mul (show 0 < N + 1 by omega)).mpr hq
        omega
      have hy : q % (N + 1) ≤ N := by
        have := Nat.mod_lt q (show 0 < N + 1 by omega)
        omega
      obtain ⟨_, _, w', h', hsz', hrect⟩ := H _ _ hx hy hin'
      rw [hax, hay] at hsz' hrect
      rw [hsz] at hsz'
      have e := Option.some.inj hsz'
      have e1 : w = w' := congrArg Prod.fst e
      have e2 : h = h' := congrArg Prod.snd e
      subst e1 e2
      exact ⟨w, h, rfl, List.mem_of_getElem? hsz, hrect⟩
    · exact absurd ht (by simp)
  refine ⟨(List.range ((N + 1) * (N + 1))).filterMap (anchorRect sizes N inS ax ay ty), ?_, ?_, ?_⟩
  · -- sizes
    intro t ht
    rw [List.mem_filterMap] at ht
    obtain ⟨q, hq, hf⟩ := ht
    obtain ⟨w, h, rfl, hmem, _⟩ := F2 q t (List.mem_range.mp hq) hf
    exact hmem
  · -- disjoint
    apply List.Pairwise.filterMap (R := fun a b : Nat => a < b ∧ b < (N + 1) * (N + 1))
    · rintro q q' ⟨hlt, hq'⟩ t hf t' hf' c ⟨hc, hc'⟩
      obtain ⟨w, h, rfl, _, hr⟩ := F2 q t (by omega) hf
      obtain ⟨w', h', rfl, _, hr'⟩ := F2 q' t' hq' hf'
      unfold InRect at hc hc'
      dsimp only at hc hc'
      obtain ⟨cx, cy⟩ := c
      dsimp only at hc hc'
      -- offsets of the cell in the two rectangles
      have h1 := hr.2.2.2.2 (cx - (q / (N + 1) : Nat)).toNat (cy - (q % (N + 1) : Nat)).toNat
        (by omega) (by omega)
      have h2 := hr'.2.2.2.2 (cx - (q' / (N + 1) : Nat)).toNat (cy - (q' % (N + 1) : Nat)).toNat
        (by omega) (by omega)
      have ex : q / (N + 1) + (cx - (q / (N + 1) : Nat)).toNat =
          q' / (N + 1) + (cx - (q' / (N + 1) : Nat)).toNat := by omega
      have ey : q % (N + 1) + (cy - (q % (N + 1) : Nat)).toNat =
          q' % (N + 1) + (cy - (q' % (N + 1) : Nat)).toNat := by omega
      rw [ex, ey] at h1
      have e1 : q / (N + 1) = q' / (N + 1) := h1.2.2.2.1.symm.trans h2.2.2.2.1
      have e2 : q % (N + 1) = q' % (N + 1) := h1.2.2.2.2.symm.trans h2.2.2.2.2
      have d1 := Nat.div_add_mod q (N + 1)
      have d2 := Nat.div_add_mod q' (N + 1)
      rw [e1, e2] at d1
      omega
    · have := List.pairwise_lt_range (n := (N + 1) * (N + 1))
      rw [List.pairwise_iff_forall_sublist] at this ⊢
      intro a b hab
      exact ⟨this hab, List.mem_range.mp (hab.subset (by simp))⟩
  · -- union
    intro c
    constructor
    · intro hc
      obtain ⟨cx, cy⟩ := c
      have hb := hin _ hc
      dsimp only at hb
      obtain ⟨x, rfl⟩ : ∃ x : Nat, cx = (x : Int) := ⟨cx.toNat, by omega⟩
      obtain ⟨y, rfl⟩ : ∃ y : Nat, cy = (y : Int) := ⟨cy.toNat, by omega⟩
      have hxy : inS x y = true := (hS x y).mp hc
      obtain ⟨ha, hb', w, h, hsz, hr⟩ := H x y (by omega) (by omega) hxy
      obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := hr
      have h00 := hr5 0 0 (by omega) (by omega)
      simp only [Nat.add_zero] at h00
      obtain ⟨d1, d2⟩ := mul_add_div_mod (q := ax x y) (show ay x y < N + 1 by omega)
      refine ⟨(w, h, (((ax x y : Nat) : Int), ((ay x y : Nat) : Int))), ?_, ?_⟩
      · rw [List.mem_filterMap]
        refine ⟨ax x y * (N + 1) + ay x y, List.mem_range.mpr ?_, ?_⟩
        · have := Nat.mul_le_mul_right (N + 1) (show ax x y + 1 ≤ N + 1 by omega)
          rw [Nat.add_mul, Nat.one_mul] at this
          omega
        · unfold anchorRect
          rw [d1, d2, ite_eq_left ⟨h00.1, h00.2.2.2.1, h00.2.2.2.2⟩, hsz]
          rfl
      · unfold InRect
        dsimp only
        omega
    · rintro ⟨t, ht, hc⟩
      rw [List.mem_filterMap] at ht
      obtain ⟨q, hq, hf⟩ := ht
      obtain ⟨w, h, rfl, _, hr⟩ := F2 q t (List.mem_range.mp hq) hf
      obtain ⟨cx, cy⟩ := c
      unfold InRect at hc
      dsimp only at hc
      have h1 := hr.2.2.2.2 (cx - (q / (N + 1) : Nat)).toNat (cy - (q % (N + 1) : Nat)).toNat
        (by omega) (by omega)
      have ex : cx = ((q / (N + 1) + (cx - (q / (N + 1) : Nat)).toNat : Nat) : Int) := by omega
      have ey : cy = ((q % (N + 1) + (cy - (q % (N + 1) : Nat)).toNat : Nat) : Int) := by omega
      rw [ex, ey]
      exact (hS _ _).mpr h1.1

/-- A tiling gives a certificate, with anchors in the box and indices of sizes at most the
length of the list. -/
theorem exists_rectCert (placed : List (Nat × Nat × Cell)) (h : IsRectTiling sizes S placed) :
    ∃ ax ay ty : Nat → Nat → Nat,
      (∀ x y, ax x y ≤ N ∧ ay x y ≤ N ∧ ty x y ≤ sizes.length) ∧
      ∀ x y, x ≤ N → y ≤ N → inS x y = true → RectCellOK sizes N inS ax ay ty x y := by
  obtain ⟨hsz, hpw, hun⟩ := h
  -- the rectangle of every cell of the set, with the index of its size
  have hex : ∀ p : Nat × Nat, ∃ r : (Nat × Nat × Cell) × Nat, r.2 ≤ sizes.length ∧
      (inS p.1 p.2 = true → r.1 ∈ placed ∧
        InRect r.1.1 r.1.2.1 r.1.2.2 ((p.1 : Int), (p.2 : Int)) ∧
        sizes[r.2]? = some (r.1.1, r.1.2.1)) := by
    rintro ⟨x, y⟩
    dsimp only
    by_cases hxy : inS x y = true
    · obtain ⟨t, ht, hc⟩ := (hun _).mp ((hS x y).mpr hxy)
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (hsz t ht)
      obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hi
      exact ⟨(t, i), by dsimp only; omega, fun _ => ⟨ht, hc, hi⟩⟩
    · exact ⟨((0, 0, (0, 0)), 0), by dsimp only; omega, fun h' => absurd h' hxy⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice hex
  refine ⟨fun x y => min (g (x, y)).1.2.2.1.toNat N, fun x y => min (g (x, y)).1.2.2.2.toNat N,
    fun x y => (g (x, y)).2, fun x y => ⟨Nat.min_le_right _ _, Nat.min_le_right _ _, (hg (x, y)).1⟩,
    ?_⟩
  intro x y hx hy hxy
  obtain ⟨hmem, hc, hsize⟩ := (hg (x, y)).2 hxy
  dsimp only at hmem hc hsize
  -- the rectangle of the cell and its anchor
  generalize htdef : (g (x, y)).1 = t at hmem hc hsize
  obtain ⟨w, h, ⟨px, py⟩⟩ := t
  dsimp only at hc hsize
  unfold InRect at hc
  dsimp only at hc
  -- the anchor is a cell of the set
  have hanchor : S (px, py) := (hun _).mpr ⟨(w, h, (px, py)), hmem, by
    unfold InRect; dsimp only; omega⟩
  have hab := hin _ hanchor
  dsimp only at hab
  obtain ⟨a, rfl⟩ : ∃ a : Nat, px = (a : Int) := ⟨px.toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : Nat, py = (b : Int) := ⟨py.toNat, by omega⟩
  -- every cell of the rectangle names the same rectangle
  have hsame : ∀ i j, i < w → j < h →
      inS (a + i) (b + j) = true ∧ a + i ≤ N ∧ b + j ≤ N ∧
        (g (a + i, b + j)).1 = (w, h, ((a : Int), (b : Int))) := by
    intro i j hi hj
    have hcell : InRect w h ((a : Int), (b : Int)) (((a + i : Nat) : Int), ((b + j : Nat) : Int)) := by
      unfold InRect; dsimp only; omega
    have hSc : S (((a + i : Nat) : Int), ((b + j : Nat) : Int)) :=
      (hun _).mpr ⟨(w, h, ((a : Int), (b : Int))), hmem, hcell⟩
    have hin' : inS (a + i) (b + j) = true := (hS _ _).mp hSc
    obtain ⟨hmem', hc', _⟩ := (hg (a + i, b + j)).2 hin'
    have hbd := hin _ hSc
    dsimp only at hbd
    exact ⟨hin', by omega, by omega, eq_of_inRect_of_pairwise hpw hmem' hmem hc' hcell⟩
  have hax : ∀ i j, i < w → j < h →
      min (g (a + i, b + j)).1.2.2.1.toNat N = a ∧ min (g (a + i, b + j)).1.2.2.2.toNat N = b := by
    intro i j hi hj
    rw [(hsame i j hi hj).2.2.2]
    dsimp only
    simp only [Int.toNat_natCast]
    omega
  have hxa : min (g (x, y)).1.2.2.1.toNat N = a ∧ min (g (x, y)).1.2.2.2.toNat N = b := by
    rw [htdef]
    dsimp only
    simp only [Int.toNat_natCast]
    omega
  unfold RectCellOK
  dsimp only
  rw [hxa.1, hxa.2]
  refine ⟨by omega, by omega, w, h, ?_, by omega, by omega, by omega, by omega, ?_⟩
  · -- the size named by the anchor
    have h00 := hsame 0 0 (by omega) (by omega)
    simp only [Nat.add_zero] at h00
    obtain ⟨_, _, hsize'⟩ := (hg (a, b)).2 h00.1
    rw [h00.2.2.2] at hsize'
    exact hsize'
  · intro i j hi hj
    have h1 := hsame i j hi hj
    have h2 := hax i j hi hj
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h2.1, h2.2⟩

end cert

end Tiling
