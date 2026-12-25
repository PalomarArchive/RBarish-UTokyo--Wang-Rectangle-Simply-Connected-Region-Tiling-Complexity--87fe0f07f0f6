module

public import Tiling.Rect2.Bricks
public import Tiling.Rect2.BrickRegions
import Lean.Elab.Tactic.Omega

/-!
# Positions on a finer grid

Cut every cell into `Q × Q` cells of a finer grid: the fine cell `c` lies in the cell
`(c.1 / Q, c.2 / Q)` (`fine Q D`), and a rectangle `w × h` becomes the rectangle `Q w × Q h`
(`scaleSizes`). A tiling of the refined set by the refined rectangles may place its tiles at
arbitrary positions of the finer grid, that is, at rational positions that are multiples of
`1 / Q`.

**Positions** (`fine_anchors`): such a tiling has all its tiles on the coarse grid. Take the
tiles in the order of the second and then the first coordinate of their lower left cells. The
fine cell below the lower left cell of a tile lies outside the refined set, which happens only
on the coarse grid, or in a tile that begins lower, which lies on the coarse grid and ends
where the tile begins. The same holds for the fine cell to the left, with a tile that begins
lower, or at the same height and further to the left.

`tileable_fine_iff`: hence the refined set has a tiling by the refined rectangles exactly if
the set has a tiling by the rectangles. For rectangles with rational sides `a / Q × b / Q` this
says that their problem on regions of unit cells is the problem for the integer rectangles
`a × b` on the refined regions.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-- The refinement of a set of cells: the fine cell `c` belongs to it if the cell
`(c.1 / Q, c.2 / Q)` belongs to the set. -/
def fine (Q : Nat) (D : Cell → Prop) (c : Cell) : Prop := D (c.1 / (Q : Int), c.2 / (Q : Int))

/-- The sizes multiplied by `Q`. -/
def scaleSizes (Q : Nat) (sizes : List (Nat × Nat)) : List (Nat × Nat) :=
  sizes.map (fun z => (Q * z.1, Q * z.2))

/-- Floor division by `Q` gives the same value at `y - 1` and `y` unless `Q` divides `y`. -/
theorem ediv_sub_one {Q : Nat} (hQ : 0 < Q) {y : Int} (h : ¬ (Q : Int) ∣ y) :
    (y - 1) / (Q : Int) = y / (Q : Int) := by
  obtain ⟨e1, u1, v1⟩ := div_mod_pos Q hQ y
  obtain ⟨e2, u2, v2⟩ := div_mod_pos Q hQ (y - 1)
  have hne : y % (Q : Int) ≠ 0 := fun h0 => h ⟨y / (Q : Int), by omega⟩
  exact (mul_add_unique Q (X := (y - 1) / (Q : Int)) (X' := y / (Q : Int))
    (u := (y - 1) % (Q : Int)) (u' := y % (Q : Int) - 1) ⟨u2, v2⟩ ⟨by omega, by omega⟩
    (by omega)).1

/-- Cells of a rectangle on the coarse grid, refined. -/
theorem inRect_fine {Q : Nat} (hQ : 0 < Q) (w h : Nat) (p c : Cell) :
    InRect (Q * w) (Q * h) ((Q : Int) * p.1, (Q : Int) * p.2) c ↔
      InRect w h p (c.1 / (Q : Int), c.2 / (Q : Int)) := by
  have hQ' : (0 : Int) < Q := by omega
  unfold InRect
  dsimp only
  rw [Int.le_ediv_iff_mul_le hQ', Int.ediv_lt_iff_lt_mul hQ', Int.le_ediv_iff_mul_le hQ',
    Int.ediv_lt_iff_lt_mul hQ', Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul,
    Int.mul_comm p.1, Int.mul_comm p.2, Int.mul_comm (w : Int), Int.mul_comm (h : Int)]

/-- **Tiles of a refined tiling lie on the coarse grid.** -/
theorem fine_anchors {Q : Nat} (hQ : 0 < Q) {D : Cell → Prop} {sizes : List (Nat × Nat)}
    (hpos : ∀ z, z ∈ sizes → 0 < z.1 ∧ 0 < z.2) {placed : List (Nat × Nat × Cell)}
    (h : IsRectTiling (scaleSizes Q sizes) (fine Q D) placed) {B : Nat}
    (hB : ∀ c, fine Q D c → -(B : Int) ≤ c.1 ∧ -(B : Int) ≤ c.2) :
    ∀ t, t ∈ placed → (Q : Int) ∣ t.2.2.1 ∧ (Q : Int) ∣ t.2.2.2 := by
  -- the sizes of the tiles
  have hsz : ∀ t, t ∈ placed → 0 < t.1 ∧ 0 < t.2.1 ∧ (Q : Int) ∣ t.1 ∧ (Q : Int) ∣ t.2.1 := by
    intro t ht
    obtain ⟨z, hz, e⟩ := List.mem_map.mp (tiling_size h ht)
    have e1 : t.1 = Q * z.1 := (congrArg Prod.fst e).symm
    have e2 : t.2.1 = Q * z.2 := (congrArg Prod.snd e).symm
    have hz' := hpos z hz
    refine ⟨by rw [e1]; exact Nat.mul_pos hQ hz'.1, by rw [e2]; exact Nat.mul_pos hQ hz'.2,
      ⟨z.1, by rw [e1, Int.natCast_mul]⟩, ⟨z.2, by rw [e2, Int.natCast_mul]⟩⟩
  have hanc : ∀ t, t ∈ placed → Covers t t.2.2 := by
    intro t ht
    have := hsz t ht
    unfold Covers InRect
    omega
  have hbd : ∀ t, t ∈ placed → -(B : Int) ≤ t.2.2.1 ∧ -(B : Int) ≤ t.2.2.2 :=
    fun t ht => hB _ (tiling_mem h ht (hanc t ht))
  -- the second coordinate
  have hY : ∀ t, t ∈ placed →
      (∀ t', t' ∈ placed → t'.2.2.2 < t.2.2.2 → (Q : Int) ∣ t'.2.2.1 ∧ (Q : Int) ∣ t'.2.2.2) →
      (Q : Int) ∣ t.2.2.2 := by
    intro t ht hlow
    apply Classical.byContradiction
    intro hnd
    have hin := tiling_mem h ht (hanc t ht)
    by_cases hD : fine Q D (t.2.2.1, t.2.2.2 - 1)
    · obtain ⟨t', ht', hc'⟩ := tiling_cover h hD
      have k := hsz t' ht'
      have hc'' := hc'
      unfold Covers InRect at hc''
      dsimp only at hc''
      obtain ⟨_, g2⟩ := hlow t' ht' (by omega)
      have htop : t'.2.2.2 + t'.2.1 = t.2.2.2 := by
        apply Classical.byContradiction
        intro hne
        have e := tiling_eq_of_covers h ht' ht (c := t.2.2) (by
          unfold Covers InRect; omega) (hanc t ht)
        rw [e] at hc''
        omega
      exact hnd (by rw [← htop]; exact Int.dvd_add g2 k.2.2.2)
    · exact hD (by unfold fine at hin ⊢; dsimp only at hin ⊢; rw [ediv_sub_one hQ hnd]; exact hin)
  -- the first coordinate
  have hX : ∀ t, t ∈ placed →
      (∀ t', t' ∈ placed → (t'.2.2.2 < t.2.2.2 ∨ (t'.2.2.2 = t.2.2.2 ∧ t'.2.2.1 < t.2.2.1)) →
        (Q : Int) ∣ t'.2.2.1 ∧ (Q : Int) ∣ t'.2.2.2) →
      (Q : Int) ∣ t.2.2.1 := by
    intro t ht hlow
    apply Classical.byContradiction
    intro hnd
    have hin := tiling_mem h ht (hanc t ht)
    by_cases hD : fine Q D (t.2.2.1 - 1, t.2.2.2)
    · obtain ⟨t', ht', hc'⟩ := tiling_cover h hD
      have k := hsz t' ht'
      have hc'' := hc'
      unfold Covers InRect at hc''
      dsimp only at hc''
      obtain ⟨g1, _⟩ := hlow t' ht' (by omega)
      have hright : t'.2.2.1 + t'.1 = t.2.2.1 := by
        apply Classical.byContradiction
        intro hne
        have e := tiling_eq_of_covers h ht' ht (c := t.2.2) (by
          unfold Covers InRect; omega) (hanc t ht)
        rw [e] at hc''
        omega
      exact hnd (by rw [← hright]; exact Int.dvd_add g1 k.2.2.1)
    · exact hD (by
        unfold fine at hin ⊢
        dsimp only at hin ⊢
        rw [ediv_sub_one hQ hnd]
        exact hin)
  -- induction on the levels of the second and the first coordinate
  have outer : ∀ n : Nat, ∀ t, t ∈ placed → (t.2.2.2 + B).toNat ≤ n →
      (Q : Int) ∣ t.2.2.1 ∧ (Q : Int) ∣ t.2.2.2 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ihn =>
      have inner : ∀ k : Nat, ∀ t, t ∈ placed → (t.2.2.2 + B).toNat ≤ n →
          (t.2.2.1 + B).toNat ≤ k → (Q : Int) ∣ t.2.2.1 ∧ (Q : Int) ∣ t.2.2.2 := by
        intro k
        induction k using Nat.strongRecOn with
        | ind k ihk =>
          intro t ht hy hx
          have hbt := hbd t ht
          have hlowY : ∀ t', t' ∈ placed → t'.2.2.2 < t.2.2.2 →
              (Q : Int) ∣ t'.2.2.1 ∧ (Q : Int) ∣ t'.2.2.2 := by
            intro t' ht' hlt
            have := hbd t' ht'
            exact ihn _ (by omega) t' ht' (Nat.le_refl _)
          refine ⟨hX t ht (fun t' ht' hor => ?_), hY t ht hlowY⟩
          rcases hor with hlt | ⟨heq, hlt⟩
          · exact hlowY t' ht' hlt
          · have := hbd t' ht'
            exact ihk _ (by omega) t' ht' (by omega) (Nat.le_refl _)
      intro t ht hy
      exact inner _ t ht hy (Nat.le_refl _)
  intro t ht
  exact outer _ t ht (Nat.le_refl _)

/-- **Tilings on a finer grid.** The refined set has a tiling by the refined rectangles exactly
if the set has a tiling by the rectangles (for rectangles with positive sides and a finite
set). -/
theorem tileable_fine_iff {Q : Nat} (hQ : 0 < Q) {D : Cell → Prop} {sizes : List (Nat × Nat)}
    (hpos : ∀ z, z ∈ sizes → 0 < z.1 ∧ 0 < z.2) (hfin : IsFinite D) :
    Tileable (scaleSizes Q sizes) (fine Q D) ↔ Tileable sizes D := by
  have hQ' : (0 : Int) < Q := by omega
  -- the scaling of a tile
  have hdiv : ∀ c : Cell, (((Q : Int) * c.1) / (Q : Int), ((Q : Int) * c.2) / (Q : Int)) = c := by
    intro c
    rw [Int.mul_ediv_cancel_left _ (by omega), Int.mul_ediv_cancel_left _ (by omega)]
  constructor
  · rintro ⟨placed, hp⟩
    obtain ⟨cells, hcells⟩ := hfin
    have hB : ∀ c, fine Q D c → -((Q * absBound cells : Nat) : Int) ≤ c.1 ∧
        -((Q * absBound cells : Nat) : Int) ≤ c.2 := by
      intro c hc
      have h1 := inSq_absBound (hcells _ hc)
      unfold InSq at h1
      dsimp only at h1
      obtain ⟨e1, u1, v1⟩ := div_mod_pos Q hQ c.1
      obtain ⟨e2, u2, v2⟩ := div_mod_pos Q hQ c.2
      have k1 : (Q : Int) * (-(absBound cells : Int)) ≤ (Q : Int) * (c.1 / (Q : Int)) :=
        Int.mul_le_mul_of_nonneg_left h1.1 (by omega)
      have k2 : (Q : Int) * (-(absBound cells : Int)) ≤ (Q : Int) * (c.2 / (Q : Int)) :=
        Int.mul_le_mul_of_nonneg_left h1.2.2.1 (by omega)
      rw [Int.mul_neg] at k1 k2
      rw [Int.natCast_mul]
      omega
    have hanc := fine_anchors hQ hpos hp hB
    -- the coarse tiles
    have hsz : ∀ t, t ∈ placed → ∃ z, z ∈ sizes ∧ t.1 = Q * z.1 ∧ t.2.1 = Q * z.2 := by
      intro t ht
      obtain ⟨z, hz, e⟩ := List.mem_map.mp (tiling_size hp ht)
      exact ⟨z, hz, (congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩
    let coarse : Nat × Nat × Cell → Nat × Nat × Cell :=
      fun t => (t.1 / Q, t.2.1 / Q, (t.2.2.1 / (Q : Int), t.2.2.2 / (Q : Int)))
    have hcov : ∀ t, t ∈ placed → ∀ c, Covers (coarse t) c ↔
        Covers t ((Q : Int) * c.1, (Q : Int) * c.2) := by
      intro t ht c
      obtain ⟨z, _, e1, e2⟩ := hsz t ht
      obtain ⟨⟨X, hX⟩, ⟨Y, hY⟩⟩ := hanc t ht
      have ht' : t = (Q * z.1, Q * z.2, ((Q : Int) * X, (Q : Int) * Y)) := by
        obtain ⟨t1, t2, t3⟩ := t
        dsimp only at e1 e2 hX hY
        rw [e1, e2, show t3 = ((Q : Int) * X, (Q : Int) * Y) from Prod.ext hX hY]
      rw [ht']
      unfold Covers
      dsimp only [coarse]
      rw [Nat.mul_div_cancel_left _ hQ, Nat.mul_div_cancel_left _ hQ,
        Int.mul_ediv_cancel_left _ (by omega), Int.mul_ediv_cancel_left _ (by omega)]
      rw [inRect_fine hQ z.1 z.2 (X, Y), hdiv c]
    refine ⟨placed.map coarse, fun t' ht' => ?_, ?_, fun c => ?_⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
      obtain ⟨z, hz, e1, e2⟩ := hsz t ht
      show (t.1 / Q, t.2.1 / Q) ∈ sizes
      rw [e1, e2, Nat.mul_div_cancel_left _ hQ, Nat.mul_div_cancel_left _ hQ]
      exact hz
    · refine List.pairwise_map.mpr (hp.2.1.imp_of_mem (fun {t t'} ht ht' hdis c hc => ?_))
      exact hdis _ ⟨(hcov t ht c).mp hc.1, (hcov t' ht' c).mp hc.2⟩
    · constructor
      · intro hc
        have hf : fine Q D ((Q : Int) * c.1, (Q : Int) * c.2) := by
          unfold fine; dsimp only; rw [hdiv c]; exact hc
        obtain ⟨t, ht, hct⟩ := tiling_cover hp hf
        exact ⟨coarse t, List.mem_map.mpr ⟨t, ht, rfl⟩, (hcov t ht c).mpr hct⟩
      · rintro ⟨t', ht', hc⟩
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
        have := tiling_mem hp ht ((hcov t ht c).mp hc)
        unfold fine at this
        dsimp only at this
        rwa [hdiv c] at this
  · rintro ⟨placed, hp⟩
    refine ⟨placed.map (fun t => (Q * t.1, Q * t.2.1, ((Q : Int) * t.2.2.1, (Q : Int) * t.2.2.2))),
      fun t' ht' => ?_, ?_, fun c => ?_⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
      exact List.mem_map.mpr ⟨_, tiling_size hp ht, rfl⟩
    · refine List.pairwise_map.mpr (hp.2.1.imp (fun {t t'} hdis c hc => ?_))
      exact hdis (c.1 / (Q : Int), c.2 / (Q : Int))
        ⟨(inRect_fine hQ t.1 t.2.1 t.2.2 c).mp hc.1, (inRect_fine hQ t'.1 t'.2.1 t'.2.2 c).mp hc.2⟩
    · unfold fine
      rw [hp.2.2]
      constructor
      · rintro ⟨t, ht, hc⟩
        exact ⟨_, List.mem_map.mpr ⟨t, ht, rfl⟩, (inRect_fine hQ t.1 t.2.1 t.2.2 c).mpr hc⟩
      · rintro ⟨t', ht', hc⟩
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
        exact ⟨t, ht, (inRect_fine hQ t.1 t.2.1 t.2.2 c).mp hc⟩

end Tiling.Rect2
