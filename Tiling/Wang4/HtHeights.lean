module

public import Tiling.Wang4.HtMin
public import Tiling.Topo.Tree
import Lean.Elab.Tactic.Omega

/-!
# The palette `{1, 2, 4, 9}`: heights of the rows of a tiling

Let a tiling by `{1, 2, 4, 9}` be given. The heights of a row `r` with the base `β` are
`rowH tile r β X = β + (number of monomers among the cells r.x0, …, X)` on the cuts
`X = r.x0 - 1, …, r.x1`. If the base has the right parity (`RowBase`), the parity of
`X - rowH X` is the color of the cut `X` (`rowH_west`, `rowH_east`), and the heights satisfy the
conditions within the row (`rowCellOK_in_row`).

Two overlapping rows `u` above `l` of a tiling with the least number of monomers, in which every
monomer has a cell below it, can be aligned by an even shift of the base of one of them
(`exists_pair_shift`, `exists_pair_shift'`): then the conditions between the two rows hold on
their common columns, and the heights of the two rows differ by at most one there (`PairOK`).
The proof applies the lemma on interleaved sequences (`seq_shift`) to the monomers of the two
rows on their common columns: below a monomer of `u` there is a cell with west color `1`, and
between two monomers of `l` there is a monomer of `u` (`no_free_segment`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo

/-- The sum of the south colors of the cells `(x0, y), …, (x0 + j - 1, y)`. -/
def scount (tile : Cell → WangTile) (y x0 : Int) : Nat → Int
  | 0 => 0
  | j + 1 => scount tile y x0 j + (tile (x0 + j, y)).south

/-- The height of the cut `X` of the row `r` with the base `β`. -/
def rowH (tile : Cell → WangTile) (r : Row) (β X : Int) : Int :=
  β + scount tile r.y r.x0 (X + 1 - r.x0).toNat

/-- The base of a row has the parity of the color of its first cut. -/
def RowBase (tile : Cell → WangTile) (r : Row) (β : Int) : Prop :=
  (r.x0 - 1 - β - (tile (r.x0, r.y)).west) % 2 = 0

theorem rowH_step (tile : Cell → WangTile) (r : Row) (β : Int) {X : Int} (hX : r.x0 ≤ X) :
    rowH tile r β X = rowH tile r β (X - 1) + (tile (X, r.y)).south := by
  unfold rowH
  have e1 : (X + 1 - r.x0).toNat = (X - 1 + 1 - r.x0).toNat + 1 := by omega
  rw [e1, scount]
  have e2 : r.x0 + ((X - 1 + 1 - r.x0).toNat : Int) = X := by omega
  rw [e2]
  omega

theorem rowH_start (tile : Cell → WangTile) (r : Row) (β : Int) :
    rowH tile r β (r.x0 - 1) = β := by
  unfold rowH
  rw [show (r.x0 - 1 + 1 - r.x0).toNat = 0 by omega]
  simp [scount]

theorem rowH_shift (tile : Cell → WangTile) (r : Row) (β e X : Int) :
    rowH tile r (β + e) X = rowH tile r β X + e := by
  unfold rowH
  omega

section

variable {S : Cell → Prop} {frame : Cell → Side → Nat} {tile : Cell → WangTile}

/-- **The parities of the cuts.** For a base of the right parity, the parity of `X - h` at the
west and the east cut of every cell of a row is the color of the cut. -/
theorem rowH_parity (ht : IsWangTiling (paletteTiles [1, 2, 4, 9]) S frame tile) {r : Row}
    (hr : IsRowOf S r) {β : Int} (hb : RowBase tile r β) :
    ∀ X, r.x0 ≤ X → X ≤ r.x1 →
      (X - 1 - rowH tile r β (X - 1) - (tile (X, r.y)).west) % 2 = 0 ∧
      (X - rowH tile r β X - (tile (X, r.y)).east) % 2 = 0 := by
  have key : ∀ k : Nat, r.x0 + k ≤ r.x1 →
      (r.x0 + k - 1 - rowH tile r β (r.x0 + k - 1) - (tile (r.x0 + k, r.y)).west) % 2 = 0 ∧
      (r.x0 + k - rowH tile r β (r.x0 + k) - (tile (r.x0 + k, r.y)).east) % 2 = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [Int.natCast_zero, Int.add_zero]
      have hc := hr.2.1 r.x0 (Int.le_refl _) (by omega)
      have f := tile_facts ht hc
      have hs := rowH_step tile r β (Int.le_refl r.x0)
      rw [rowH_start] at hs ⊢
      unfold RowBase at hb
      constructor
      · exact hb
      · rw [hs]
        omega
    | succ k ih =>
      intro hk
      obtain ⟨-, h2⟩ := ih (by omega)
      have hc := hr.2.1 (r.x0 + (k + 1 : Nat)) (by omega) (by omega)
      have hc' := hr.2.1 (r.x0 + k) (by omega) (by omega)
      have f := tile_facts ht hc
      have hag := tiling_agree ht hc .west (by
        simp only [neighbor]
        rw [show r.x0 + ((k + 1 : Nat) : Int) - 1 = r.x0 + k by omega]
        exact hc')
      simp only [neighbor, WangTile.color, Side.opposite,
        show r.x0 + ((k + 1 : Nat) : Int) - 1 = r.x0 + k by omega] at hag
      have hs := rowH_step tile r β (X := r.x0 + (k + 1 : Nat)) (by omega)
      rw [show r.x0 + ((k + 1 : Nat) : Int) - 1 = r.x0 + k by omega] at hs ⊢
      constructor
      · rw [hag]
        exact h2
      · rw [hs]
        omega
  intro X h1 h2
  have := key (X - r.x0).toNat (by omega)
  rw [show r.x0 + ((X - r.x0).toNat : Int) = X by omega] at this
  exact this

/-- **The conditions within a row.** For a tiling in which no south side of `S` on the
boundary has the frame color `1`, the heights of a row with a base of the right parity satisfy
all conditions at its cells except the one with the cell below. -/
theorem rowCellOK_in_row (ht : IsWangTiling (paletteTiles [1, 2, 4, 9]) S frame tile)
    (hnf : ∀ c, S c → ¬ S (c.1, c.2 + 1) → frame c .south ≠ 1) {r : Row} (hr : IsRowOf S r)
    {β : Int} (hb : RowBase tile r β) {X : Int} (h1 : r.x0 ≤ X) (h2 : X ≤ r.x1) :
    let a := rowH tile r β (X - 1)
    let b := rowH tile r β X
    (a ≤ b ∧ b ≤ a + 1 ∧ (b = a + 1 → (X - 1 - a) % 2 = 0)) ∧
    (¬ S (X - 1, r.y) → (X - 1 - a - frame (X, r.y) .west) % 2 = 0) ∧
    (¬ S (X + 1, r.y) → (X - b - frame (X, r.y) .east) % 2 = 0) ∧
    (¬ S (X, r.y - 1) → frame (X, r.y) .north = 1 → (X - 1 - a) % 2 = 1) ∧
    (¬ S (X, r.y + 1) → b = a) := by
  intro a b
  have hc := hr.2.1 X h1 h2
  have f := tile_facts ht hc
  obtain ⟨p1, p2⟩ := rowH_parity ht hr hb X h1 h2
  have hs : b = a + (tile (X, r.y)).south := rowH_step tile r β h1
  refine ⟨⟨by omega, by omega, fun h => by omega⟩, fun hn => ?_, fun hn => ?_, fun hn hf => ?_,
    fun hn => ?_⟩
  · have := tiling_frame ht hc .west (by simp only [neighbor]; exact hn)
    simp only [WangTile.color] at this
    rw [← this]
    exact p1
  · have := tiling_frame ht hc .east (by simp only [neighbor]; exact hn)
    simp only [WangTile.color] at this
    rw [← this]
    exact p2
  · have := tiling_frame ht hc .north (by simp only [neighbor]; exact hn)
    simp only [WangTile.color] at this
    omega
  · have h3 := tiling_frame ht hc .south (by simp only [neighbor]; exact hn)
    have h4 := hnf _ hc hn
    simp only [WangTile.color] at h3
    omega

/-- The conditions between two overlapping rows `u` above `l` with the given bases: on their
common columns the conditions with the cell below hold, and the heights differ by at most
one. -/
def PairOK (tile : Cell → WangTile) (u l : Row) (βu βl : Int) : Prop :=
  ∀ X, max u.x0 l.x0 ≤ X → X ≤ min u.x1 l.x1 →
    (rowH tile l βl X ≤ rowH tile u βu (X - 1) + 1 ∧
      (rowH tile u βu X ≤ rowH tile u βu (X - 1) ∨
        rowH tile u βu X ≤ rowH tile l βl (X - 1))) ∧
    rowH tile l βl X - rowH tile u βu X ≤ 1 ∧ rowH tile u βu X - rowH tile l βl X ≤ 1

theorem pairOK_shift {u l : Row} {βu βl : Int} (e : Int) :
    PairOK tile u l (βu + e) (βl + e) ↔ PairOK tile u l βu βl := by
  unfold PairOK
  simp only [rowH_shift]
  constructor
  · intro h X h1 h2
    have := h X h1 h2
    omega
  · intro h X h1 h2
    have := h X h1 h2
    omega

/-- **Aligning two overlapping rows.** In a tiling with the least number of monomers, in which
every monomer has a cell below it, the base of the lower of two overlapping rows can be
shifted by an even number so that the two rows satisfy the conditions between them. -/
theorem exists_pair_shift {L : List Cell} (hL : ∀ c, S c → c ∈ L)
    (hnf : ∀ c, S c → ¬ S (c.1, c.2 + 1) → frame c .south ≠ 1)
    (ht : IsWangTiling (paletteTiles [1, 2, 4, 9]) S frame tile)
    (hmin : ∀ tile', IsWangTiling (paletteTiles [1, 2, 4, 9]) S frame tile' →
      monoCount L tile ≤ monoCount L tile')
    {u l : Row} (hu : IsRowOf S u) (hl : IsRowOf S l) (hy : u.y + 1 = l.y)
    (hov1 : u.x0 ≤ l.x1) (hov2 : l.x0 ≤ u.x1) {βu βl : Int} (hbu : RowBase tile u βu)
    (hbl : RowBase tile l βl) : ∃ e : Int, e % 2 = 0 ∧ PairOK tile u l βu (βl + e) := by
  -- the common columns `p, …, q`
  obtain ⟨p, hp⟩ : ∃ p : Int, p = max u.x0 l.x0 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Int, q = min u.x1 l.x1 := ⟨_, rfl⟩
  have hu1 := hu.1
  have hl1 := hl.1
  have hpq : p ≤ q := by omega
  have hup : ∀ X, p ≤ X → X ≤ q → S (X, u.y) :=
    fun X h1 h2 => hu.2.1 X (by omega) (by omega)
  have hlo : ∀ X, p ≤ X → X ≤ q → S (X, u.y + 1) := by
    intro X h1 h2
    rw [hy]
    exact hl.2.1 X (by omega) (by omega)
  let N := (q - p + 1).toNat
  let δ : Nat → Int := fun j => rowH tile l βl (p - 1 + j) - rowH tile u βu (p - 1 + j)
  let mu : Nat → Nat := fun j => min (tile (p - 1 + j, u.y)).south 1
  let ml : Nat → Nat := fun j => min (tile (p - 1 + j, u.y + 1)).south 1
  have hmu : ∀ j, mu j ≤ 1 := fun j => Nat.min_le_right _ _
  have hml : ∀ j, ml j ≤ 1 := fun j => Nat.min_le_right _ _
  have hmuE : ∀ j, 1 ≤ j → j ≤ N → mu j = (tile (p - 1 + j, u.y)).south := by
    intro j h1 h2
    have := (tile_facts ht (hup (p - 1 + j) (by omega) (by omega))).2.2.1
    simp only [mu]
    omega
  have hmlE : ∀ j, 1 ≤ j → j ≤ N → ml j = (tile (p - 1 + j, u.y + 1)).south := by
    intro j h1 h2
    have := (tile_facts ht (hlo (p - 1 + j) (by omega) (by omega))).2.2.1
    simp only [ml]
    omega
  have hstep : ∀ j, j < N → δ (j + 1) = δ j + ml (j + 1) - mu (j + 1) := by
    intro j hj
    have s1 := rowH_step tile u βu (X := p - 1 + ((j + 1 : Nat) : Int)) (by omega)
    have s2 := rowH_step tile l βl (X := p - 1 + ((j + 1 : Nat) : Int)) (by omega)
    rw [← hy] at s2
    rw [show p - 1 + ((j + 1 : Nat) : Int) - 1 = p - 1 + (j : Int) by omega] at s1 s2
    rw [hmuE (j + 1) (by omega) (by omega), hmlE (j + 1) (by omega) (by omega)]
    simp only [δ]
    rw [s1, s2]
    omega
  have hF1 : ∀ j, j < N → mu (j + 1) = 1 → ml (j + 1) = 0 ∧ δ j % 2 = 1 := by
    intro j hj hm
    rw [hmuE (j + 1) (by omega) (by omega)] at hm
    have hX1 := hup (p - 1 + ((j + 1 : Nat) : Int)) (by omega) (by omega)
    have hX2 := hlo (p - 1 + ((j + 1 : Nat) : Int)) (by omega) (by omega)
    have f1 := tile_facts ht hX1
    have f2 := tile_facts ht hX2
    have hag := tiling_agree ht hX1 .south (by simp only [neighbor]; exact hX2)
    simp only [neighbor, WangTile.color, Side.opposite] at hag
    have pu := (rowH_parity ht hu hbu (p - 1 + ((j + 1 : Nat) : Int)) (by omega) (by omega)).1
    have pl := (rowH_parity ht hl hbl (p - 1 + ((j + 1 : Nat) : Int)) (by omega) (by omega)).1
    rw [← hy] at pl
    rw [show p - 1 + ((j + 1 : Nat) : Int) - 1 = p - 1 + (j : Int) by omega] at pu pl
    rw [hmlE (j + 1) (by omega) (by omega)]
    simp only [δ]
    constructor
    · omega
    · omega
  have hF2 : ∀ k i i', i' = i + k → 1 ≤ i → i < i' → i' ≤ N → ml i = 1 → ml i' = 1 →
      ∃ z, i < z ∧ z < i' ∧ mu z = 1 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro i i' hk h1 h2 h3 hi hi'
      by_cases hz : ∃ z, i < z ∧ z < i' ∧ ml z = 1
      · obtain ⟨z, hz1, hz2, hz3⟩ := hz
        obtain ⟨z', hz'1, hz'2, hz'3⟩ :=
          ih (z - i) (by omega) i z (by omega) h1 hz1 (by omega) hi hz3
        exact ⟨z', hz'1, by omega, hz'3⟩
      · refine Classical.byContradiction fun hno => ?_
        rw [hmlE i h1 (by omega)] at hi
        rw [hmlE i' (by omega) h3] at hi'
        apply no_free_segment hL hnf ht hmin (y := u.y + 1) (Y := p - 1 + (i : Int))
          (Y' := p - 1 + (i' : Int)) (by omega) (fun Z h1 h2 => hlo Z (by omega) (by omega))
          hi hi'
        intro Z hZ1 hZ2
        have hZu := hup Z (by omega) (by omega)
        have hZl := hlo Z (by omega) (by omega)
        have fl := tile_facts ht hZl
        have hag := tiling_agree ht hZu .south (by simp only [neighbor]; exact hZl)
        simp only [neighbor, WangTile.color, Side.opposite] at hag
        have e1 : p - 1 + (((Z - p + 1).toNat : Nat) : Int) = Z := by omega
        have hm1 := hmlE (Z - p + 1).toNat (by omega) (by omega)
        have hm2 := hmuE (Z - p + 1).toNat (by omega) (by omega)
        rw [e1] at hm1 hm2
        have n1 : ml (Z - p + 1).toNat ≠ 1 := fun h => hz ⟨_, by omega, by omega, h⟩
        have n2 : mu (Z - p + 1).toNat ≠ 1 := fun h => hno ⟨_, by omega, by omega, h⟩
        have fu := tile_facts ht hZu
        constructor
        · omega
        · omega
  obtain ⟨e, he, hrange, hfirst⟩ := seq_shift N δ mu ml hmu hml hstep hF1
    (fun i i' h1 h2 h3 hi hi' => hF2 (i' - i) i i' (by omega) h1 h2 h3 hi hi')
  refine ⟨e, he, fun X hX1 hX2 => ?_⟩
  have hXu := hup X (by omega) (by omega)
  have hXl := hlo X (by omega) (by omega)
  let j := (X - p + 1).toNat
  have hjX : p - 1 + (j : Int) = X := by omega
  have hδ : δ j = rowH tile l βl X - rowH tile u βu X := by
    simp only [δ]
    rw [hjX]
  have hr := hrange j (by omega)
  have s1 := rowH_step tile u βu (X := X) (by omega)
  have hmj := hmuE j (by omega) (by omega)
  rw [hjX] at hmj
  have fu := tile_facts ht hXu
  simp only [rowH_shift]
  by_cases hm : (tile (X, u.y)).south = 1
  · have hfj := hfirst (j - 1) (by omega) (by rw [show j - 1 + 1 = j by omega, hmj]; exact hm)
    have hst := hstep (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at hst
    have hF := (hF1 (j - 1) (by omega) (by rw [show j - 1 + 1 = j by omega, hmj]; exact hm)).1
    rw [show j - 1 + 1 = j by omega] at hF
    have hδ' : δ (j - 1) = rowH tile l βl (X - 1) - rowH tile u βu (X - 1) := by
      simp only [δ]
      rw [show p - 1 + ((j - 1 : Nat) : Int) = X - 1 by omega]
    rw [hmj] at hst
    refine ⟨⟨by omega, Or.inr (by omega)⟩, by omega, by omega⟩
  · refine ⟨⟨by omega, Or.inl (by omega)⟩, by omega, by omega⟩

/-- **Aligning two overlapping rows, the upper one moving.** -/
theorem exists_pair_shift' {L : List Cell} (hL : ∀ c, S c → c ∈ L)
    (hnf : ∀ c, S c → ¬ S (c.1, c.2 + 1) → frame c .south ≠ 1)
    (ht : IsWangTiling (paletteTiles [1, 2, 4, 9]) S frame tile)
    (hmin : ∀ tile', IsWangTiling (paletteTiles [1, 2, 4, 9]) S frame tile' →
      monoCount L tile ≤ monoCount L tile')
    {u l : Row} (hu : IsRowOf S u) (hl : IsRowOf S l) (hy : u.y + 1 = l.y)
    (hov1 : u.x0 ≤ l.x1) (hov2 : l.x0 ≤ u.x1) {βu βl : Int} (hbu : RowBase tile u βu)
    (hbl : RowBase tile l βl) : ∃ e : Int, e % 2 = 0 ∧ PairOK tile u l (βu + e) βl := by
  obtain ⟨e, he, h⟩ := exists_pair_shift hL hnf ht hmin hu hl hy hov1 hov2 hbu hbl
  refine ⟨-e, by omega, ?_⟩
  rw [← pairOK_shift e]
  rw [show βu + -e + e = βu by omega]
  exact h

theorem rowBase_shift {r : Row} {β e : Int} (he : e % 2 = 0) :
    RowBase tile r (β + e) ↔ RowBase tile r β := by
  unfold RowBase
  omega

end

end Tiling.Wang4
