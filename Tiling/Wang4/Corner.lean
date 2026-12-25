module

public import Tiling.Wang4.Instance
import Lean.Elab.Tactic.Omega

/-!
# The corner algorithm

Let `d₁` and `d₂` be two adjacent sides that separate the tiles of `T`: no two different tiles
of `T` have the same colors on both. Then a framed set of cells has at most one tiling, and the
tiling is found by propagation from the corner of `d₁` and `d₂`.

The algorithm proceeds in rounds on partial placements of tiles (`cornerRound`,
`cornerIter`). In one round every cell looks at its two neighbors on the sides `d₁` and `d₂`:
if the colors on these two sides are known, from the frame or from the tile that the neighbor
received in an earlier round (`knownColor`), the cell receives the first tile of `T` with
these two colors (`findTile`), if there is one.

* A tile that the algorithm places is the tile of every tiling (`cornerIter_sound`).
* If a tiling exists, a cell has received its tile once the round number exceeds its rank,
  for any rank function that decreases toward the two neighbors (`cornerIter_complete`). For
  the corner of the north and the west side, a rank is given by `x + y`: the cells are visited
  in the order of their diagonals, and all cells with `x + y < m + k` have their tiles after
  `k` rounds if `x + y ≥ m` for all cells (`cornerIter_complete_height`).
* Hence a tiling exists exactly if the placement after sufficiently many rounds is a tiling
  (`exists_tiling_iff_cornerIter`), and it is unique (`tiling_unique_of_separates`).

For a set of cells given by a list, the placement of each round is stored as a table with at
most one entry per cell (`cornerTable`, `length_cornerTable_le`), as many rounds as there are
cells suffice, and the final test is a computation: `cornerDecide` returns `true` exactly if
the framed set has a tiling (`cornerDecide_iff`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling

section Defs

variable (T : List WangTile) (d₁ d₂ : Side) (S : Cell → Prop) [DecidablePred S]
  (frame : Cell → Side → Nat)

/-- The color on the side `d` of the cell `c`, as far as it is known from a partial placement
`P`: the color of the frame if the edge is a boundary edge, and the color on the opposite side
of the tile of the neighbor if the neighbor has a tile. -/
def knownColor (P : Cell → Option WangTile) (c : Cell) (d : Side) : Option Nat :=
  if S (neighbor c d) then (P (neighbor c d)).map fun t => t.color d.opposite
  else some (frame c d)

/-- The first tile of `T` with the color `a` on the side `d₁` and the color `b` on the side
`d₂`. -/
def findTile (a b : Nat) : Option WangTile :=
  T.find? fun t => t.color d₁ == a && t.color d₂ == b

/-- One round of the corner algorithm: every cell whose colors on the sides `d₁` and `d₂` are
known receives the first tile with these colors. -/
def cornerRound (P : Cell → Option WangTile) (c : Cell) : Option WangTile :=
  if S c then
    (knownColor S frame P c d₁).bind fun a =>
      (knownColor S frame P c d₂).bind fun b => findTile T d₁ d₂ a b
  else none

/-- The partial placement after `k` rounds of the corner algorithm. -/
def cornerIter : Nat → Cell → Option WangTile
  | 0 => fun _ => none
  | k + 1 => cornerRound T d₁ d₂ S frame (cornerIter k)

end Defs

section Rounds

variable {T : List WangTile} {d₁ d₂ : Side} {S : Cell → Prop} [DecidablePred S]
  {frame : Cell → Side → Nat}

theorem findTile_some {a b : Nat} {t : WangTile} (h : findTile T d₁ d₂ a b = some t) :
    t ∈ T ∧ t.color d₁ = a ∧ t.color d₂ = b := by
  unfold findTile at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hp
  exact ⟨hm, hp⟩

/-- If the sides `d₁` and `d₂` separate the tiles, a tile of `T` is found from its colors on
these two sides. -/
theorem findTile_of_mem (hsep : Separates T d₁ d₂) {t : WangTile} (ht : t ∈ T) :
    findTile T d₁ d₂ (t.color d₁) (t.color d₂) = some t := by
  cases h : findTile T d₁ d₂ (t.color d₁) (t.color d₂) with
  | none =>
    unfold findTile at h
    have := List.find?_eq_none.mp h t ht
    simp at this
  | some u =>
    obtain ⟨hu, h1, h2⟩ := findTile_some h
    rw [hsep u hu t ht h1 h2]

theorem cornerRound_some {P : Cell → Option WangTile} {c : Cell} {t : WangTile} :
    cornerRound T d₁ d₂ S frame P c = some t ↔
      S c ∧ ∃ a b, knownColor S frame P c d₁ = some a ∧ knownColor S frame P c d₂ = some b ∧
        findTile T d₁ d₂ a b = some t := by
  unfold cornerRound
  by_cases hc : S c
  · rw [ite_eq_left hc, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨a, ha, h⟩
      obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨hc, a, b, ha, hb, h⟩
    · rintro ⟨-, a, b, ha, hb, h⟩
      exact ⟨a, ha, Option.bind_eq_some_iff.mpr ⟨b, hb, h⟩⟩
  · rw [ite_eq_right hc]
    constructor
    · intro h; simp at h
    · rintro ⟨h, -⟩; exact absurd h hc

/-- A known color is the color of every tiling that agrees with the partial placement. -/
theorem knownColor_eq_of_tiling {tile : Cell → WangTile} (ht : IsWangTiling T S frame tile)
    {P : Cell → Option WangTile} {c : Cell} (hc : S c) {d : Side} {a : Nat}
    (hP : ∀ t, P (neighbor c d) = some t → t = tile (neighbor c d))
    (h : knownColor S frame P c d = some a) : a = (tile c).color d := by
  unfold knownColor at h
  obtain ⟨-, hsides⟩ := ht c hc
  by_cases hn : S (neighbor c d)
  · rw [ite_eq_left hn] at h
    obtain ⟨t, hPt, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [hP t hPt]
    exact ((hsides d).1 hn).symm
  · rw [ite_eq_right hn] at h
    rw [← Option.some.inj h]
    exact ((hsides d).2 hn).symm

/-- The color on a side of a cell is known once the neighbor on this side, if it belongs
to the set, has its tile. -/
theorem knownColor_of_tiling {tile : Cell → WangTile} (ht : IsWangTiling T S frame tile)
    {P : Cell → Option WangTile} {c : Cell} (hc : S c) {d : Side}
    (hP : S (neighbor c d) → P (neighbor c d) = some (tile (neighbor c d))) :
    knownColor S frame P c d = some ((tile c).color d) := by
  unfold knownColor
  obtain ⟨-, hsides⟩ := ht c hc
  by_cases hn : S (neighbor c d)
  · rw [ite_eq_left hn, hP hn, Option.map_some, (hsides d).1 hn]
  · rw [ite_eq_right hn, (hsides d).2 hn]

/-- A tile that the corner algorithm places is a tile of `T` on a cell of the set. -/
theorem cornerIter_mem {k : Nat} {c : Cell} {t : WangTile}
    (h : cornerIter T d₁ d₂ S frame k c = some t) : t ∈ T ∧ S c := by
  cases k with
  | zero => simp [cornerIter] at h
  | succ k =>
    rw [cornerIter] at h
    obtain ⟨hc, a, b, -, -, hf⟩ := cornerRound_some.mp h
    exact ⟨(findTile_some hf).1, hc⟩

/-- **Soundness of the propagation.** If the sides `d₁` and `d₂` separate the tiles, every
tile that the corner algorithm places is the tile of every tiling on this cell. -/
theorem cornerIter_sound (hsep : Separates T d₁ d₂) {tile : Cell → WangTile}
    (ht : IsWangTiling T S frame tile) :
    ∀ (k : Nat) (c : Cell) (t : WangTile), cornerIter T d₁ d₂ S frame k c = some t →
      t = tile c := by
  intro k
  induction k with
  | zero => intro c t h; simp [cornerIter] at h
  | succ k ih =>
    intro c t h
    rw [cornerIter] at h
    obtain ⟨hc, a, b, ha, hb, hf⟩ := cornerRound_some.mp h
    have ha' := knownColor_eq_of_tiling ht hc (fun t' => ih _ t') ha
    have hb' := knownColor_eq_of_tiling ht hc (fun t' => ih _ t') hb
    obtain ⟨htT, h1, h2⟩ := findTile_some hf
    exact hsep t htT (tile c) (ht c hc).1 (by rw [h1, ha']) (by rw [h2, hb'])

/-- **Completeness of the propagation.** Let `rank` be a function on the cells that decreases
when passing from a cell of the set to its neighbor in the set on the side `d₁` or `d₂`. If a
tiling exists, every cell of rank less than `k` has its tile after `k` rounds. -/
theorem cornerIter_complete (hsep : Separates T d₁ d₂) {tile : Cell → WangTile}
    (ht : IsWangTiling T S frame tile) (rank : Cell → Nat)
    (h₁ : ∀ c, S c → S (neighbor c d₁) → rank (neighbor c d₁) < rank c)
    (h₂ : ∀ c, S c → S (neighbor c d₂) → rank (neighbor c d₂) < rank c) :
    ∀ (k : Nat) (c : Cell), S c → rank c < k →
      cornerIter T d₁ d₂ S frame k c = some (tile c) := by
  intro k
  induction k with
  | zero => intro c _ h; omega
  | succ k ih =>
    intro c hc hr
    rw [cornerIter]
    apply cornerRound_some.mpr
    refine ⟨hc, _, _,
      knownColor_of_tiling ht hc (fun hn => ih _ hn (by have := h₁ c hc hn; omega)),
      knownColor_of_tiling ht hc (fun hn => ih _ hn (by have := h₂ c hc hn; omega)),
      findTile_of_mem hsep (ht c hc).1⟩

/-- **The cells are settled in the order of their height.** The height of a cell is the sum
of its coordinates for the sides `d₁` and `d₂`; for the north and the west side it is `x + y`.
If all cells of the set have height at least `m` and a tiling exists, every cell of height
less than `m + k` has its tile after `k` rounds. -/
theorem cornerIter_complete_height (hadj : SidesAdj d₁ d₂) (hsep : Separates T d₁ d₂)
    {tile : Cell → WangTile} (ht : IsWangTiling T S frame tile) {m : Int}
    (hm : ∀ c, S c → m ≤ sideCoord d₁ c + sideCoord d₂ c) :
    ∀ (k : Nat) (c : Cell), S c → sideCoord d₁ c + sideCoord d₂ c < m + k →
      cornerIter T d₁ d₂ S frame k c = some (tile c) := by
  intro k c hc hk
  refine cornerIter_complete hsep ht (fun c => (sideCoord d₁ c + sideCoord d₂ c - m).toNat)
    ?_ ?_ k c hc ?_
  · intro c hc hn
    have e1 := sideCoord_neighbor d₁ c
    have e2 := sideCoord_neighbor_adj hadj.symm c
    have := hm _ hn
    have := hm c hc
    show (sideCoord d₁ (neighbor c d₁) + sideCoord d₂ (neighbor c d₁) - m).toNat <
      (sideCoord d₁ c + sideCoord d₂ c - m).toNat
    omega
  · intro c hc hn
    have e1 := sideCoord_neighbor d₂ c
    have e2 := sideCoord_neighbor_adj hadj c
    have := hm _ hn
    have := hm c hc
    show (sideCoord d₁ (neighbor c d₂) + sideCoord d₂ (neighbor c d₂) - m).toNat <
      (sideCoord d₁ c + sideCoord d₂ c - m).toNat
    omega
  · have := hm c hc
    show (sideCoord d₁ c + sideCoord d₂ c - m).toNat < k
    omega

/-- **Correctness of the corner algorithm.** If the sides `d₁` and `d₂` separate the tiles
and every cell of the set has rank less than `N`, the framed set has a tiling exactly if the
placement after `N` rounds is a tiling. -/
theorem exists_tiling_iff_cornerIter (hsep : Separates T d₁ d₂) (rank : Cell → Nat)
    (h₁ : ∀ c, S c → S (neighbor c d₁) → rank (neighbor c d₁) < rank c)
    (h₂ : ∀ c, S c → S (neighbor c d₂) → rank (neighbor c d₂) < rank c) {N : Nat}
    (hN : ∀ c, S c → rank c < N) :
    (∃ tile, IsWangTiling T S frame tile) ↔
      IsWangTiling T S frame fun c => (cornerIter T d₁ d₂ S frame N c).getD default := by
  constructor
  · rintro ⟨tile, ht⟩
    refine isWangTiling_congr_tile (fun c hc => ?_) ht
    rw [cornerIter_complete hsep ht rank h₁ h₂ N c hc (hN c hc)]
    rfl
  · exact fun h => ⟨_, h⟩

/-- **The tiling is unique.** If two adjacent sides separate the tiles, two tilings of a
framed set with a rank function agree on every cell. -/
theorem tiling_unique_of_separates (hsep : Separates T d₁ d₂) (rank : Cell → Nat)
    (h₁ : ∀ c, S c → S (neighbor c d₁) → rank (neighbor c d₁) < rank c)
    (h₂ : ∀ c, S c → S (neighbor c d₂) → rank (neighbor c d₂) < rank c)
    {tile tile' : Cell → WangTile} (ht : IsWangTiling T S frame tile)
    (ht' : IsWangTiling T S frame tile') : ∀ c, S c → tile c = tile' c := by
  intro c hc
  have e1 := cornerIter_complete hsep ht rank h₁ h₂ (rank c + 1) c hc (Nat.lt_succ_self _)
  have e2 := cornerIter_complete hsep ht' rank h₁ h₂ (rank c + 1) c hc (Nat.lt_succ_self _)
  rw [e1] at e2
  exact Option.some.inj e2

end Rounds

/-! ## Sets of cells given by a list -/

section Lists

variable (T : List WangTile) (d₁ d₂ : Side) (cells : List Cell) (frame : Cell → Side → Nat)

/-- The table of the tiles placed after `k` rounds of the corner algorithm on the cells of a
list. Every round computes its table from the table of the previous round. -/
def cornerTable : Nat → List (Cell × WangTile)
  | 0 => []
  | k + 1 => tabulate cells
      (cornerRound T d₁ d₂ (fun c => c ∈ cells) frame (tableFun (cornerTable k)))

/-- The decision procedure of the corner algorithm for the cells of a list: run as many
rounds as there are cells, and test whether the resulting placement is a tiling. -/
def cornerDecide : Bool :=
  checkTiling T cells frame (placement (cornerTable T d₁ d₂ cells frame cells.length))

/-- The table after `k` rounds stores the placement after `k` rounds. -/
theorem tableFun_cornerTable (k : Nat) :
    tableFun (cornerTable T d₁ d₂ cells frame k) =
      cornerIter T d₁ d₂ (fun c => c ∈ cells) frame k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext c
    rw [cornerTable, tableFun_tabulate, ih, cornerIter]
    by_cases hc : c ∈ cells
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
      unfold cornerRound
      rw [ite_eq_right hc]

/-- Every table of the corner algorithm has at most one entry per cell. -/
theorem length_cornerTable_le (k : Nat) :
    (cornerTable T d₁ d₂ cells frame k).length ≤ cells.length := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k => exact length_tabulate_le _ _

/-- **The corner algorithm decides the tiling problem.** If the adjacent sides `d₁` and `d₂`
separate the tiles of `T`, the procedure returns `true` exactly if the framed set of the cells
of the list has a tiling by `T`. It uses as many rounds as there are cells. -/
theorem cornerDecide_iff (hadj : SidesAdj d₁ d₂) (hsep : Separates T d₁ d₂) :
    cornerDecide T d₁ d₂ cells frame = true ↔
      ∃ tile, IsWangTiling T (fun c => c ∈ cells) frame tile := by
  unfold cornerDecide
  rw [checkTiling_iff]
  have e : placement (cornerTable T d₁ d₂ cells frame cells.length) =
      fun c => (cornerIter T d₁ d₂ (fun c => c ∈ cells) frame cells.length c).getD default := by
    funext c
    unfold placement
    rw [tableFun_cornerTable]
  rw [e]
  refine (exists_tiling_iff_cornerIter hsep
    (rankIn (fun c => sideCoord d₁ c + sideCoord d₂ c) cells) ?_ ?_
    (fun c hc => rankIn_lt_length hc)).symm
  · intro c _ hn
    apply rankIn_lt_of_lt hn
    have e1 := sideCoord_neighbor d₁ c
    have e2 := sideCoord_neighbor_adj hadj.symm c
    show sideCoord d₁ (neighbor c d₁) + sideCoord d₂ (neighbor c d₁) <
      sideCoord d₁ c + sideCoord d₂ c
    omega
  · intro c _ hn
    apply rankIn_lt_of_lt hn
    have e1 := sideCoord_neighbor d₂ c
    have e2 := sideCoord_neighbor_adj hadj c
    show sideCoord d₁ (neighbor c d₂) + sideCoord d₂ (neighbor c d₂) <
      sideCoord d₁ c + sideCoord d₂ c
    omega

/-- For a set of tiles with a separating corner, the corner algorithm at this corner decides
the tiling problem of every framed set given by a list of cells. -/
theorem exists_cornerDecide (h : HasSeparatingCorner T) :
    ∃ d₁ d₂, ∀ (cells : List Cell) (frame : Cell → Side → Nat),
      cornerDecide T d₁ d₂ cells frame = true ↔
        ∃ tile, IsWangTiling T (fun c => c ∈ cells) frame tile := by
  obtain ⟨d₁, d₂, hadj, hsep⟩ := h
  exact ⟨d₁, d₂, fun cells frame => cornerDecide_iff T d₁ d₂ cells frame hadj hsep⟩

end Lists

end Tiling.Wang4
