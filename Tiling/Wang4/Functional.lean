module

public import Tiling.Wang4.Instance
import Lean.Elab.Tactic.Omega

/-!
# The algorithm for a functional side

Let the side `d` be functional for `T`: any two rivals with the same color on `d` have the same
color on the opposite side. Let `e` be a side adjacent to `d`. For the north side as `d` and
the west side as `e`, the algorithm first determines the colors of all horizontal edges, column
by column from north to south, and then decides every row by a scan from west to east.

* **Local tiles** (`localTiles`). A tiling can use on a cell `c` only tiles that have the
  colors of the frame on the boundary edges of `c` and, on every other side `s`, a color that
  some tile of `T` shows on the opposite side (`tile_mem_localTiles`). Two local tiles of a
  cell are rivals (`rivals_of_mem_localTiles`), so that among the local tiles the color on `d`
  determines the color on the opposite side (`nextColor_of_mem`).
* **The colors on the sides `d`** (`colorRound`, `colorIter`). In one round every cell learns
  its color on the side `d` from the frame, or from the color of its neighbor on this side and
  the local tiles of this neighbor. In every tiling the tiles have these colors
  (`colorIter_complete`).
* **The scan** (`rowTiles`, `scanRound`, `scanIter`). The candidates of a cell are its local
  tiles with the determined colors on the side `d` and on the opposite side. In one round of
  the scan a candidate of a cell survives if the cell has no neighbor on the side `e`, or if
  some surviving candidate of this neighbor has the matching color.
* **Correctness** (`exists_tiling_iff_scanIter`). The framed set has a tiling exactly if, after
  sufficiently many rounds, every cell has a surviving candidate. The tiling is then chosen
  backward along every row (`exists_tiling_of_scanIter`); this direction does not use that the
  side is functional.

For a set of cells given by a list, all rounds compute tables, as many rounds as there are
cells suffice for each of the two phases, and `functionalDecide` returns `true` exactly if the
framed set has a tiling (`functionalDecide_iff`). In particular the tiling problem of a set of
tiles with the same color on one side is decided in this way (`constantSideDecide_iff`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling

section Defs

variable (T : List WangTile) (d e : Side) (S : Cell → Prop) [DecidablePred S]
  (frame : Cell → Side → Nat)

/-- The local tiles of a cell: the tiles of `T` that have the colors of the frame on the
boundary edges of the cell and, on every side with a neighbor in the set, a color that some
tile of `T` shows on the opposite side. -/
def localTiles (c : Cell) : List WangTile :=
  T.filter fun t => allSides.all fun s =>
    if S (neighbor c s) then decide (Shows T s.opposite (t.color s)) else t.color s == frame c s

/-- The color on the side opposite to `d` of the first local tile of the cell `c` with the
color `a` on the side `d`. -/
def nextColor (c : Cell) (a : Nat) : Option Nat :=
  ((localTiles T S frame c).find? fun t => t.color d == a).map fun t => t.color d.opposite

/-- One round of the determination of the colors on the sides `d`: a cell without a neighbor
on the side `d` has the color of the frame, and a cell whose neighbor has the color `a` has the
color that the local tiles of the neighbor with the color `a` show on the opposite side. -/
def colorRound (V : Cell → Option Nat) (c : Cell) : Option Nat :=
  if S c then
    if S (neighbor c d) then (V (neighbor c d)).bind (nextColor T d S frame (neighbor c d))
    else some (frame c d)
  else none

/-- The colors on the sides `d` that are determined after `k` rounds. -/
def colorIter : Nat → Cell → Option Nat
  | 0 => fun _ => none
  | k + 1 => colorRound T d S frame (colorIter k)

/-- The candidates of a cell for given colors `V` on the sides `d`: the local tiles that have
the given color on the side `d` and, if the cell has a neighbor on the opposite side, the given
color of this neighbor on the opposite side. -/
def rowTiles (V : Cell → Option Nat) (c : Cell) : List WangTile :=
  (localTiles T S frame c).filter fun t =>
    V c == some (t.color d) &&
      (!decide (S (neighbor c d.opposite)) ||
        V (neighbor c d.opposite) == some (t.color d.opposite))

/-- One round of the scan in the direction away from the side `e`: a candidate of a cell
survives if the cell has no neighbor on the side `e`, or if some surviving candidate of this
neighbor has, on the opposite side, the color of the candidate on the side `e`. -/
def scanRound (C Q : Cell → List WangTile) (c : Cell) : List WangTile :=
  if S c then
    (C c).filter fun t =>
      !decide (S (neighbor c e)) ||
        (Q (neighbor c e)).any fun u => u.color e.opposite == t.color e
  else []

/-- The surviving candidates after `k` rounds of the scan. -/
def scanIter (C : Cell → List WangTile) : Nat → Cell → List WangTile
  | 0 => fun _ => []
  | k + 1 => scanRound e S C (scanIter C k)

end Defs

section Rounds

variable {T : List WangTile} {d e : Side} {S : Cell → Prop} [DecidablePred S]
  {frame : Cell → Side → Nat}

theorem mem_localTiles {c : Cell} {t : WangTile} :
    t ∈ localTiles T S frame c ↔ t ∈ T ∧ ∀ s,
      (S (neighbor c s) → Shows T s.opposite (t.color s)) ∧
      (¬ S (neighbor c s) → t.color s = frame c s) := by
  unfold localTiles
  rw [List.mem_filter, List.all_eq_true]
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun s => ?_⟩
    have hs := h s (mem_allSides s)
    by_cases hn : S (neighbor c s)
    · rw [ite_eq_left hn] at hs
      exact ⟨fun _ => of_decide_eq_true hs, fun h' => absurd hn h'⟩
    · rw [ite_eq_right hn] at hs
      exact ⟨fun h' => absurd h' hn, fun _ => beq_iff_eq.mp hs⟩
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun s _ => ?_⟩
    by_cases hn : S (neighbor c s)
    · rw [ite_eq_left hn]; exact decide_eq_true ((h s).1 hn)
    · rw [ite_eq_right hn]; exact beq_iff_eq.mpr ((h s).2 hn)

/-- The tile of a tiling on a cell is a local tile of the cell. -/
theorem tile_mem_localTiles {tile : Cell → WangTile} (ht : IsWangTiling T S frame tile)
    {c : Cell} (hc : S c) : tile c ∈ localTiles T S frame c := by
  obtain ⟨hmem, hsides⟩ := ht c hc
  refine mem_localTiles.mpr ⟨hmem, fun s => ⟨fun hn => ?_, (hsides s).2⟩⟩
  exact ⟨tile (neighbor c s), (ht _ hn).1, ((hsides s).1 hn).symm⟩

/-- Two local tiles of a cell are rivals: where they differ, the side is not a boundary edge,
and both colors occur on the opposite side. -/
theorem rivals_of_mem_localTiles {c : Cell} {t u : WangTile} (ht : t ∈ localTiles T S frame c)
    (hu : u ∈ localTiles T S frame c) : Rivals T t u := by
  intro s hne
  obtain ⟨-, h1⟩ := mem_localTiles.mp ht
  obtain ⟨-, h2⟩ := mem_localTiles.mp hu
  by_cases hn : S (neighbor c s)
  · exact ⟨(h1 s).1 hn, (h2 s).1 hn⟩
  · exact absurd (((h1 s).2 hn).trans ((h2 s).2 hn).symm) hne

/-- If the side `d` is functional, the color of a local tile on the side `d` determines its
color on the opposite side. -/
theorem nextColor_of_mem (hfun : Functional T d) {c : Cell} {t : WangTile}
    (ht : t ∈ localTiles T S frame c) :
    nextColor T d S frame c (t.color d) = some (t.color d.opposite) := by
  unfold nextColor
  cases h : (localTiles T S frame c).find? (fun u => u.color d == t.color d) with
  | none =>
    have := List.find?_eq_none.mp h t ht
    simp at this
  | some u =>
    have hu := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    have hud : u.color d = t.color d := beq_iff_eq.mp hp
    rw [Option.map_some,
      hfun u (mem_localTiles.mp hu).1 t (mem_localTiles.mp ht).1 (rivals_of_mem_localTiles hu ht) hud]

/-- **The colors on the sides `d` are determined.** Let the side `d` be functional, and let
`rank` decrease when passing from a cell of the set to its neighbor in the set on the side
`d`. In every tiling, the tile of a cell of rank less than `k` has on the side `d` the color
that is determined after `k` rounds. -/
theorem colorIter_complete (hfun : Functional T d) {tile : Cell → WangTile}
    (ht : IsWangTiling T S frame tile) (rank : Cell → Nat)
    (hr : ∀ c, S c → S (neighbor c d) → rank (neighbor c d) < rank c) :
    ∀ (k : Nat) (c : Cell), S c → rank c < k →
      colorIter T d S frame k c = some ((tile c).color d) := by
  intro k
  induction k with
  | zero => intro c _ h; omega
  | succ k ih =>
    intro c hc hk
    rw [colorIter]
    unfold colorRound
    rw [ite_eq_left hc]
    obtain ⟨-, hsides⟩ := ht c hc
    by_cases hn : S (neighbor c d)
    · rw [ite_eq_left hn, ih _ hn (by have := hr c hc hn; omega), Option.bind_some,
        nextColor_of_mem hfun (tile_mem_localTiles ht hn), (hsides d).1 hn]
    · rw [ite_eq_right hn, (hsides d).2 hn]

theorem mem_rowTiles {V : Cell → Option Nat} {c : Cell} {t : WangTile} :
    t ∈ rowTiles T d S frame V c ↔ t ∈ localTiles T S frame c ∧ V c = some (t.color d) ∧
      (S (neighbor c d.opposite) → V (neighbor c d.opposite) = some (t.color d.opposite)) := by
  unfold rowTiles
  rw [List.mem_filter, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun hn => h3.resolve_left (fun h => h hn)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    by_cases hn : S (neighbor c d.opposite)
    · exact Or.inr (h3 hn)
    · exact Or.inl hn

theorem mem_scanRound {C Q : Cell → List WangTile} {c : Cell} {t : WangTile} :
    t ∈ scanRound e S C Q c ↔ S c ∧ t ∈ C c ∧
      (S (neighbor c e) → ∃ u ∈ Q (neighbor c e), u.color e.opposite = t.color e) := by
  unfold scanRound
  by_cases hc : S c
  · rw [ite_eq_left hc, List.mem_filter, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.any_eq_true]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨hc, h1, fun hn => ?_⟩
      obtain ⟨u, hu, hcol⟩ := h2.resolve_left (fun h => h hn)
      exact ⟨u, hu, beq_iff_eq.mp hcol⟩
    · rintro ⟨-, h1, h2⟩
      refine ⟨h1, ?_⟩
      by_cases hn : S (neighbor c e)
      · obtain ⟨u, hu, hcol⟩ := h2 hn
        exact Or.inr ⟨u, hu, beq_iff_eq.mpr hcol⟩
      · exact Or.inl hn
  · rw [ite_eq_right hc]
    constructor
    · intro h; simp at h
    · rintro ⟨h, -⟩; exact absurd h hc

/-- A surviving candidate is a candidate of a cell of the set. -/
theorem mem_scanIter_sub {C : Cell → List WangTile} {k : Nat} {c : Cell} {t : WangTile}
    (h : t ∈ scanIter e S C k c) : S c ∧ t ∈ C c := by
  cases k with
  | zero => simp [scanIter] at h
  | succ k =>
    rw [scanIter] at h
    obtain ⟨hc, hC, -⟩ := mem_scanRound.mp h
    exact ⟨hc, hC⟩

/-- A candidate that survives `k` rounds survives `k + 1` rounds. -/
theorem scanIter_mono (C : Cell → List WangTile) :
    ∀ (k : Nat) (c : Cell) (t : WangTile), t ∈ scanIter e S C k c →
      t ∈ scanIter e S C (k + 1) c := by
  intro k
  induction k with
  | zero => intro c t h; simp [scanIter] at h
  | succ k ih =>
    intro c t h
    rw [scanIter] at h ⊢
    obtain ⟨hc, hC, hQ⟩ := mem_scanRound.mp h
    refine mem_scanRound.mpr ⟨hc, hC, fun hn => ?_⟩
    obtain ⟨u, hu, hcol⟩ := hQ hn
    exact ⟨u, ih _ u hu, hcol⟩

/-- A surviving candidate of a cell with a neighbor on the side `e` matches a surviving
candidate of this neighbor. -/
theorem exists_pred_of_mem_scanIter {C : Cell → List WangTile} {k : Nat} {c : Cell}
    {t : WangTile} (h : t ∈ scanIter e S C k c) (hn : S (neighbor c e)) :
    ∃ u ∈ scanIter e S C k (neighbor c e), u.color e.opposite = t.color e := by
  cases k with
  | zero => simp [scanIter] at h
  | succ k =>
    rw [scanIter] at h
    obtain ⟨-, -, hQ⟩ := mem_scanRound.mp h
    obtain ⟨u, hu, hcol⟩ := hQ hn
    exact ⟨u, scanIter_mono C k _ u hu, hcol⟩

/-- In a tiling, the tile of every cell is a candidate of the cell for the determined
colors. -/
theorem tile_mem_rowTiles {tile : Cell → WangTile} (ht : IsWangTiling T S frame tile)
    {V : Cell → Option Nat} (hV : ∀ c, S c → V c = some ((tile c).color d)) {c : Cell}
    (hc : S c) : tile c ∈ rowTiles T d S frame V c := by
  refine mem_rowTiles.mpr ⟨tile_mem_localTiles ht hc, hV c hc, fun hn => ?_⟩
  rw [hV _ hn, ((ht c hc).2 d.opposite).1 hn, opposite_opposite]

/-- In a tiling, the tile of a cell of rank less than `k` survives `k` rounds of the scan. -/
theorem tile_mem_scanIter {tile : Cell → WangTile} (ht : IsWangTiling T S frame tile)
    {C : Cell → List WangTile} (hC : ∀ c, S c → tile c ∈ C c) (rank : Cell → Nat)
    (hr : ∀ c, S c → S (neighbor c e) → rank (neighbor c e) < rank c) :
    ∀ (k : Nat) (c : Cell), S c → rank c < k → tile c ∈ scanIter e S C k c := by
  intro k
  induction k with
  | zero => intro c _ h; omega
  | succ k ih =>
    intro c hc hk
    rw [scanIter]
    refine mem_scanRound.mpr ⟨hc, hC c hc, fun hn => ?_⟩
    exact ⟨tile (neighbor c e), ih _ hn (by have := hr c hc hn; omega),
      (((ht c hc).2 e).1 hn).symm⟩

theorem side_cases {d e : Side} (hadj : SidesAdj d e) (s : Side) :
    s = d ∨ s = d.opposite ∨ s = e ∨ s = e.opposite := by
  cases d <;> cases e <;> cases s <;> first | exact absurd hadj (by decide) | decide

/-- **From surviving candidates to a tiling.** Let `e` be adjacent to `d`, let `V` be any
colors on the sides `d`, and let `rank` be a bounded function that decreases when passing from
a cell of the set to its neighbor in the set on the side opposite to `e`. If every cell of the
set has a candidate that survives `N` rounds of the scan, the framed set has a tiling. -/
theorem exists_tiling_of_scanIter (hadj : SidesAdj d e) (V : Cell → Option Nat)
    (rank : Cell → Nat)
    (hr : ∀ c, S c → S (neighbor c e.opposite) → rank (neighbor c e.opposite) < rank c)
    {M : Nat} (hM : ∀ c, S c → rank c < M)
    {N : Nat} (h : ∀ c, S c → scanIter e S (rowTiles T d S frame V) N c ≠ []) :
    ∃ tile, IsWangTiling T S frame tile := by
  -- choose the tiles backward along the direction of the scan, by induction on the rank
  have key : ∀ n, ∃ tile : Cell → WangTile, ∀ c, S c → rank c < n →
      tile c ∈ scanIter e S (rowTiles T d S frame V) N c ∧
      (S (neighbor c e.opposite) →
        (tile c).color e.opposite = (tile (neighbor c e.opposite)).color e) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => default, fun c _ hlt => by omega⟩
    | succ n ih =>
      obtain ⟨tile, htile⟩ := ih
      have hex : ∀ c, ∃ u : WangTile, S c → rank c = n →
          u ∈ scanIter e S (rowTiles T d S frame V) N c ∧
          (S (neighbor c e.opposite) →
            u.color e.opposite = (tile (neighbor c e.opposite)).color e) := by
        intro c
        by_cases hc : S c ∧ rank c = n
        · obtain ⟨hc, hrk⟩ := hc
          by_cases hn : S (neighbor c e.opposite)
          · have hlt := hr c hc hn
            obtain ⟨hmem, -⟩ := htile _ hn (by omega)
            have hback : S (neighbor (neighbor c e.opposite) e) := by
              rw [neighbor_opposite_neighbor]; exact hc
            obtain ⟨u, hu, hcol⟩ := exists_pred_of_mem_scanIter hmem hback
            rw [neighbor_opposite_neighbor] at hu
            exact ⟨u, fun _ _ => ⟨hu, fun _ => hcol⟩⟩
          · obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ (h c hc)
            exact ⟨u, fun _ _ => ⟨hu, fun h' => absurd h' hn⟩⟩
        · exact ⟨default, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
      obtain ⟨f, hf⟩ := Classical.axiomOfChoice hex
      refine ⟨fun c => if rank c = n then f c else tile c, fun c hc hlt => ?_⟩
      dsimp only
      by_cases hrk : rank c = n
      · obtain ⟨h1, h2⟩ := hf c hc hrk
        rw [ite_eq_left hrk]
        refine ⟨h1, fun hn => ?_⟩
        have hlt' := hr c hc hn
        rw [ite_eq_right (by omega : ¬ rank (neighbor c e.opposite) = n)]
        exact h2 hn
      · obtain ⟨h1, h2⟩ := htile c hc (by omega)
        rw [ite_eq_right hrk]
        refine ⟨h1, fun hn => ?_⟩
        have hlt' := hr c hc hn
        rw [ite_eq_right (by omega : ¬ rank (neighbor c e.opposite) = n)]
        exact h2 hn
  obtain ⟨tile, htile'⟩ := key M
  have htile : ∀ c, S c →
      tile c ∈ scanIter e S (rowTiles T d S frame V) N c ∧
      (S (neighbor c e.opposite) →
        (tile c).color e.opposite = (tile (neighbor c e.opposite)).color e) :=
    fun c hc => htile' c hc (hM c hc)
  refine ⟨tile, fun c hc => ?_⟩
  obtain ⟨hQ, hnext⟩ := htile c hc
  obtain ⟨hloc, hVc, hVn⟩ := mem_rowTiles.mp (mem_scanIter_sub hQ).2
  obtain ⟨hT, hside⟩ := mem_localTiles.mp hloc
  refine ⟨hT, fun s => ⟨fun hn => ?_, (hside s).2⟩⟩
  rcases side_cases hadj s with rfl | rfl | rfl | rfl
  · -- the side `d`
    obtain ⟨hQ', -⟩ := htile _ hn
    obtain ⟨-, -, hVn'⟩ := mem_rowTiles.mp (mem_scanIter_sub hQ').2
    have hback : S (neighbor (neighbor c s) s.opposite) := by
      rw [neighbor_neighbor_opposite]; exact hc
    have := hVn' hback
    rw [neighbor_neighbor_opposite, hVc] at this
    exact Option.some.inj this
  · -- the side opposite to `d`
    obtain ⟨hQ', -⟩ := htile _ hn
    obtain ⟨-, hVc', -⟩ := mem_rowTiles.mp (mem_scanIter_sub hQ').2
    have := hVn hn
    rw [hVc'] at this
    rw [opposite_opposite]
    exact (Option.some.inj this).symm
  · -- the side `e`
    obtain ⟨-, hnext'⟩ := htile _ hn
    have hback : S (neighbor (neighbor c s) s.opposite) := by
      rw [neighbor_neighbor_opposite]; exact hc
    have := hnext' hback
    rw [neighbor_neighbor_opposite] at this
    exact this.symm
  · -- the side opposite to `e`
    rw [opposite_opposite]
    exact hnext hn

/-- **Correctness of the algorithm for a functional side.** Let the side `d` be functional
for `T`, let `e` be adjacent to `d`, and let every side `s` have a rank function that is less
than `N` on the set and that decreases when passing from a cell of the set to its neighbor in
the set on the side `s`. Then the framed set has a tiling exactly if every cell has a candidate
that survives `N` rounds of the scan, for the colors that are determined after `N` rounds. -/
theorem exists_tiling_iff_scanIter (hadj : SidesAdj d e) (hfun : Functional T d)
    (rank : Side → Cell → Nat)
    (hr : ∀ s c, S c → S (neighbor c s) → rank s (neighbor c s) < rank s c)
    {N : Nat} (hN : ∀ s c, S c → rank s c < N) :
    (∃ tile, IsWangTiling T S frame tile) ↔
      ∀ c, S c → scanIter e S (rowTiles T d S frame (colorIter T d S frame N)) N c ≠ [] := by
  constructor
  · rintro ⟨tile, ht⟩ c hc
    have hV : ∀ c, S c → colorIter T d S frame N c = some ((tile c).color d) :=
      fun c hc => colorIter_complete hfun ht (rank d) (hr d) N c hc (hN d c hc)
    have hmem := tile_mem_scanIter (C := rowTiles T d S frame (colorIter T d S frame N)) ht
      (fun c hc => tile_mem_rowTiles ht hV hc) (rank e) (hr e) N c hc (hN e c hc)
    exact List.ne_nil_of_mem hmem
  · intro h
    exact exists_tiling_of_scanIter hadj _ (rank e.opposite) (hr e.opposite) (hN e.opposite) h

/-- The candidates of a cell are among the tiles of `T`. -/
theorem length_rowTiles_le (V : Cell → Option Nat) (c : Cell) :
    (rowTiles T d S frame V c).length ≤ T.length := by
  unfold rowTiles localTiles
  exact Nat.le_trans (List.length_filter_le _ _) (List.length_filter_le _ _)

/-- The surviving candidates of a cell are among its candidates. -/
theorem length_scanRound_le (C Q : Cell → List WangTile) (c : Cell) :
    (scanRound e S C Q c).length ≤ (C c).length := by
  unfold scanRound
  split
  · exact List.length_filter_le _ _
  · exact Nat.zero_le _

end Rounds

/-! ## Sets of cells given by a list -/

section Lists

variable (T : List WangTile) (d e : Side) (cells : List Cell) (frame : Cell → Side → Nat)

/-- The table of the colors on the sides `d` that are determined after `k` rounds, for the
cells of a list. -/
def colorTable : Nat → List (Cell × Nat)
  | 0 => []
  | k + 1 => tabulate cells (colorRound T d (fun c => c ∈ cells) frame (tableFun (colorTable k)))

/-- The lists that a table stores; a cell without an entry has the empty list. -/
def tableLists {α : Type} (tbl : List (Cell × List α)) (c : Cell) : List α :=
  (tableFun tbl c).getD []

/-- The table of one round of the scan, computed from the surviving candidates `Q` of the
previous round. -/
def scanStep (C Q : Cell → List WangTile) : List (Cell × List WangTile) :=
  tabulate cells fun c => some (scanRound e (fun c => c ∈ cells) C Q c)

/-- The table of the surviving candidates after `k` rounds of the scan, for the cells of a
list. -/
def scanTable (C : Cell → List WangTile) : Nat → List (Cell × List WangTile)
  | 0 => []
  | k + 1 => scanStep e cells C (tableLists (scanTable C k))

/-- Every cell of the list has a nonempty list. -/
def allNonempty (Q : Cell → List WangTile) : Bool := cells.all fun c => !(Q c).isEmpty

/-- The decision procedure for a functional side `d` and an adjacent side `e`, for the cells of
a list: determine the colors on the sides `d` in as many rounds as there are cells, scan in as
many rounds, and test whether every cell has a surviving candidate. -/
def functionalDecide : Bool :=
  allNonempty cells (tableLists (scanTable e cells
    (rowTiles T d (fun c => c ∈ cells) frame (tableFun (colorTable T d cells frame cells.length)))
    cells.length))

/-- The table after `k` rounds stores the colors that are determined after `k` rounds. -/
theorem tableFun_colorTable (k : Nat) :
    tableFun (colorTable T d cells frame k) = colorIter T d (fun c => c ∈ cells) frame k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext c
    rw [colorTable, tableFun_tabulate, ih, colorIter]
    by_cases hc : c ∈ cells
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
      unfold colorRound
      rw [ite_eq_right hc]

/-- The table after `k` rounds of the scan stores the surviving candidates. -/
theorem tableLists_scanTable (C : Cell → List WangTile) (k : Nat) :
    tableLists (scanTable e cells C k) = scanIter e (fun c => c ∈ cells) C k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext c
    rw [scanTable, ih, scanIter]
    unfold tableLists scanStep
    rw [tableFun_tabulate]
    by_cases hc : c ∈ cells
    · rw [ite_eq_left hc]; rfl
    · rw [ite_eq_right hc]
      unfold scanRound
      rw [ite_eq_right hc]; rfl

/-- Every table of colors has at most one entry per cell. -/
theorem length_colorTable_le (k : Nat) : (colorTable T d cells frame k).length ≤ cells.length := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k => exact length_tabulate_le _ _

/-- Every table of the scan has at most one entry per cell. -/
theorem length_scanTable_le (C : Cell → List WangTile) (k : Nat) :
    (scanTable e cells C k).length ≤ cells.length := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k => exact length_tabulate_le _ _

/-- **The algorithm for a functional side decides the tiling problem.** If the side `d` is
functional for `T` and `e` is adjacent to `d`, the procedure returns `true` exactly if the
framed set of the cells of the list has a tiling by `T`. Each of the two phases uses as many
rounds as there are cells. -/
theorem functionalDecide_iff (hadj : SidesAdj d e) (hfun : Functional T d) :
    functionalDecide T d e cells frame = true ↔
      ∃ tile, IsWangTiling T (fun c => c ∈ cells) frame tile := by
  unfold functionalDecide allNonempty
  rw [tableFun_colorTable, tableLists_scanTable, List.all_eq_true]
  refine Iff.trans ?_ (exists_tiling_iff_scanIter hadj hfun (fun s => rankIn (sideCoord s) cells)
    ?_ (fun s c hc => rankIn_lt_length hc)).symm
  · constructor
    · intro h c hc
      have := h c hc
      rw [Bool.not_eq_true', List.isEmpty_eq_false_iff] at this
      exact this
    · intro h c hc
      rw [Bool.not_eq_true', List.isEmpty_eq_false_iff]
      exact h c hc
  · intro s c _ hn
    apply rankIn_lt_of_lt hn
    rw [sideCoord_neighbor]
    omega

/-- For a set of tiles with a functional side, the algorithm for this side decides the tiling
problem of every framed set given by a list of cells. -/
theorem exists_functionalDecide (h : HasFunctionalSide T) :
    ∃ d e, ∀ (cells : List Cell) (frame : Cell → Side → Nat),
      functionalDecide T d e cells frame = true ↔
        ∃ tile, IsWangTiling T (fun c => c ∈ cells) frame tile := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, nextSide d, fun cells frame =>
    functionalDecide_iff T d (nextSide d) cells frame (sidesAdj_nextSide d) hd⟩

/-- The decision procedure for a set of tiles that all have the same color on the side `d`:
the side opposite to `d` is functional. -/
def constantSideDecide : Bool :=
  functionalDecide T d.opposite (nextSide d.opposite) cells frame

/-- **One color on a side.** If all tiles of a finite set `T` of Wang tiles have the same color
on the side `d`, the procedure returns `true` exactly if the framed set of the cells of the
list has a tiling by `T`. -/
theorem constantSideDecide_iff {k : Nat} (h : ∀ t ∈ T, t.color d = k) :
    constantSideDecide T d cells frame = true ↔
      ∃ tile, IsWangTiling T (fun c => c ∈ cells) frame tile :=
  functionalDecide_iff T d.opposite (nextSide d.opposite) cells frame (sidesAdj_nextSide _)
    (functional_of_constant h)

end Lists

end Tiling.Wang4
