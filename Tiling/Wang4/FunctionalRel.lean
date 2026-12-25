module

public import Tiling.Wang4.Functional
import Lean.Elab.Tactic.Omega

/-!
# The algorithm for a functional side, as least fixed points

The algorithm for a functional side `d` with an adjacent side `e`, written with two inductive
relations instead of rounds. These are the least sets of facts that are closed under the rules
of the algorithm, and they are computed by a monotone fixed point in polynomial time.

* `IsLocal T S frame c t`: the tile `t` of `T` has the colors of the frame on the boundary
  edges of `c` and, on every other side `s`, a color that some tile shows on the opposite side.
  The tile of a tiling is local (`isLocal_of_tiling`), and two local tiles of a cell are rivals
  (`rivals_of_isLocal`).
* `ColR c a`: the color `a` on the side `d` of the cell `c` is derived from the frame (if the
  neighbor on the side `d` is outside the set) or from a local tile of the neighbor whose color
  on the side `d` is derived. If `d` is functional, every cell has at most one derived color
  (`colR_unique`), and in a tiling the color of the tile is derived (`colR_of_tiling`).
* `SurvR e c t`: the candidate `t` of the cell `c` (a local tile with the derived colors on the
  sides `d` and opposite to `d`, `IsCand`) survives: the cell has no neighbor on the side `e`,
  or a surviving candidate of this neighbor matches `t`.

**Correctness** (`exists_tiling_iff_survR`): if `d` is functional, `e` is adjacent to `d`, and
the cells have bounded rank functions that decrease toward each side, the framed set has a
tiling exactly if every cell has a surviving candidate. A tiling is built from the survivors
backward along the direction of the scan (`exists_tiling_of_survR`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling

/-- The tile `t` is a local tile of the cell `c`: it belongs to `T`, it has the colors of the
frame on the boundary edges of `c`, and on every side with a neighbor in the set it has a
color that some tile of `T` shows on the opposite side. -/
def IsLocal (T : List WangTile) (S : Cell → Prop) (frame : Cell → Side → Nat) (c : Cell)
    (t : WangTile) : Prop :=
  t ∈ T ∧ ∀ s, (S (neighbor c s) → Shows T s.opposite (t.color s)) ∧
    (¬ S (neighbor c s) → t.color s = frame c s)

/-- The tile of a tiling on a cell is a local tile. -/
theorem isLocal_of_tiling {T : List WangTile} {S : Cell → Prop} {frame : Cell → Side → Nat}
    {tile : Cell → WangTile} (ht : IsWangTiling T S frame tile) {c : Cell} (hc : S c) :
    IsLocal T S frame c (tile c) := by
  obtain ⟨hmem, hsides⟩ := ht c hc
  refine ⟨hmem, fun s => ⟨fun hn => ?_, (hsides s).2⟩⟩
  exact ⟨tile (neighbor c s), (ht _ hn).1, ((hsides s).1 hn).symm⟩

/-- Two local tiles of a cell are rivals. -/
theorem rivals_of_isLocal {T : List WangTile} {S : Cell → Prop} {frame : Cell → Side → Nat}
    {c : Cell} {t u : WangTile} (ht : IsLocal T S frame c t) (hu : IsLocal T S frame c u) :
    Rivals T t u := by
  intro s hne
  by_cases hn : S (neighbor c s)
  · exact ⟨(ht.2 s).1 hn, (hu.2 s).1 hn⟩
  · exact absurd (((ht.2 s).2 hn).trans ((hu.2 s).2 hn).symm) hne

section Rel

variable (T : List WangTile) (d : Side) (S : Cell → Prop) (frame : Cell → Side → Nat)

/-- The derived colors on the sides `d`: a cell whose neighbor on the side `d` is outside the
set has the color of the frame, and a cell whose neighbor has the derived color `t.color d`
for a local tile `t` of the neighbor has the color of `t` on the opposite side. -/
inductive ColR : Cell → Nat → Prop
  | border {c : Cell} (hc : S c) (hn : ¬ S (neighbor c d)) : ColR c (frame c d)
  | step {c : Cell} {t : WangTile} (hc : S c) (hn : S (neighbor c d))
      (ha : ColR (neighbor c d) (t.color d)) (ht : IsLocal T S frame (neighbor c d) t) :
      ColR c (t.color d.opposite)

/-- The candidates of a cell: the local tiles with the derived color on the side `d` and, if
the cell has a neighbor on the opposite side, the derived color of this neighbor on the
opposite side. -/
def IsCand (c : Cell) (t : WangTile) : Prop :=
  S c ∧ IsLocal T S frame c t ∧ ColR T d S frame c (t.color d) ∧
    (S (neighbor c d.opposite) → ColR T d S frame (neighbor c d.opposite) (t.color d.opposite))

/-- The surviving candidates of the scan in the direction away from the side `e`. -/
inductive SurvR (e : Side) : Cell → WangTile → Prop
  | first {c : Cell} {t : WangTile} (h : IsCand T d S frame c t) (hn : ¬ S (neighbor c e)) :
      SurvR e c t
  | next {c : Cell} {t u : WangTile} (h : IsCand T d S frame c t) (hn : S (neighbor c e))
      (hu : SurvR e (neighbor c e) u) (hm : u.color e.opposite = t.color e) : SurvR e c t

end Rel

section Facts

variable {T : List WangTile} {d e : Side} {S : Cell → Prop} {frame : Cell → Side → Nat}

theorem colR_mem {c : Cell} {a : Nat} (h : ColR T d S frame c a) : S c := by
  cases h with
  | border hc _ => exact hc
  | step hc _ _ _ => exact hc

/-- **The derived color is unique** if the side `d` is functional. -/
theorem colR_unique (hfun : Functional T d) {c : Cell} {a : Nat} (h : ColR T d S frame c a) :
    ∀ {b : Nat}, ColR T d S frame c b → a = b := by
  induction h with
  | border hc hn =>
    intro b hb
    cases hb with
    | border => rfl
    | step _ hn' => exact absurd hn' hn
  | step hc hn ha ht ih =>
    intro b hb
    cases hb with
    | border _ hn' => exact absurd hn hn'
    | step _ _ ha' ht' =>
      exact hfun _ ht.1 _ ht'.1 (rivals_of_isLocal ht ht') (ih ha')

theorem survR_isCand {c : Cell} {t : WangTile} (h : SurvR T d S frame e c t) :
    IsCand T d S frame c t := by
  cases h with
  | first h _ => exact h
  | next h _ _ _ => exact h

/-- A surviving candidate of a cell with a neighbor on the side `e` matches a surviving
candidate of this neighbor. -/
theorem survR_prev {c : Cell} {t : WangTile} (h : SurvR T d S frame e c t)
    (hn : S (neighbor c e)) :
    ∃ u, SurvR T d S frame e (neighbor c e) u ∧ u.color e.opposite = t.color e := by
  cases h with
  | first _ hn' => exact absurd hn hn'
  | next _ _ hu hm => exact ⟨_, hu, hm⟩

/-- In a tiling, the color of every tile on the side `d` is derived. -/
theorem colR_of_tiling {tile : Cell → WangTile} (ht : IsWangTiling T S frame tile)
    (rank : Cell → Nat) (hr : ∀ c, S c → S (neighbor c d) → rank (neighbor c d) < rank c) :
    ∀ c, S c → ColR T d S frame c ((tile c).color d) := by
  have key : ∀ k c, S c → rank c < k → ColR T d S frame c ((tile c).color d) := by
    intro k
    induction k with
    | zero => intro c _ h; omega
    | succ k ih =>
      intro c hc hk
      obtain ⟨-, hsides⟩ := ht c hc
      by_cases hn : S (neighbor c d)
      · have := ColR.step (t := tile (neighbor c d)) hc hn
          (ih _ hn (by have := hr c hc hn; omega)) (isLocal_of_tiling ht hn)
        rwa [← (hsides d).1 hn] at this
      · rw [(hsides d).2 hn]
        exact ColR.border hc hn
  exact fun c hc => key _ c hc (Nat.lt_succ_self _)

/-- In a tiling, the tile of every cell is a candidate. -/
theorem isCand_of_tiling {tile : Cell → WangTile} (ht : IsWangTiling T S frame tile)
    (rank : Cell → Nat) (hr : ∀ c, S c → S (neighbor c d) → rank (neighbor c d) < rank c)
    {c : Cell} (hc : S c) : IsCand T d S frame c (tile c) := by
  refine ⟨hc, isLocal_of_tiling ht hc, colR_of_tiling ht rank hr c hc, fun hn => ?_⟩
  have h1 := colR_of_tiling ht rank hr _ hn
  have h2 := ((ht c hc).2 d.opposite).1 hn
  rw [opposite_opposite] at h2
  rw [h2]
  exact h1

/-- In a tiling, the tile of every cell survives. -/
theorem survR_of_tiling {tile : Cell → WangTile} (ht : IsWangTiling T S frame tile)
    (rank : Side → Cell → Nat)
    (hr : ∀ s c, S c → S (neighbor c s) → rank s (neighbor c s) < rank s c) :
    ∀ c, S c → SurvR T d S frame e c (tile c) := by
  have key : ∀ k c, S c → rank e c < k → SurvR T d S frame e c (tile c) := by
    intro k
    induction k with
    | zero => intro c _ h; omega
    | succ k ih =>
      intro c hc hk
      have hcand := isCand_of_tiling ht (rank d) (hr d) hc
      by_cases hn : S (neighbor c e)
      · exact SurvR.next hcand hn (ih _ hn (by have := hr e c hc hn; omega))
          (((ht c hc).2 e).1 hn).symm
      · exact SurvR.first hcand hn
  exact fun c hc => key _ c hc (Nat.lt_succ_self _)

/-- **From survivors to a tiling.** Let `d` be functional, let `e` be adjacent to `d`, and let
`rank` be a bounded function that decreases when passing from a cell of the set to its
neighbor in the set on the side opposite to `e`. If every cell of the set has a surviving
candidate, the framed set has a tiling: the tiles are chosen backward along the direction of
the scan. -/
theorem exists_tiling_of_survR (hadj : SidesAdj d e) (hfun : Functional T d)
    (rank : Cell → Nat)
    (hr : ∀ c, S c → S (neighbor c e.opposite) → rank (neighbor c e.opposite) < rank c)
    {M : Nat} (hM : ∀ c, S c → rank c < M) (h : ∀ c, S c → ∃ t, SurvR T d S frame e c t) :
    ∃ tile, IsWangTiling T S frame tile := by
  have key : ∀ n, ∃ tile : Cell → WangTile, ∀ c, S c → rank c < n →
      SurvR T d S frame e c (tile c) ∧
      (S (neighbor c e.opposite) →
        (tile c).color e.opposite = (tile (neighbor c e.opposite)).color e) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => default, fun c _ hlt => by omega⟩
    | succ n ih =>
      obtain ⟨tile, htile⟩ := ih
      have hex : ∀ c, ∃ u : WangTile, S c → rank c = n →
          SurvR T d S frame e c u ∧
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
            obtain ⟨u, hu, hcol⟩ := survR_prev hmem hback
            rw [neighbor_opposite_neighbor] at hu
            exact ⟨u, fun _ _ => ⟨hu, fun _ => hcol⟩⟩
          · obtain ⟨u, hu⟩ := h c hc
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
  have htile : ∀ c, S c → SurvR T d S frame e c (tile c) ∧
      (S (neighbor c e.opposite) →
        (tile c).color e.opposite = (tile (neighbor c e.opposite)).color e) :=
    fun c hc => htile' c hc (hM c hc)
  refine ⟨tile, fun c hc => ?_⟩
  obtain ⟨hQ, hnext⟩ := htile c hc
  obtain ⟨-, ⟨hT, hside⟩, hcol, hcol'⟩ := survR_isCand hQ
  refine ⟨hT, fun s => ⟨fun hn => ?_, (hside s).2⟩⟩
  rcases side_cases hadj s with rfl | rfl | rfl | rfl
  · -- the side `d`
    obtain ⟨-, -, -, hcol₂⟩ := survR_isCand (htile _ hn).1
    have hback : S (neighbor (neighbor c s) s.opposite) := by
      rw [neighbor_neighbor_opposite]; exact hc
    have := hcol₂ hback
    rw [neighbor_neighbor_opposite] at this
    exact colR_unique hfun hcol this
  · -- the side opposite to `d`
    obtain ⟨-, -, hcol₂, -⟩ := survR_isCand (htile _ hn).1
    rw [opposite_opposite]
    exact colR_unique hfun (hcol' hn) hcol₂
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

/-- **Correctness of the algorithm for a functional side, as least fixed points.** Let the
side `d` be functional for `T`, let `e` be adjacent to `d`, and let every side `s` have a rank
function that is less than `M` on the set and decreases when passing from a cell of the set to
its neighbor in the set on the side `s`. Then the framed set has a tiling exactly if every cell
of the set has a surviving candidate. -/
theorem exists_tiling_iff_survR (hadj : SidesAdj d e) (hfun : Functional T d)
    (rank : Side → Cell → Nat)
    (hr : ∀ s c, S c → S (neighbor c s) → rank s (neighbor c s) < rank s c)
    {M : Nat} (hM : ∀ s c, S c → rank s c < M) :
    (∃ tile, IsWangTiling T S frame tile) ↔ ∀ c, S c → ∃ t, SurvR T d S frame e c t := by
  constructor
  · rintro ⟨tile, ht⟩ c hc
    exact ⟨tile c, survR_of_tiling ht rank hr c hc⟩
  · exact exists_tiling_of_survR hadj hfun (rank e.opposite) (hr e.opposite) (hM e.opposite)

end Facts

end Tiling.Wang4
