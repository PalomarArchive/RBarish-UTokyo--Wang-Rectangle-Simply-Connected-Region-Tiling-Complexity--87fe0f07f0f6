module

public import Tiling.Wang.Defs
public import Tiling.Grid.Cert
import Lean.Elab.Tactic.Omega

/-!
# Certificates of tilings by Wang tiles

A tiling of a framed set inside a box is described cell by cell: every cell of the set names
the index of its tile. The framed set has a tiling if and only if such a description satisfies
a local condition at every side of every cell: toward a neighbor in the set the two tiles
agree, and on a boundary edge the word marks exactly the color of the tile.
-/

@[expose] public section

namespace Tiling

/-- The cell next to `(x, y)` on the side `d`, in natural coordinates. -/
def nbrN (x y : Nat) : Side → Nat × Nat
  | .north => (x, y - 1)
  | .east => (x + 1, y)
  | .south => (x, y + 1)
  | .west => (x - 1, y)

theorem neighbor_natCast (x y : Nat) (hx : 1 ≤ x) (hy : 1 ≤ y) (d : Side) :
    neighbor ((x : Int), (y : Int)) d =
      ((((nbrN x y d).1 : Nat) : Int), (((nbrN x y d).2 : Nat) : Int)) := by
  cases d <;> simp only [neighbor, nbrN] <;> (apply Prod.ext <;> dsimp only <;> omega)

/-- The local condition of a certificate of a tiling by Wang tiles at the side `d` of the cell
`(x, y)`: the cell names a tile of the list; if the neighbor on this side belongs to the set,
it names a tile with the same color on the common side; otherwise the marked colors of this
side are exactly the color of the tile. -/
def WangSideOK (T : List WangTile) (inS : Nat → Nat → Bool)
    (mark : Nat → Nat → Side → Nat → Prop) (ti : Nat → Nat → Nat) (x y : Nat) (d : Side) :
    Prop :=
  ∃ t, T[ti x y]? = some t ∧
    (inS (nbrN x y d).1 (nbrN x y d).2 = true →
      ∃ t', T[ti (nbrN x y d).1 (nbrN x y d).2]? = some t' ∧
        t.color d = t'.color d.opposite) ∧
    (¬ inS (nbrN x y d).1 (nbrN x y d).2 = true → ∀ c, mark x y d c ↔ c = t.color d)

section cert

variable (T : List WangTile) (u : List Bool) (S : Cell → Prop) (N : Nat)
  (inS : Nat → Nat → Bool)
  (hS : ∀ x y : Nat, S ((x : Int), (y : Int)) ↔ inS x y = true)
  (hin : ∀ c, S c → 1 ≤ c.1 ∧ c.1 < N ∧ 1 ≤ c.2 ∧ c.2 < N)
include hS hin

/-- A framed set with a certificate has a tiling. -/
theorem wangTiling_of_cert (ti : Nat → Nat → Nat)
    (H : ∀ x y, x ≤ N → y ≤ N → inS x y = true → ∀ d,
      WangSideOK T inS (fun x y d c => wordMarks u ((x : Int), (y : Int)) d c) ti x y d) :
    ∃ frame, IsFrameOf u S frame ∧ ∃ tile, IsWangTiling T S frame tile := by
  let tile : Cell → WangTile := fun c => (T[ti c.1.toNat c.2.toNat]?).getD ⟨0, 0, 0, 0⟩
  have htile : ∀ (x y : Nat) (t : WangTile), T[ti x y]? = some t →
      tile ((x : Int), (y : Int)) = t := by
    intro x y t ht
    simp only [tile, Int.toNat_natCast, ht, Option.getD_some]
  -- the facts at a cell of the set, in natural coordinates
  have key : ∀ c, S c → ∃ x y : Nat, c = ((x : Int), (y : Int)) ∧ 1 ≤ x ∧ 1 ≤ y ∧
      inS x y = true ∧ ∀ d, WangSideOK T inS
        (fun x y d c => wordMarks u ((x : Int), (y : Int)) d c) ti x y d := by
    rintro ⟨cx, cy⟩ hc
    have hb := hin _ hc
    dsimp only at hb
    obtain ⟨x, rfl⟩ : ∃ x : Nat, cx = (x : Int) := ⟨cx.toNat, by omega⟩
    obtain ⟨y, rfl⟩ : ∃ y : Nat, cy = (y : Int) := ⟨cy.toNat, by omega⟩
    have hxy : inS x y = true := (hS x y).mp hc
    exact ⟨x, y, rfl, by omega, by omega, hxy, H x y (by omega) (by omega) hxy⟩
  refine ⟨fun c d => (tile c).color d, ?_, tile, ?_⟩
  · intro c d hc hn k
    obtain ⟨x, y, rfl, hx, hy, hxy, hall⟩ := key c hc
    obtain ⟨t, ht, _, hmark⟩ := hall d
    rw [neighbor_natCast x y hx hy d] at hn
    show wordMarks u ((x : Int), (y : Int)) d k ↔ k = (tile ((x : Int), (y : Int))).color d
    rw [htile x y t ht]
    exact hmark (fun h' => hn ((hS _ _).mpr h')) k
  · intro c hc
    obtain ⟨x, y, rfl, hx, hy, hxy, hall⟩ := key c hc
    obtain ⟨t0, ht0, _, _⟩ := hall .north
    refine ⟨by rw [htile x y t0 ht0]; exact List.mem_of_getElem? ht0, fun d => ⟨fun hn => ?_, fun _ => rfl⟩⟩
    obtain ⟨t, ht, hagree, _⟩ := hall d
    rw [neighbor_natCast x y hx hy d] at hn ⊢
    obtain ⟨t', ht', hcol⟩ := hagree ((hS _ _).mp hn)
    rw [htile x y t ht, htile _ _ t' ht']
    exact hcol

/-- A tiling of a framed set gives a certificate, with indices at most the length of the
list. -/
theorem exists_wangCert (frame : Cell → Side → Nat) (hframe : IsFrameOf u S frame)
    (tile : Cell → WangTile) (htile : IsWangTiling T S frame tile) :
    ∃ ti : Nat → Nat → Nat, (∀ x y, ti x y ≤ T.length) ∧
      ∀ x y, x ≤ N → y ≤ N → inS x y = true → ∀ d,
        WangSideOK T inS (fun x y d c => wordMarks u ((x : Int), (y : Int)) d c) ti x y d := by
  have hex : ∀ p : Nat × Nat, ∃ i, i ≤ T.length ∧
      (inS p.1 p.2 = true → T[i]? = some (tile ((p.1 : Int), (p.2 : Int)))) := by
    rintro ⟨x, y⟩
    dsimp only
    by_cases hxy : inS x y = true
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (htile _ ((hS x y).mpr hxy)).1
      obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hi
      exact ⟨i, by omega, fun _ => hi⟩
    · exact ⟨0, by omega, fun h' => absurd h' hxy⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice hex
  refine ⟨fun x y => g (x, y), fun x y => (hg (x, y)).1, ?_⟩
  intro x y _ _ hxy d
  have hc : S ((x : Int), (y : Int)) := (hS x y).mpr hxy
  have hb := hin _ hc
  dsimp only at hb
  have hnbr := neighbor_natCast x y (by omega) (by omega) d
  refine ⟨tile ((x : Int), (y : Int)), (hg (x, y)).2 hxy, fun hn => ?_, fun hn c => ?_⟩
  · have hSn : S (neighbor ((x : Int), (y : Int)) d) := by
      rw [hnbr]; exact (hS _ _).mpr hn
    refine ⟨tile (((nbrN x y d).1 : Int), ((nbrN x y d).2 : Int)), (hg _).2 hn, ?_⟩
    have := ((htile _ hc).2 d).1 hSn
    rw [hnbr] at this
    exact this
  · have hSn : ¬ S (neighbor ((x : Int), (y : Int)) d) := by
      rw [hnbr]; exact fun h' => hn ((hS _ _).mp h')
    rw [((htile _ hc).2 d).2 hSn]
    exact hframe _ d hc hSn c

end cert

end Tiling
