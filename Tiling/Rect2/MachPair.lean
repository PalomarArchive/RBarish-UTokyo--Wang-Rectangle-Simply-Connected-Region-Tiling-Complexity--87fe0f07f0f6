module

public import Tiling.Rect2.MachBricks
public import Tiling.Rect2.TwoDecide
import Lean.Elab.Tactic.Omega

/-!
# At most two rectangles in polynomial time, given the bar case and the general case

The decision of the tiling language for at most two rectangles follows the cases of the
procedure `twoDecide`, each with a polynomial-time machine under the promise `ComplConn`:

* sizes with a side of length zero place no cells and are dropped;
* no rectangle: only the empty set has a tiling;
* one rectangle (or twice the same): the machine of anchors (`inP_tileLang_one`);
* two rectangles: the reduction by bricks (`PromiseP.of_classes`) to coprime widths and coprime
  heights, where
  * a unit square tiles every finite set;
  * two rectangles of height one, or of width one: `inP_tileLang_rows`, `inP_tileLang_columns`;
  * a bar `m × 1` (`m ≥ 2`) and a rectangle `r × s` (`s ≥ 2`): the statement `BarInP`, also
    after exchanging the two rectangles or the two coordinates;
  * all four sides at least two: the statement `GenInP`.

`rectTiling_inP_of_length_le_two_of_gen_bar`: given `GenInP` and `BarInP`, the tiling problem
for every list of at most two rectangles is in P.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity

/-- **The bar case in polynomial time.** For the bar `m × 1` and the rectangle `r × s` with
`m, s ≥ 2`, `r ≥ 1` and `gcd(m, r) = 1`, the tiling language is decided in polynomial time under
the promise that the complement of the set of cells is connected. -/
def BarInP : Prop :=
  ∀ m r s : Nat, 2 ≤ m → 2 ≤ s → 1 ≤ r → Nat.Coprime m r →
    PromiseP ComplConn (TileLang (barSizes m r s))

theorem tileLang_pair_swap (a b : Nat × Nat) (u : Word) :
    TileLang [a, b] u ↔ TileLang [b, a] u := tileable_pair_swap

/-- **Two rectangles with coprime widths and coprime heights.** -/
theorem promiseP_pair (hgen : GenInP) (hbar : BarInP) {m n r s : Nat} (hm : 0 < m) (hn : 0 < n)
    (hr : 0 < r) (hs : 0 < s) (hmr : Nat.Coprime m r) (hns : Nat.Coprime n s) :
    PromiseP ComplConn (TileLang [(m, n), (r, s)]) := by
  by_cases h1 : (m = 1 ∧ n = 1) ∨ (r = 1 ∧ s = 1)
  · apply (PromiseP.of_inP inP_true).congr
    intro u _
    refine ⟨fun _ => tileable_of_unit_mem ?_ _ (isFinite_wordCells u), fun _ => trivial⟩
    rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; exact List.mem_cons_self
    · rw [e1, e2]; exact List.mem_cons_of_mem _ List.mem_cons_self
  by_cases h2 : n = 1 ∧ s = 1
  · rw [h2.1, h2.2]
    exact PromiseP.of_inP (inP_tileLang_rows hm hr)
  by_cases h3 : m = 1 ∧ r = 1
  · rw [h3.1, h3.2]
    exact PromiseP.of_inP (inP_tileLang_columns hn hs)
  by_cases h4 : n = 1
  · rw [h4]
    exact hbar m r s (by omega) (by omega) hr hmr
  by_cases h5 : s = 1
  · rw [h5]
    exact (hbar r m n (by omega) (by omega) hm (Nat.Coprime.symm hmr)).congr
      (fun u _ => tileLang_pair_swap _ _ u)
  by_cases h6 : m = 1
  · rw [h6]
    apply PromiseP.of_transpose
    rw [trSizes_pair]
    exact hbar n s r (by omega) (by omega) hs hns
  by_cases h7 : r = 1
  · rw [h7]
    apply PromiseP.of_transpose
    rw [trSizes_pair]
    exact (hbar s n m (by omega) (by omega) hn (Nat.Coprime.symm hns)).congr
      (fun u _ => tileLang_pair_swap _ _ u)
  exact hgen m n r s ⟨by omega, by omega, by omega, by omega, hmr, hns⟩

/-- **Two rectangles with positive sides.** -/
theorem promiseP_two (hgen : GenInP) (hbar : BarInP) {m n r s : Nat} (hm : 0 < m) (hn : 0 < n)
    (hr : 0 < r) (hs : 0 < s) : PromiseP ComplConn (TileLang [(m, n), (r, s)]) := by
  have ha : 0 < Nat.gcd m r := Nat.gcd_pos_of_pos_left r hm
  have hb : 0 < Nat.gcd n s := Nat.gcd_pos_of_pos_left s hn
  apply PromiseP.of_classes hm hn
  exact promiseP_pair hgen hbar
    (Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m r)) ha)
    (Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n s)) hb)
    (Nat.div_pos (Nat.le_of_dvd hr (Nat.gcd_dvd_right m r)) ha)
    (Nat.div_pos (Nat.le_of_dvd hs (Nat.gcd_dvd_right n s)) hb)
    (Nat.coprime_div_gcd_div_gcd ha) (Nat.coprime_div_gcd_div_gcd hb)

/-- **At most two rectangles, under the promise.** -/
theorem promiseP_length_le_two (hgen : GenInP) (hbar : BarInP) (sizes : List (Nat × Nat))
    (hlen : sizes.length ≤ 2) : PromiseP ComplConn (TileLang sizes) := by
  have heq : ∀ u, TileLang sizes u ↔ TileLang (posSizes sizes) u := fun u => tileable_posSizes
  apply PromiseP.congr _ (fun u _ => (heq u).symm)
  have hplen : (posSizes sizes).length ≤ 2 := Nat.le_trans (List.length_filter_le _ _) hlen
  have hpos : ∀ z, z ∈ posSizes sizes → 0 < z.1 ∧ 0 < z.2 := fun z hz =>
    of_decide_eq_true (List.mem_filter.mp hz).2
  generalize posSizes sizes = ps at hplen hpos ⊢
  rcases ps with _ | ⟨⟨a, b⟩, _ | ⟨⟨r, s⟩, rest⟩⟩
  · apply PromiseP.of_inP
    apply InP.congr inP_noCell
    intro u
    unfold TileLang
    constructor
    · intro h
      exact tileable_of_empty _ _ h
    · rintro ⟨placed, hp⟩ c hc
      obtain ⟨t, ht, _⟩ := tiling_cover hp hc
      exact absurd (tiling_size hp ht) (by simp)
  · exact PromiseP.of_inP (inP_tileLang_one a b)
  · have hrest : rest = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_cons] at hplen
      omega
    subst hrest
    by_cases he : (a, b) = (r, s)
    · rw [← he]
      apply (PromiseP.of_inP (inP_tileLang_one a b)).congr
      intro u _
      exact ⟨fun h => h.mono_sizes (fun z hz => by simp_all),
        fun h => h.mono_sizes (fun z hz => by simp_all)⟩
    · have h1 := hpos (a, b) List.mem_cons_self
      have h2 := hpos (r, s) (List.mem_cons_of_mem _ List.mem_cons_self)
      exact promiseP_two hgen hbar h1.1 h1.2 h2.1 h2.2

/-- **The tiling problem for at most two rectangles is in P**, given the general case and the
bar case. -/
theorem rectTiling_inP_of_length_le_two_of_gen_bar (hgen : GenInP) (hbar : BarInP)
    (sizes : List (Nat × Nat)) (h : sizes.length ≤ 2) : InP (RectTiling sizes) :=
  rectTiling_inP_of_promiseP (promiseP_length_le_two hgen hbar sizes h)

end Tiling.Rect2
