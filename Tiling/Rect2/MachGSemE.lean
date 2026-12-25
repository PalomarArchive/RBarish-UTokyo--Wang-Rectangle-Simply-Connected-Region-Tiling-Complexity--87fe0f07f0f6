module

public import Tiling.Rect2.MachGSemD
import Lean.Elab.Tactic.Omega

/-!
# The search of a copy on sets: the removed virtual cells

If a lower edge is found, the chosen path gives a stair: left ends `A' i` and numbers of layers
`Ls i` of the runs from the bottom up, with the bottoms `ordN ss yl Ls i` (`stair_extract`), and
the removed virtual cells are the cells of this stair (`remStair_iff`). Otherwise the removed
virtual cells are the cells of the virtual `R` at the chosen edge. In both cases, if the copy
does not reject, the removed set lies in the virtual cells, has a tiling, is nonempty and
connected, and has a cell next to a cell outside the virtual cells (`copy_remOK`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-- The ordinate of the bottom of the run `i` of a stair, in natural numbers. -/
def ordN (s y₀ : Nat) (Ls : Nat → Nat) : Nat → Nat
  | 0 => y₀
  | i + 1 => ordN s y₀ Ls i + s * Ls i

theorem ord_natCast (s y₀ : Nat) (Ls : Nat → Nat) :
    ∀ i, ord s (y₀ : Int) Ls i = (ordN s y₀ Ls i : Int)
  | 0 => rfl
  | i + 1 => by
    rw [ord_succ, ord_natCast s y₀ Ls i]
    show _ = ((ordN s y₀ Ls i + s * Ls i : Nat) : Int)
    rw [Int.natCast_add, Int.natCast_mul]

variable {mm nn rr ss : Nat} {F : FR} {vk : Nat → Nat → Option Nat} {yt L xt X e₀ : Nat}
  {t₀ xl yl jb Ab : Nat}

/-- **The stair of the chosen path.** -/
theorem stair_extract (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (D : ChosenD mm nn rr ss F vk yt L t₀ xl yl jb Ab) :
    ∃ A' Ls : Nat → Nat,
      (∀ i, i < jb / 2 + 1 → PaT mm nn rr ss F vk yt L 0 (jb - 2 * i) (A' i) 0) ∧
      (∀ i, i < jb / 2 + 1 → RunsC (vk t₀) rr nn ss yt (jb - 2 * i) (ordN ss yl Ls i)) ∧
      (∀ i, i < jb / 2 + 1 →
        TopP rr nn ss (vk t₀) yt (jb - 2 * i) (ordN ss yl Ls (i + 1))) ∧
      (∀ i, i < jb / 2 + 1 → 0 < Ls i ∧ Ls i < nn) ∧
      ordN ss yl Ls (jb / 2 + 1) = yt := by
  have hex : ∀ i, ∃ q : Nat × Nat × Nat × Nat, i < jb / 2 + 1 →
      PaT mm nn rr ss F vk yt L 0 (jb - 2 * i) q.1 0 ∧
      RunsC (vk t₀) rr nn ss yt (jb - 2 * i) q.2.1 ∧
      TopP rr nn ss (vk t₀) yt (jb - 2 * i) q.2.2.1 ∧ q.2.1 + ss * q.2.2.2 = q.2.2.1 ∧
      0 < q.2.2.2 ∧ q.2.2.2 < nn := by
    intro i
    by_cases hi : i < jb / 2 + 1
    · obtain ⟨A, hA⟩ := path_exists H D i (by omega)
      obtain ⟨_, _, _, ⟨yB, hB⟩, _, _⟩ := reach_inv H (path_le H D hA).2.2
      by_cases hp : jb - 2 * i ≤ 1
      · obtain ⟨cd, _, _, hRL, _⟩ := hB.first hp
        obtain ⟨L', h1, h2, _, e⟩ := hRL
        exact ⟨(A, yB, yt, L'), fun _ => ⟨hA, hB, Or.inl ⟨hp, rfl⟩, e, h1, h2⟩⟩
      · obtain ⟨y', c1, cd, hp', _, _, _, _, hRL⟩ := hB.prev (by omega)
        obtain ⟨L', h1, h2, _, e⟩ := hRL
        exact ⟨(A, yB, y', L'), fun _ => ⟨hA, hB, Or.inr ⟨by omega, hp'⟩, e, h1, h2⟩⟩
    · exact ⟨(0, 0, 0, 0), fun h => absurd h hi⟩
  let f := fun i => Classical.choose (hex i)
  have hf : ∀ i, i < jb / 2 + 1 → _ := fun i => Classical.choose_spec (hex i)
  have hbot : ∀ i, i < jb / 2 + 1 → ordN ss yl (fun i => (f i).2.2.2) i = (f i).2.1 := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨_, hB, _⟩ := hf 0 (by omega)
      exact RunsC.unique H.copns D.runs hB
    | succ i ih =>
      intro hi
      obtain ⟨_, _, hT, he, _⟩ := hf i (by omega)
      obtain ⟨_, hB', _⟩ := hf (i + 1) hi
      show ordN ss yl (fun i => (f i).2.2.2) i + ss * (f i).2.2.2 = (f (i + 1)).2.1
      rw [ih (by omega), he]
      rcases hT with ⟨hp, _⟩ | ⟨_, hT'⟩
      · omega
      · rw [show jb - 2 * i - 2 = jb - 2 * (i + 1) by omega] at hT'
        exact RunsC.unique H.copns hT' hB'
  refine ⟨fun i => (f i).1, fun i => (f i).2.2.2, fun i hi => (hf i hi).1,
    fun i hi => ?_, fun i hi => ?_, fun i hi => ⟨(hf i hi).2.2.2.2.1, (hf i hi).2.2.2.2.2⟩, ?_⟩
  · rw [hbot i hi]; exact (hf i hi).2.1
  · show TopP rr nn ss (vk t₀) yt (jb - 2 * i)
      (ordN ss yl (fun i => (f i).2.2.2) i + ss * (f i).2.2.2)
    rw [hbot i hi, (hf i hi).2.2.2.1]
    exact (hf i hi).2.2.1
  · show ordN ss yl (fun i => (f i).2.2.2) (jb / 2) + ss * (f (jb / 2)).2.2.2 = yt
    obtain ⟨_, _, hT, he, _⟩ := hf (jb / 2) (by omega)
    rw [hbot (jb / 2) (by omega), he]
    rcases hT with ⟨_, h⟩ | ⟨hp, _⟩
    · exact h
    · omega

/-- **The removed virtual cells of a found stair.** -/
theorem remStair_iff (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (D : ChosenD mm nn rr ss F vk yt L t₀ xl yl jb Ab) {A' Ls : Nat → Nat}
    (hP : ∀ i, i < jb / 2 + 1 → PaT mm nn rr ss F vk yt L 0 (jb - 2 * i) (A' i) 0)
    (hB : ∀ i, i < jb / 2 + 1 → RunsC (vk t₀) rr nn ss yt (jb - 2 * i) (ordN ss yl Ls i))
    (hT : ∀ i, i < jb / 2 + 1 →
      TopP rr nn ss (vk t₀) yt (jb - 2 * i) (ordN ss yl Ls (i + 1))) (x y : Nat) :
    RemStair mm rr F.r9 (Bnd L (RuT rr nn ss vk yt)) (Bnd L (DoT mm nn rr ss F vk yt L))
        (Bnd L (PaT mm nn rr ss F vk yt L)) L x y ↔
      ∃ i, i < jb / 2 + 1 ∧ A' i ≤ x ∧ x < A' i + mm * rr ∧ ordN ss yl Ls i ≤ y ∧
        y < ordN ss yl Ls (i + 1) := by
  have ht : t₀ ≤ L := ((pchosen_iff H).mp D.chosen).1
  constructor
  · rintro ⟨t₁, _, hch, j, _, A, _, ⟨_, _, _, _, hPa⟩, yB, _, ⟨_, _, _, _, _, hRu⟩, yT, _, hTo,
      h1, h2, h3, h4⟩
    obtain rfl := pchosen_unique H hch D.chosen
    obtain ⟨hj, hpar, _⟩ := path_le H D hPa
    have hi : jb - 2 * ((jb - j) / 2) = j := by omega
    have hik : (jb - j) / 2 < jb / 2 + 1 := by omega
    have eA := path_fun H D hPa (by rw [← hi]; exact hP _ hik)
    have eB := RunsC.unique H.copns hRu (by rw [← hi]; exact hB _ hik)
    have eT := topP_unique H ((topOf_iff H ht).mp hTo) (by rw [← hi]; exact hT _ hik)
    subst eA eB eT
    exact ⟨_, hik, h1, h2, h3, h4⟩
  · rintro ⟨i, hi, h1, h2, h3, h4⟩
    have hPi := hP i hi
    obtain ⟨_, hjL, hAL, _⟩ := hPi.bound
    have hBi := hB i hi
    have hyB : ordN ss yl Ls i ≤ L := by have := hBi.le_yt; have := H.yt_le; omega
    have hTi := hT i hi
    have hyT : ordN ss yl Ls (i + 1) ≤ L := by
      rcases hTi with ⟨_, h⟩ | ⟨_, h⟩
      · rw [h]; exact H.yt_le
      · have := h.le_yt; have := H.yt_le; omega
    exact ⟨t₀, by omega, D.chosen, jb - 2 * i, by omega, A' i, by omega,
      ⟨by omega, hjL, hAL, by omega, hPi⟩, ordN ss yl Ls i, by omega,
      ⟨by omega, ht, hjL, hyB, rfl, hBi⟩, ordN ss yl Ls (i + 1), by omega,
      (topOf_iff H ht).mpr hTi, h1, h2, h3, h4⟩

end Tiling.Rect2
