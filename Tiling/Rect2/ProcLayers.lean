module

public import Tiling.Rect2.ProcStep
import Lean.Elab.Tactic.Omega

/-!
# The layered search for a proposed stair

Once the lower edge `(xl, yl)` is fixed, the colors `CC j` and the numbers of layers `LL j` of the
runs are known (they come from the decomposition of `B₀⁻¹ B_hi`), and so are the ordinates
`ord j` and the prescribed normalized second labels `pval s B₀ CC LL j` of the interfaces. The run
`j` can have the left end `A` if the *local tests* hold (`LayerOK`): `A ≡ CC j (mod r)`, `A` is
low, the rectangle of the run lies in `D`, and the labels at the exterior edges on its bottom and
its top are the prescribed ones. A left end is *reachable* in the layer `j` (`Reach`) if it passes
the local tests and, for `j = 0`, the lower edge lies on its bottom, and for `j > 0`, some
reachable left end of the layer `j - 1` differs from it by less than `W = m r` but is different.

The search computes the reachable left ends layer by layer (`Layers.reach`, a reachability
computation with one list of positions per layer, `mem_reach`), and a path of reachable left ends
back from a reachable left end of the last layer (`Layers.back`, `back_spec`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-- The data of a layered search: the set `C`, the boundary labels, the chosen edge `(xt, yt)`,
the lower edge `(xl, yl)`, the normalized second label `B₀` at the lower edge, and the colors and
numbers of layers of the runs. -/
structure Layers (m n r s : Nat) where
  /-- The cells. -/
  C : List Cell
  /-- The labels in the first group. -/
  β₁ : Cell → FP m s
  /-- The labels in the second group. -/
  β₂ : Cell → FP r n
  /-- The chosen edge. -/
  xt : Int
  /-- The chosen edge. -/
  yt : Int
  /-- The lower edge. -/
  xl : Int
  /-- The lower edge. -/
  yl : Int
  /-- The normalized second label at the lower edge. -/
  B₀ : FP r n
  /-- The colors of the runs. -/
  CC : Nat → Int
  /-- The numbers of layers of the runs. -/
  LL : Nat → Nat

/-- Two left ends of consecutive runs are compatible: they differ, by less than `m r`. -/
def stepAdj (m r : Nat) (A' A : Int) : Bool := decide (A' ≠ A ∧ A - A' < m * r ∧ A' - A < m * r)

namespace Layers

variable {m n r s : Nat} (P : Layers m n r s)

/-- The ordinate of the bottom of the run `j`. -/
abbrev y (j : Nat) : Int := ord s P.yl P.LL j

/-- The prescribed normalized second label at the bottom of the run `j`. -/
abbrev pv (j : Nat) : FP r n := pval s P.B₀ P.CC P.LL j

/-- The low element at the chosen edge. -/
abbrev p : FP m s := lowElt P.β₁ P.xt P.yt

/-- **The local tests** for the left end `A` of the run `j`. -/
structure LayerOK (j : Nat) (A : Int) : Prop where
  /-- The color. -/
  color : A % (r : Int) = P.CC j
  /-- The left end is low. -/
  low : (m : Int) ∣ A - P.xt + FP.lastExp true (P.β₁ (P.xt, P.yt))
  /-- The run lies in `C`. -/
  cells : ∀ x y, A ≤ x → x < A + m * r → P.y j ≤ y → y < P.y (j + 1) → (x, y) ∈ P.C
  /-- The labels at the exterior edges on the top. -/
  top : ∀ x, A ≤ x → x < A + m * r → (x, P.y (j + 1)) ∉ P.C →
    P.β₁ (x, P.y (j + 1)) = P.p.hz (x - A) ∧ nlab P.β₂ x (P.y (j + 1)) = P.pv (j + 1)
  /-- The labels at the exterior edges on the bottom. -/
  bot : ∀ x, A ≤ x → x < A + m * r → (x, P.y j - 1) ∉ P.C →
    P.β₁ (x, P.y j) = P.p.hz (x - A) ∧ nlab P.β₂ x (P.y j) = P.pv j

/-- The local tests, computed. -/
def ok (j : Nat) (A : Int) : Bool :=
  decide (A % (r : Int) = P.CC j) &&
  decide ((A - P.xt + FP.lastExp true (P.β₁ (P.xt, P.yt))) % (m : Int) = 0) &&
  rectIn (m * r) (P.LL j * s) (A, P.y j) P.C &&
  (List.range (m * r)).all (fun i =>
    (decide ((A + i, P.y (j + 1)) ∈ P.C) ||
      decide (P.β₁ (A + i, P.y (j + 1)) = P.p.hz (i : Int) ∧
        nlab P.β₂ (A + i) (P.y (j + 1)) = P.pv (j + 1))) &&
    (decide ((A + i, P.y j - 1) ∈ P.C) ||
      decide (P.β₁ (A + i, P.y j) = P.p.hz (i : Int) ∧ nlab P.β₂ (A + i) (P.y j) = P.pv j)))

theorem ok_iff (j : Nat) (A : Int) : P.ok j A = true ↔ P.LayerOK j A := by
  have hW : ((m * r : Nat) : Int) = (m : Int) * r := Int.natCast_mul m r
  have hy : P.y (j + 1) = P.y j + ((P.LL j * s : Nat) : Int) := by
    show ord s P.yl P.LL (j + 1) = _
    rw [ord_succ, Int.natCast_mul, Int.mul_comm (P.LL j : Int)]
  unfold ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, Int.dvd_of_emod_eq_zero h2, fun x y hx1 hx2 hy1 hy2 => ?_,
      fun x hx1 hx2 hx3 => ?_, fun x hx1 hx2 hx3 => ?_⟩
    · exact (rectIn_iff _ _ _ _).mp h3 (x, y) (by unfold InRect; dsimp only; omega)
    · have := (h4 (x - A).toNat (by omega)).1
      rw [show A + (((x - A).toNat : Nat) : Int) = x by omega] at this
      rcases this with h | h
      · exact absurd h hx3
      · rw [show (((x - A).toNat : Nat) : Int) = x - A by omega] at h; exact h
    · have := (h4 (x - A).toNat (by omega)).2
      rw [show A + (((x - A).toNat : Nat) : Int) = x by omega] at this
      rcases this with h | h
      · exact absurd h hx3
      · rw [show (((x - A).toNat : Nat) : Int) = x - A by omega] at h; exact h
  · intro h
    refine ⟨⟨⟨h.color, Int.emod_eq_zero_of_dvd h.low⟩, (rectIn_iff _ _ _ _).mpr
      (fun c hc => ?_)⟩, fun i hi => ⟨?_, ?_⟩⟩
    · unfold InRect at hc; dsimp only at hc
      exact h.cells c.1 c.2 (by omega) (by omega) (by omega) (by omega)
    · by_cases hc : (A + i, P.y (j + 1)) ∈ P.C
      · exact Or.inl hc
      · right
        have := h.top (A + i) (by omega) (by omega) hc
        rwa [show A + (i : Int) - A = i by omega] at this
    · by_cases hc : (A + i, P.y j - 1) ∈ P.C
      · exact Or.inl hc
      · right
        have := h.bot (A + i) (by omega) (by omega) hc
        rwa [show A + (i : Int) - A = i by omega] at this

/-- The candidate left ends: the abscissas of the cells. -/
def xs : List Int := dedup (P.C.map (·.1))

/-- **The reachable left ends of the layer `j`.** -/
def reach : Nat → List Int
  | 0 => P.xs.filter (fun A => P.ok 0 A && decide (A ≤ P.xl ∧ P.xl < A + m * r))
  | j + 1 => P.xs.filter (fun A => P.ok (j + 1) A && (reach j).any (fun A' => stepAdj m r A' A))

/-- **Reachability**, as a relation. -/
def Reach : Nat → Int → Prop
  | 0, A => P.LayerOK 0 A ∧ A ≤ P.xl ∧ P.xl < A + m * r
  | j + 1, A => P.LayerOK (j + 1) A ∧
      ∃ A', Reach j A' ∧ A' ≠ A ∧ A - A' < m * r ∧ A' - A < m * r

theorem mem_xs_of_ok {j : Nat} {A : Int} (h : P.LayerOK j A) (hm : 0 < m) (hr : 0 < r)
    (hs : 0 < s) (hL : 0 < P.LL j) : A ∈ P.xs := by
  have hc := h.cells A (P.y j) (Int.le_refl _) (by
    have := Int.mul_pos (show (0 : Int) < m by omega) (show (0 : Int) < r by omega); omega)
    (Int.le_refl _) (by
      show ord s P.yl P.LL j < ord s P.yl P.LL (j + 1)
      exact MinCtx.ord_lt_succ hs hL P.yl)
  unfold xs
  rw [mem_dedup]
  exact List.mem_map.mpr ⟨_, hc, rfl⟩

/-- **The computed reachable left ends are the reachable ones.** -/
theorem mem_reach (hm : 0 < m) (hr : 0 < r) (hs : 0 < s) (hL : ∀ j, 0 < P.LL j) :
    ∀ j A, A ∈ P.reach j ↔ P.Reach j A := by
  intro j
  induction j with
  | zero =>
    intro A
    unfold reach Reach
    rw [List.mem_filter, Bool.and_eq_true, ok_iff, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨P.mem_xs_of_ok h.1 hm hr hs (hL 0), h⟩⟩
  | succ j ih =>
    intro A
    unfold reach Reach
    rw [List.mem_filter, Bool.and_eq_true, ok_iff, List.any_eq_true]
    constructor
    · rintro ⟨_, h1, A', h2, h3⟩
      refine ⟨h1, A', (ih A').mp h2, ?_⟩
      unfold stepAdj at h3
      exact of_decide_eq_true h3
    · rintro ⟨h1, A', h2, h3⟩
      exact ⟨P.mem_xs_of_ok h1 hm hr hs (hL (j + 1)), h1, A', (ih A').mpr h2,
        decide_eq_true h3⟩

/-- **The path back** from a left end of the layer `j`: the left end of the layer `i ≤ j`. -/
def back : Nat → Int → Nat → Int
  | 0, A => fun _ => A
  | j + 1, A => fun i =>
    if i ≤ j then back j (((P.reach j).find? (fun A' => stepAdj m r A' A)).getD 0) i else A

theorem back_spec (hm : 0 < m) (hr : 0 < r) (hs : 0 < s) (hL : ∀ j, 0 < P.LL j) :
    ∀ j A, P.Reach j A → P.back j A j = A ∧ (∀ i, i ≤ j → P.Reach i (P.back j A i)) ∧
      ∀ i, i < j → P.back j A i ≠ P.back j A (i + 1) ∧
        P.back j A (i + 1) - P.back j A i < m * r ∧ P.back j A i - P.back j A (i + 1) < m * r := by
  intro j
  induction j with
  | zero =>
    intro A h
    refine ⟨rfl, fun i hi => ?_, fun i hi => absurd hi (by omega)⟩
    rw [Nat.le_zero.mp hi]
    exact h
  | succ j ih =>
    intro A h
    have hfind : ∃ A', ((P.reach j).find? (fun A' => stepAdj m r A' A)) = some A' := by
      apply Option.isSome_iff_exists.mp
      apply List.find?_isSome.mpr
      obtain ⟨_, A', h2, h3⟩ := h
      exact ⟨A', (P.mem_reach hm hr hs hL j A').mpr h2, decide_eq_true h3⟩
    obtain ⟨A', hA'⟩ := hfind
    have hadj := List.find?_some hA'
    have hmem := (P.mem_reach hm hr hs hL j A').mp (List.mem_of_find?_eq_some hA')
    obtain ⟨ih1, ih2, ih3⟩ := ih A' hmem
    have e : ∀ i, P.back (j + 1) A i = if i ≤ j then P.back j A' i else A := by
      intro i
      show (if i ≤ j then P.back j (((P.reach j).find? (fun A' => stepAdj m r A' A)).getD 0) i
        else A) = _
      rw [hA']
      rfl
    refine ⟨by rw [e, ite_eq_right (by omega)], fun i hi => ?_, fun i hi => ?_⟩
    · rw [e]
      by_cases hij : i ≤ j
      · rw [ite_eq_left hij]; exact ih2 i hij
      · rw [ite_eq_right hij, show i = j + 1 by omega]; exact h
    · rw [e, e]
      by_cases hij : i + 1 ≤ j
      · rw [ite_eq_left (by omega), ite_eq_left hij]; exact ih3 i (by omega)
      · rw [ite_eq_left (by omega), ite_eq_right hij, show i = j by omega, ih1]
        unfold stepAdj at hadj
        exact of_decide_eq_true hadj

end Layers

end Tiling.Rect2
