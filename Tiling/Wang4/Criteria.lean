module

public import Tiling.Wang4.Symmetry
import Lean.Elab.Tactic.Omega

/-!
# Three general criteria on sets of tiles

Three properties of a finite set `T` of Wang tiles, each of which makes the tiling problem of
`T` solvable in polynomial time:

* **A separating corner.** Two adjacent sides `d₁` and `d₂` separate the tiles if no two
  different tiles of `T` have the same colors on both (`Separates`, `HasSeparatingCorner`).
  Then the tiles can be placed one diagonal after the other, and each tile is determined by
  the colors on its sides `d₁` and `d₂`.
* **A functional side.** Two tiles of `T` are *rivals* if, on every side `d` on which they
  differ, both of their colors on `d` also occur on the opposite side of tiles of `T`
  (`Rivals`). A side `d` is *functional* if any two rivals with the same color on `d` have the
  same color on the opposite side (`Functional`, `HasFunctionalSide`). For example, if all tiles
  have the same color on a side, the opposite side is functional (`functional_of_constant`).
* **2-CNF.** All colors are `0` or `1`, and `T`, as a set of assignments to the four sides, is
  the set of satisfying assignments of a formula in 2-CNF (`IsTwoCNFSet`). This property is
  decided by computing the set of all clauses with at most two literals that hold on `T` and
  testing whether every binary tile that satisfies them belongs to `T` (`isTwoCNFSet_iff`).

All three properties are decidable, depend only on the set of tiles, and are invariant under
symmetries with injective renamings of the colors.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling

/-! ## Separating corners -/

/-- The sides `d₁` and `d₂` separate the tiles of `T`: no two different tiles of `T` have the
same colors on both sides. -/
def Separates (T : List WangTile) (d₁ d₂ : Side) : Prop :=
  ∀ t ∈ T, ∀ u ∈ T, t.color d₁ = u.color d₁ → t.color d₂ = u.color d₂ → t = u

instance (T : List WangTile) (d₁ d₂ : Side) : Decidable (Separates T d₁ d₂) := by
  unfold Separates; exact inferInstance

/-- Some corner of the square, a pair of adjacent sides, separates the tiles of `T`. -/
def HasSeparatingCorner (T : List WangTile) : Prop :=
  ∃ d₁ d₂, SidesAdj d₁ d₂ ∧ Separates T d₁ d₂

instance (T : List WangTile) : Decidable (HasSeparatingCorner T) := by
  unfold HasSeparatingCorner; exact inferInstance

theorem not_separates {T : List WangTile} {d₁ d₂ : Side} (h : ¬ Separates T d₁ d₂) :
    ∃ t ∈ T, ∃ u ∈ T, t ≠ u ∧ t.color d₁ = u.color d₁ ∧ t.color d₂ = u.color d₂ := by
  unfold Separates at h
  simp only [Classical.not_forall] at h
  obtain ⟨t, ht, u, hu, h1, h2, hne⟩ := h
  exact ⟨t, ht, u, hu, hne, h1, h2⟩

theorem not_separates_of_not_corner {T : List WangTile} (h : ¬ HasSeparatingCorner T)
    {d₁ d₂ : Side} (hadj : SidesAdj d₁ d₂) : ¬ Separates T d₁ d₂ :=
  fun hs => h ⟨d₁, d₂, hadj, hs⟩

theorem Separates.symm {T : List WangTile} {d₁ d₂ : Side} (h : Separates T d₁ d₂) :
    Separates T d₂ d₁ :=
  fun t ht u hu h2 h1 => h t ht u hu h1 h2

/-! ## Rivals and functional sides -/

/-- Two tiles are rivals for `T` if, on every side `d` on which they differ, both of their
colors on `d` also occur on the opposite side of tiles of `T`. -/
def Rivals (T : List WangTile) (t u : WangTile) : Prop :=
  ∀ d, t.color d ≠ u.color d → Shows T d.opposite (t.color d) ∧ Shows T d.opposite (u.color d)

instance (T : List WangTile) (t u : WangTile) : Decidable (Rivals T t u) := by
  unfold Rivals; exact inferInstance

theorem Rivals.symm {T : List WangTile} {t u : WangTile} (h : Rivals T t u) : Rivals T u t :=
  fun d hd => ⟨(h d (Ne.symm hd)).2, (h d (Ne.symm hd)).1⟩

/-- The side `d` is functional for `T`: any two rivals of `T` with the same color on `d` have
the same color on the opposite side. -/
def Functional (T : List WangTile) (d : Side) : Prop :=
  ∀ t ∈ T, ∀ u ∈ T, Rivals T t u → t.color d = u.color d →
    t.color d.opposite = u.color d.opposite

instance (T : List WangTile) (d : Side) : Decidable (Functional T d) := by
  unfold Functional; exact inferInstance

/-- Some side is functional for `T`. -/
def HasFunctionalSide (T : List WangTile) : Prop := ∃ d, Functional T d

instance (T : List WangTile) : Decidable (HasFunctionalSide T) := by
  unfold HasFunctionalSide; exact inferInstance

/-- If all tiles of `T` have the same color on the side `d`, the opposite side is
functional. -/
theorem functional_of_constant {T : List WangTile} {d : Side} {k : Nat}
    (h : ∀ t ∈ T, t.color d = k) : Functional T d.opposite := by
  intro t ht u hu _ _
  rw [opposite_opposite, h t ht, h u hu]

/-- A conflict at a side that is not functional: two rivals with the same color on the side
and different colors on the opposite side. -/
theorem conflict_of_not_functional {T : List WangTile} {d : Side} (h : ¬ Functional T d) :
    ∃ t ∈ T, ∃ u ∈ T, Rivals T t u ∧ t.color d = u.color d ∧
      t.color d.opposite ≠ u.color d.opposite := by
  unfold Functional at h
  simp only [Classical.not_forall] at h
  obtain ⟨t, ht, u, hu, hr, he, hne⟩ := h
  exact ⟨t, ht, u, hu, hr, he, hne⟩

/-! ## Dependence on the set of tiles only -/

theorem separates_congr {T T' : List WangTile} (h : SameTiles T T') (d₁ d₂ : Side) :
    Separates T d₁ d₂ ↔ Separates T' d₁ d₂ := by
  unfold Separates
  constructor
  · intro H t ht u hu; exact H t ((h t).mpr ht) u ((h u).mpr hu)
  · intro H t ht u hu; exact H t ((h t).mp ht) u ((h u).mp hu)

theorem hasSeparatingCorner_congr {T T' : List WangTile} (h : SameTiles T T') :
    HasSeparatingCorner T ↔ HasSeparatingCorner T' := by
  unfold HasSeparatingCorner
  simp only [separates_congr h]

theorem rivals_congr {T T' : List WangTile} (h : SameTiles T T') (t u : WangTile) :
    Rivals T t u ↔ Rivals T' t u := by
  unfold Rivals
  simp only [shows_congr h]

theorem functional_congr {T T' : List WangTile} (h : SameTiles T T') (d : Side) :
    Functional T d ↔ Functional T' d := by
  unfold Functional
  constructor
  · intro H t ht u hu hr
    exact H t ((h t).mpr ht) u ((h u).mpr hu) ((rivals_congr h t u).mpr hr)
  · intro H t ht u hu hr
    exact H t ((h t).mp ht) u ((h u).mp hu) ((rivals_congr h t u).mp hr)

theorem hasFunctionalSide_congr {T T' : List WangTile} (h : SameTiles T T') :
    HasFunctionalSide T ↔ HasFunctionalSide T' := by
  unfold HasFunctionalSide
  simp only [functional_congr h]

/-! ## Invariance under symmetries -/

section Invariance

variable (σ : GridMap) {κ : ColorMap}

theorem sidesAdj_side_iff (d v : Side) : SidesAdj (σ.side d) (σ.side v) ↔ SidesAdj d v := by
  unfold SidesAdj
  rw [← σ.side_opposite]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun e => h1 (e ▸ rfl), fun e => h2 (e ▸ rfl)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun e => h1 (σ.side_injective e), fun e => h2 (σ.side_injective e)⟩

theorem mem_tilesImg {T : List WangTile} {t' : WangTile} :
    t' ∈ tilesImg σ κ T ↔ ∃ t ∈ T, tileImg σ.sideInv κ t = t' := by
  unfold tilesImg; exact List.mem_map

theorem separates_img_iff (hκ : κ.Injective) (T : List WangTile) (d₁ d₂ : Side) :
    Separates (tilesImg σ κ T) (σ.side d₁) (σ.side d₂) ↔ Separates T d₁ d₂ := by
  constructor
  · intro H t ht u hu h1 h2
    have := H _ (List.mem_map_of_mem ht) _ (List.mem_map_of_mem hu)
      (by rw [color_tileImg_side, color_tileImg_side, h1])
      (by rw [color_tileImg_side, color_tileImg_side, h2])
    exact tileImg_injective σ hκ this
  · intro H t' ht' u' hu' h1 h2
    obtain ⟨t, ht, rfl⟩ := (mem_tilesImg σ).mp ht'
    obtain ⟨u, hu, rfl⟩ := (mem_tilesImg σ).mp hu'
    rw [color_tileImg_side, color_tileImg_side] at h1 h2
    rw [H t ht u hu (ColorMap.on_injective hκ _ h1) (ColorMap.on_injective hκ _ h2)]

/-- A symmetry with injective renamings preserves the existence of a separating corner. -/
theorem hasSeparatingCorner_img_iff (hκ : κ.Injective) (T : List WangTile) :
    HasSeparatingCorner (tilesImg σ κ T) ↔ HasSeparatingCorner T := by
  constructor
  · rintro ⟨d₁, d₂, hadj, hs⟩
    rw [← σ.side_sideInv d₁, ← σ.side_sideInv d₂] at hadj hs
    exact ⟨_, _, (sidesAdj_side_iff σ _ _).mp hadj, (separates_img_iff σ hκ T _ _).mp hs⟩
  · rintro ⟨d₁, d₂, hadj, hs⟩
    exact ⟨_, _, (sidesAdj_side_iff σ _ _).mpr hadj, (separates_img_iff σ hκ T _ _).mpr hs⟩

theorem shows_img_iff (hκ : κ.Injective) (T : List WangTile) (d : Side) (k : Nat) :
    Shows (tilesImg σ κ T) (σ.side d) (κ.on (σ.side d) k) ↔ Shows T d k := by
  constructor
  · rintro ⟨t', ht', e⟩
    obtain ⟨t, ht, rfl⟩ := (mem_tilesImg σ).mp ht'
    rw [color_tileImg_side] at e
    exact ⟨t, ht, ColorMap.on_injective hκ _ e⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, List.mem_map_of_mem ht, color_tileImg_side σ κ t d⟩

theorem rivals_img_iff (hκ : κ.Injective) (T : List WangTile) (t u : WangTile) :
    Rivals (tilesImg σ κ T) (tileImg σ.sideInv κ t) (tileImg σ.sideInv κ u) ↔ Rivals T t u := by
  constructor
  · intro H d hd
    have hd' : (tileImg σ.sideInv κ t).color (σ.side d) ≠
        (tileImg σ.sideInv κ u).color (σ.side d) := by
      rw [color_tileImg_side, color_tileImg_side]
      exact fun e => hd (ColorMap.on_injective hκ _ e)
    obtain ⟨h1, h2⟩ := H _ hd'
    rw [color_tileImg_side, ← σ.side_opposite, ← ColorMap.on_opposite, ← σ.side_opposite] at h1 h2
    exact ⟨(shows_img_iff σ hκ T _ _).mp h1, (shows_img_iff σ hκ T _ _).mp h2⟩
  · intro H d' hd'
    rw [← σ.side_sideInv d'] at hd' ⊢
    rw [color_tileImg_side, color_tileImg_side] at hd' ⊢
    have hd : t.color (σ.sideInv d') ≠ u.color (σ.sideInv d') := fun e => hd' (by rw [e])
    obtain ⟨h1, h2⟩ := H _ hd
    rw [← σ.side_opposite, ← ColorMap.on_opposite, ← σ.side_opposite]
    exact ⟨(shows_img_iff σ hκ T _ _).mpr h1, (shows_img_iff σ hκ T _ _).mpr h2⟩

theorem functional_img_iff (hκ : κ.Injective) (T : List WangTile) (d : Side) :
    Functional (tilesImg σ κ T) (σ.side d) ↔ Functional T d := by
  constructor
  · intro H t ht u hu hr he
    have := H _ (List.mem_map_of_mem ht) _ (List.mem_map_of_mem hu)
      ((rivals_img_iff σ hκ T t u).mpr hr)
      (by rw [color_tileImg_side, color_tileImg_side, he])
    rw [← σ.side_opposite, color_tileImg_side, color_tileImg_side] at this
    exact ColorMap.on_injective hκ _ this
  · intro H t' ht' u' hu' hr he
    obtain ⟨t, ht, rfl⟩ := (mem_tilesImg σ).mp ht'
    obtain ⟨u, hu, rfl⟩ := (mem_tilesImg σ).mp hu'
    rw [color_tileImg_side, color_tileImg_side] at he
    rw [← σ.side_opposite, color_tileImg_side, color_tileImg_side,
      H t ht u hu ((rivals_img_iff σ hκ T t u).mp hr) (ColorMap.on_injective hκ _ he)]

/-- A symmetry with injective renamings preserves the existence of a functional side. -/
theorem hasFunctionalSide_img_iff (hκ : κ.Injective) (T : List WangTile) :
    HasFunctionalSide (tilesImg σ κ T) ↔ HasFunctionalSide T := by
  constructor
  · rintro ⟨d, hd⟩
    rw [← σ.side_sideInv d] at hd
    exact ⟨_, (functional_img_iff σ hκ T _).mp hd⟩
  · rintro ⟨d, hd⟩
    exact ⟨_, (functional_img_iff σ hκ T _).mpr hd⟩

end Invariance

/-! ## Formulas in 2-CNF -/

/-- A literal on the colors of a binary tile: the literal with sign `true` on the side `d`
says that the color on `d` is `1`, the literal with sign `false` that it is `0`. -/
structure Lit where
  /-- The side whose color the literal tests. -/
  side : Side
  /-- The sign of the literal. -/
  pos : Bool
deriving DecidableEq

/-- The value of a literal on a tile. -/
def Lit.eval (l : Lit) (t : WangTile) : Bool := t.color l.side == if l.pos then 1 else 0

/-- A clause: the disjunction of its literals. -/
abbrev Clause := List Lit

/-- A formula in conjunctive normal form: the conjunction of its clauses. -/
abbrev CNF := List Clause

/-- The value of a clause on a tile. -/
def Clause.eval (cl : Clause) (t : WangTile) : Bool := cl.any (fun l => l.eval t)

/-- The value of a formula on a tile. -/
def CNF.eval (φ : CNF) (t : WangTile) : Bool := φ.all (fun cl => cl.eval t)

/-- The formula is in 2-CNF: every clause has at most two literals. -/
def CNF.IsTwo (φ : CNF) : Prop := ∀ cl ∈ φ, cl.length ≤ 2

/-- The tiles of `T` are exactly the binary tiles that satisfy the formula `φ`. -/
def IsSolutionSet (T : List WangTile) (φ : CNF) : Prop :=
  ∀ t, t ∈ T ↔ IsBinary t ∧ φ.eval t = true

/-- All colors are `0` or `1`, and the set `T` is the set of satisfying assignments of a
formula in 2-CNF in the colors of the four sides. -/
def IsTwoCNFSet (T : List WangTile) : Prop := ∃ φ : CNF, φ.IsTwo ∧ IsSolutionSet T φ

/-- The eight literals. -/
def allLits : List Lit := allSides.flatMap fun d => [⟨d, true⟩, ⟨d, false⟩]

theorem mem_allLits (l : Lit) : l ∈ allLits := by
  obtain ⟨d, p⟩ := l
  cases d <;> cases p <;> decide

/-- All clauses `a ∨ b` of two literals (possibly equal). -/
def allClauses : List Clause := allLits.flatMap fun a => allLits.map fun b => [a, b]

theorem mem_allClauses (a b : Lit) : [a, b] ∈ allClauses := by
  unfold allClauses
  exact List.mem_flatMap.mpr ⟨a, mem_allLits a, List.mem_map.mpr ⟨b, mem_allLits b, rfl⟩⟩

/-- The 2-CNF hull of `T`: the clauses of two literals that hold on all tiles of `T`. -/
def twoCNFHull (T : List WangTile) : CNF :=
  allClauses.filter fun cl => T.all fun t => cl.eval t

/-- The decision procedure for `IsTwoCNFSet`: all tiles of `T` are binary, and every binary
tile that satisfies the 2-CNF hull of `T` belongs to `T`. -/
def twoCNFCheck (T : List WangTile) : Bool :=
  T.all (fun t => decide (IsBinary t)) &&
    (List.range 16).all fun k => !(twoCNFHull T).eval (binTile k) || decide (binTile k ∈ T)

theorem twoCNFHull_isTwo (T : List WangTile) : (twoCNFHull T).IsTwo := by
  intro cl hcl
  unfold twoCNFHull allClauses at hcl
  obtain ⟨hcl, -⟩ := List.mem_filter.mp hcl
  obtain ⟨a, -, hb⟩ := List.mem_flatMap.mp hcl
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hb
  simp

theorem twoCNFHull_eval_of_mem {T : List WangTile} {t : WangTile} (ht : t ∈ T) :
    (twoCNFHull T).eval t = true := by
  unfold CNF.eval
  rw [List.all_eq_true]
  intro cl hcl
  unfold twoCNFHull at hcl
  obtain ⟨-, hall⟩ := List.mem_filter.mp hcl
  exact List.all_eq_true.mp hall t ht

theorem eval_pair_of_hull {T : List WangTile} {t : WangTile} (h : (twoCNFHull T).eval t = true)
    (a b : Lit) (hab : ∀ u ∈ T, Clause.eval [a, b] u = true) : Clause.eval [a, b] t = true := by
  unfold CNF.eval at h
  apply List.all_eq_true.mp h
  unfold twoCNFHull
  exact List.mem_filter.mpr ⟨mem_allClauses a b, List.all_eq_true.mpr hab⟩

/-- **The 2-CNF criterion is decidable**: a set of tiles is the set of satisfying assignments
of a formula in 2-CNF exactly if the check succeeds; the formula can then be taken to be the
2-CNF hull. -/
theorem isTwoCNFSet_iff (T : List WangTile) : IsTwoCNFSet T ↔ twoCNFCheck T = true := by
  unfold twoCNFCheck
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨φ, hφ, hsol⟩
    refine ⟨fun t ht => decide_eq_true ((hsol t).mp ht).1, fun k hk => ?_⟩
    rw [Bool.or_eq_true, Bool.not_eq_true']
    by_cases hev : (twoCNFHull T).eval (binTile k) = true
    · right
      apply decide_eq_true
      refine (hsol _).mpr ⟨isBinary_binTile k, ?_⟩
      unfold CNF.eval
      rw [List.all_eq_true]
      intro cl hcl
      have hcT : ∀ u ∈ T, cl.eval u = true := by
        intro u hu
        have := ((hsol u).mp hu).2
        unfold CNF.eval at this
        exact List.all_eq_true.mp this cl hcl
      have hlen := hφ cl hcl
      match cl, hlen, hcT with
      | [], _, hcT =>
        -- no tile satisfies the empty clause, so `T` is empty
        exfalso
        have hT : ∀ u, u ∉ T := fun u hu => by
          have := hcT u hu
          simp [Clause.eval] at this
        have h1 := eval_pair_of_hull hev ⟨.north, true⟩ ⟨.north, true⟩
          (fun u hu => absurd hu (hT u))
        have h2 := eval_pair_of_hull hev ⟨.north, false⟩ ⟨.north, false⟩
          (fun u hu => absurd hu (hT u))
        simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false,
          Bool.or_self, ite_true, Bool.false_eq_true, ite_false, beq_iff_eq] at h1 h2
        omega
      | [a], _, hcT =>
        have := eval_pair_of_hull hev a a (fun u hu => by
          have := hcT u hu
          simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false] at this ⊢
          simp [this])
        simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_self] at this ⊢
        exact this
      | [a, b], _, hcT => exact eval_pair_of_hull hev a b hcT
      | _ :: _ :: _ :: _, hlen, _ => simp at hlen
    · left
      simpa using hev
  · rintro ⟨hbin, hall⟩
    refine ⟨twoCNFHull T, twoCNFHull_isTwo T, fun t => ⟨fun ht => ?_, fun ⟨htb, hev⟩ => ?_⟩⟩
    · exact ⟨of_decide_eq_true (hbin t ht), twoCNFHull_eval_of_mem ht⟩
    · have hk := hall (code t) (List.mem_range.mpr (code_lt htb))
      rw [binTile_code htb, hev] at hk
      simpa using hk

instance (T : List WangTile) : Decidable (IsTwoCNFSet T) :=
  decidable_of_iff _ (isTwoCNFSet_iff T).symm

end Tiling.Wang4
