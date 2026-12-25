module

public import Tiling.Wang4.CornerP
public import Tiling.Wang4.Classify
import Lean.Elab.Tactic.Omega

/-!
# Symmetries of instances given by words

A symmetry of the square together with renamings of the colors turns the tiling problem of
`T` into the tiling problem of the image of `T`. This file translates the instances: one round
of a formula computes, from a word `u`, the word of the image instance (`translate`), so that
the tiling problem of `T` reduces in polynomial time to the tiling problem of the image
(`wangTiling_translate`).

The symmetry `g` of the square acts with the offset `|u| + 1`, which maps the box
`[1, |u|] × [1, |u|]` to itself (`symX`, `symY`). The colors are renamed by `toBinary a b`
(the color `a` becomes `0`, the color `b` becomes `1`, and every other color `k` becomes
`k + 2`), with one pair `(a, b)` for the vertical and one for the horizontal colors. Every set
of at most four tiles without a separating corner and without a functional side is turned in
this way into one of the 27 remaining palettes (`reduction_toBinary`), and hence **the tiling
problem of every set of at most four tiles is in P if the tiling problems of the 27
remaining palettes are** (`wangTiling_inP_of_length_le_four_of_palettes`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## The pairing -/

theorem pairNat_inj {a b a' b' : Nat} (h : pair a b = pair a' b') : a = a' ∧ b = b' := by
  unfold pair at h
  have key : ∀ s s' : Nat, s < s' → (s + 1) * (s + 1) ≤ s' * s' :=
    fun s s' hlt => Nat.mul_le_mul hlt hlt
  have sq : ∀ s : Nat, (s + 1) * (s + 1) = s * s + 2 * s + 1 := by
    intro s
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  have hs : a + b = a' + b' := by
    rcases Nat.lt_trichotomy (a + b) (a' + b') with hlt | heq | hgt
    · have := key _ _ hlt
      rw [sq] at this
      omega
    · exact heq
    · have := key _ _ hgt
      rw [sq] at this
      omega
  rw [hs] at h
  omega

theorem pairNat_mono {a b a' b' : Nat} (ha : a ≤ a') (hb : b ≤ b') : pair a b ≤ pair a' b' := by
  unfold pair
  have := Nat.mul_le_mul (Nat.add_le_add ha hb) (Nat.add_le_add ha hb)
  omega

theorem index_inj {s s' : Side} (h : s.index = s'.index) : s = s' := by
  cases s <;> cases s' <;> first | rfl | exact absurd h (by decide)

theorem index_le (s : Side) : s.index ≤ 3 := by
  cases s <;> decide

theorem markPos_inj {x y k x' y' k' : Nat} {s s' : Side}
    (h : markPos x y s k = markPos x' y' s' k') : x = x' ∧ y = y' ∧ s = s' ∧ k = k' := by
  unfold markPos at h
  obtain ⟨h1, h2⟩ := pairNat_inj (by omega : pair (pair x y) (pair s.index k) =
    pair (pair x' y') (pair s'.index k'))
  obtain ⟨rfl, rfl⟩ := pairNat_inj h1
  obtain ⟨h3, rfl⟩ := pairNat_inj h2
  exact ⟨rfl, rfl, index_inj h3, rfl⟩

/-! ## The symmetries of the square on coordinates that are natural numbers -/

/-- The first coordinate of the image of `(x, y)` under `g` with the offset `o`. -/
def symX (g : Sym8) (o x y : Nat) : Nat :=
  if g.flipX then o - (if g.swap then y else x) else (if g.swap then y else x)

/-- The second coordinate of the image of `(x, y)` under `g` with the offset `o`. -/
def symY (g : Sym8) (o x y : Nat) : Nat :=
  if g.flipY then o - (if g.swap then x else y) else (if g.swap then x else y)

theorem sym8_cell_natCast (g : Sym8) {o x y : Nat} (hx : x ≤ o) (hy : y ≤ o) :
    g.cell (o : Int) ((x : Int), (y : Int)) =
      (((symX g o x y : Nat) : Int), ((symY g o x y : Nat) : Int)) := by
  rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> refine Prod.ext ?_ ?_ <;>
    simp only [Sym8.cell, symX, symY, Bool.false_eq_true, ite_true, ite_false] <;> omega

theorem symXY_inj (g : Sym8) {o x y x' y' : Nat} (hx : x < o) (hy : y < o) (hx' : x' < o)
    (hy' : y' < o) (h1 : symX g o x y = symX g o x' y') (h2 : symY g o x y = symY g o x' y') :
    x = x' ∧ y = y' := by
  rcases g with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp only [symX, symY, Bool.false_eq_true, ite_true, ite_false] at h1 h2 <;> omega

theorem symXY_bound (g : Sym8) {n x y : Nat} (hx1 : 1 ≤ x) (hx : x ≤ n) (hy1 : 1 ≤ y)
    (hy : y ≤ n) :
    1 ≤ symX g (n + 1) x y ∧ symX g (n + 1) x y ≤ n ∧ 1 ≤ symY g (n + 1) x y ∧
      symY g (n + 1) x y ≤ n := by
  rcases g with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp only [symX, symY, Bool.false_eq_true, ite_true, ite_false] <;> omega

theorem symXY_le (g : Sym8) {n x y : Nat} (hx : x ≤ n) (hy : y ≤ n) :
    symX g (n + 1) x y ≤ n + 1 ∧ symY g (n + 1) x y ≤ n + 1 := by
  rcases g with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp only [symX, symY, Bool.false_eq_true, ite_true, ite_false] <;> omega

/-- The numeric expression of `symX`. -/
def symXE {p : Nat} (g : Sym8) (o x y : NumExpr p) : NumExpr p :=
  if g.flipX then .sub o (if g.swap then y else x) else (if g.swap then y else x)

/-- The numeric expression of `symY`. -/
def symYE {p : Nat} (g : Sym8) (o x y : NumExpr p) : NumExpr p :=
  if g.flipY then .sub o (if g.swap then x else y) else (if g.swap then x else y)

@[simp] theorem eval_symXE {p : Nat} (g : Sym8) (o x y : NumExpr p) (env : Env p) :
    (symXE g o x y).eval env = symX g (o.eval env) (x.eval env) (y.eval env) := by
  rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> rfl

@[simp] theorem eval_symYE {p : Nat} (g : Sym8) (o x y : NumExpr p) (env : Env p) :
    (symYE g o x y).eval env = symY g (o.eval env) (x.eval env) (y.eval env) := by
  rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> rfl

/-! ## The renamings of colors -/

/-- The renaming of the colors on the side `s`: `toBinary av bv` for the vertical colors and
`toBinary ah bh` for the horizontal colors. -/
def renPair (av bv ah bh : Nat) (s : Side) : Nat × Nat :=
  if isVertical s then (av, bv) else (ah, bh)

/-- The color map of the renamings. -/
def binMap (av bv ah bh : Nat) : ColorMap := ⟨toBinary av bv, toBinary ah bh⟩

theorem binMap_on (av bv ah bh : Nat) (s : Side) :
    (binMap av bv ah bh).on s = toBinary (renPair av bv ah bh s).1 (renPair av bv ah bh s).2 := by
  unfold ColorMap.on binMap renPair
  cases isVertical s <;> rfl

theorem binMap_injective (av bv ah bh : Nat) : (binMap av bv ah bh).Injective :=
  ⟨fun _ _ e => toBinary_injective e, fun _ _ e => toBinary_injective e⟩

theorem toBinary_le_add (a b k : Nat) : toBinary a b k ≤ k + 2 := by
  unfold toBinary
  split
  · omega
  · split <;> omega

/-- The formula of `toBinary a b k = k'`. -/
def renF {p : Nat} (a b : Nat) (k k' : NumExpr p) : Fm p :=
  .or (.and (Fm.eq k (.const a)) (Fm.eq k' (.const 0)))
    (.or (.and (Fm.ne k (.const a)) (.and (Fm.eq k (.const b)) (Fm.eq k' (.const 1))))
      (.and (Fm.ne k (.const a)) (.and (Fm.ne k (.const b)) (Fm.eq k' (.add k (.const 2))))))

theorem eval_renF {p : Nat} (a b : Nat) (w : Word) (k k' : NumExpr p) (env : Env p) :
    (renF a b k k').eval w env ↔ toBinary a b (k.eval env) = k'.eval env := by
  simp only [renF, Fm.eval_or, Fm.eval_and, Fm.eval_eq, Fm.eval_ne, NumExpr.eval]
  unfold toBinary
  by_cases ha : k.eval env = a
  · rw [ite_eq_left ha]; omega
  · rw [ite_eq_right ha]
    by_cases hb : k.eval env = b
    · rw [ite_eq_left hb]; omega
    · rw [ite_eq_right hb]; omega

/-- The swap of the colors `0` and `1` after `toBinary a b` is `toBinary b a`. -/
theorem swap01_toBinary {a b : Nat} (hab : a ≠ b) (k : Nat) :
    swap01 (toBinary a b k) = toBinary b a k := by
  have s0 : swap01 0 = 1 := rfl
  have s1 : swap01 1 = 0 := rfl
  have s2 : swap01 (k + 2) = k + 2 := by
    unfold swap01
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  unfold toBinary
  by_cases ha : k = a
  · have hb : ¬ k = b := fun h => hab (ha.symm.trans h)
    rw [ite_eq_left ha, ite_eq_right hb, ite_eq_left ha, s0]
  · rw [ite_eq_right ha]
    by_cases hb : k = b
    · rw [ite_eq_left hb, ite_eq_left hb, s1]
    · rw [ite_eq_right hb, ite_eq_right hb, ite_eq_right ha, s2]

/-! ## The translated word -/

theorem eval_anyOf_sides {p : Nat} (f : Side → Fm p) (w : Word) (env : Env p) :
    (Fm.anyOf (allSides.map f)).eval w env ↔ ∃ s, (f s).eval w env := by
  rw [Fm.eval_anyOf]
  constructor
  · rintro ⟨h, hh, hev⟩
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hh
    exact ⟨s, hev⟩
  · rintro ⟨s, hs⟩
    exact ⟨f s, List.mem_map_of_mem (mem_allSides s), hs⟩

/-- The length of the translated word, in terms of the length `n` of the word. -/
def transBound : NumExpr 1 :=
  .add (.mul (.const 2)
    (pairE (pairE (.var 0) (.var 0)) (pairE (.const 3) (.add (.var 0) (.const 2))))) (.const 2)

/-- The bit `j` of the translated word: an image of a cell of the set, or an image of a mark
with the renamed color. -/
def transF (g : Sym8) (av bv ah bh : Nat) : Fm 2 :=
  .or
    (Fm.ex2 (.add (.var 1) (.const 1))
      (.and (Fm.eq (.var 2) (.mul (.const 2)
          (pairE (symXE g (.add (.var 3) (.const 1)) (.var 1) (.var 0))
            (symYE g (.add (.var 3) (.const 1)) (.var 1) (.var 0)))))
        (inSF (.var 3) (.var 1) (.var 0))))
    (Fm.ex2 (.add (.var 1) (.const 1))
      (.ex (.add (.var 3) (.const 3))
        (.ex (.var 4)
          (Fm.anyOf (allSides.map fun d =>
            .and (renF (renPair av bv ah bh (g.side d)).1 (renPair av bv ah bh (g.side d)).2
                (.var 0) (.var 1))
              (.and (Fm.eq (.var 4) (markPosE (symXE g (.add (.var 5) (.const 1)) (.var 3) (.var 2))
                  (symYE g (.add (.var 5) (.const 1)) (.var 3) (.var 2)) (g.side d) (.var 1)))
                (markF (.var 5) (.var 3) (.var 2) d (.var 0))))))))

theorem eval_transF (g : Sym8) (av bv ah bh : Nat) (u : Word) (j n : Nat) :
    (transF g av bv ah bh).eval u (extend j (fun _ => n)) ↔
      (∃ x, x < n + 1 ∧ ∃ y, y < n + 1 ∧
        j = 2 * pair (symX g (n + 1) x y) (symY g (n + 1) x y) ∧ InSW u n x y) ∨
      (∃ x, x < n + 1 ∧ ∃ y, y < n + 1 ∧ ∃ k', k' < n + 3 ∧ ∃ k, k < n ∧ ∃ d,
        toBinary (renPair av bv ah bh (g.side d)).1 (renPair av bv ah bh (g.side d)).2 k = k' ∧
        j = markPos (symX g (n + 1) x y) (symY g (n + 1) x y) (g.side d) k' ∧
        MarkW u n x y d k) := by
  simp only [transF, Fm.eval_or, Fm.eval_ex2, Fm.eval_ex, Fm.eval_and, Fm.eval_eq,
    eval_anyOf_sides, eval_renF, eval_markF, eval_markPosE, eval_symXE, eval_symYE,
    eval_inSF, eval_pairE, NumExpr.eval, extend_zero, extend_at_one, extend_at_two,
    extend_at_three, extend_at_four, extend_at_five]

/-- **The translated word**: the instance of `u` under the symmetry `g` (with the offset
`|u| + 1`) and the renamings `toBinary av bv` and `toBinary ah bh`. -/
def translate (g : Sym8) (av bv ah bh : Nat) (u : Word) : Word :=
  parStep transBound (transF g av bv ah bh) u

theorem polyTime_translate (g : Sym8) (av bv ah bh : Nat) :
    PolyTime (translate g av bv ah bh) :=
  polyTime_parStep _ _

theorem translate_bit (g : Sym8) (av bv ah bh : Nat) (u : Word) (j : Nat) :
    (translate g av bv ah bh u)[j]? = some true ↔
      j < 2 * pair (pair u.length u.length) (pair 3 (u.length + 2)) + 2 ∧
        (transF g av bv ah bh).eval u (extend j (fun _ => u.length)) := by
  unfold translate
  rw [parStep_eq_true]
  rfl

theorem markPos_lt_bound {n x y k : Nat} (s : Side) (hx : x ≤ n + 1) (hy : y ≤ n + 1)
    (hk : k ≤ n + 2) :
    markPos x y s k < 2 * pair (pair (n + 1) (n + 1)) (pair 3 (n + 2)) + 2 := by
  have h1 := pairNat_mono hx hy
  have h2 := pairNat_mono (index_le s) hk
  have h3 := pairNat_mono h1 h2
  unfold markPos
  omega

section Translate

variable (g : Sym8) (av bv ah bh : Nat) (u : Word)

/-- The grid map of the translation. -/
def transMap : GridMap := g.toGridMap ((u.length + 1 : Nat) : Int)

/-- The cells of the translated word are the images of the cells of `u`. -/
theorem wordCells_translate (c' : Cell) :
    wordCells (translate g av bv ah bh u) c' ↔ setImg (transMap g u) (wordCells u) c' := by
  have hR := reads_self u
  constructor
  · rintro ⟨h1, h2, hbit⟩
    rw [translate_bit, eval_transF] at hbit
    obtain ⟨-, ⟨x, hx, y, hy, hj, hin⟩ | ⟨x, -, y, -, k', -, k, -, d, -, hj, -⟩⟩ := hbit
    · have hcell := (hR.cell x y).mp hin
      obtain ⟨e1, e2⟩ := pairNat_inj (by omega : pair c'.1.toNat c'.2.toNat =
        pair (symX g (u.length + 1) x y) (symY g (u.length + 1) x y))
      have hc' : c' = (((symX g (u.length + 1) x y : Nat) : Int),
          ((symY g (u.length + 1) x y : Nat) : Int)) := by
        obtain ⟨a, b⟩ := c'
        simp only at h1 h2 e1 e2
        refine Prod.ext ?_ ?_ <;> simp only <;> omega
      unfold setImg transMap
      rw [hc', ← sym8_cell_natCast g (by omega) (by omega), Sym8.toGridMap_cellInv]
      have := (g.toGridMap ((u.length + 1 : Nat) : Int)).cellInv_cell ((x : Int), (y : Int))
      rw [Sym8.toGridMap_cellInv, Sym8.toGridMap_cell] at this
      rw [this]
      exact hcell
    · unfold markPos at hj
      omega
  · intro h
    unfold setImg at h
    obtain ⟨x, y, hxy, hx1, hy1, hx, hy⟩ := exists_natCell h
    rw [hxy] at h
    have hc' : c' = (transMap g u).cell ((x : Int), (y : Int)) := by
      rw [← hxy, GridMap.cell_cellInv]
    unfold transMap at hc'
    rw [Sym8.toGridMap_cell, sym8_cell_natCast g (by omega) (by omega)] at hc'
    subst hc'
    obtain ⟨b1, b2, b3, b4⟩ := symXY_bound g hx1 (Nat.le_of_lt hx) hy1 (Nat.le_of_lt hy)
    refine ⟨by simp only; omega, by simp only; omega, ?_⟩
    simp only [Int.toNat_natCast]
    rw [translate_bit, eval_transF]
    refine ⟨?_, Or.inl ⟨x, by omega, y, by omega, rfl, (hR.cell x y).mpr h⟩⟩
    have := pairNat_mono (Nat.le_add_right (pair u.length u.length) 0)
      (Nat.le_refl (pair 3 (u.length + 2)))
    have h5 := pairNat_mono b2 b4
    have h6 := pair_ge (pair u.length u.length) (pair 3 (u.length + 2))
    omega

/-- The marks of the translated word at the image of a cell of `u`: the renamed marks of `u`
on the corresponding side. -/
theorem wordMarks_translate {x y : Nat} (hc : wordCells u ((x : Int), (y : Int))) (d : Side)
    (k' : Nat) :
    wordMarks (translate g av bv ah bh u) ((transMap g u).cell ((x : Int), (y : Int))) (g.side d) k' ↔
      ∃ k, wordMarks u ((x : Int), (y : Int)) d k ∧
        (binMap av bv ah bh).on (g.side d) k = k' := by
  have hR := reads_self u
  obtain ⟨hx1, hy1⟩ := one_le_of_wordCells hc
  obtain ⟨-, hx, -, hy⟩ := wordCells_bound u _ hc
  simp only at hx hy
  have hx' : x < u.length := by omega
  have hy' : y < u.length := by omega
  unfold transMap
  rw [Sym8.toGridMap_cell, sym8_cell_natCast g (by omega) (by omega), wordMarks_natCast,
    translate_bit, eval_transF, binMap_on]
  obtain ⟨b1, b2, b3, b4⟩ := symXY_bound g hx1 (Nat.le_of_lt hx') hy1 (Nat.le_of_lt hy')
  constructor
  · rintro ⟨-, ⟨x₀, -, y₀, -, hj, -⟩ | ⟨x₀, hx₀, y₀, hy₀, k'', hk'', k, hk, d₀, hren, hj, hmark⟩⟩
    · unfold markPos at hj
      omega
    · obtain ⟨e1, e2, e3, rfl⟩ := markPos_inj hj
      obtain ⟨rfl, rfl⟩ := symXY_inj g (by omega) (by omega) hx₀ hy₀ e1 e2
      have hd : d = d₀ := (g.toGridMap 0).side_injective e3
      subst hd
      exact ⟨k, (hR.mark x y d k).mp hmark, hren⟩
  · rintro ⟨k, hk, hren⟩
    have hklt := lt_length_of_wordMarks hk
    have hle := toBinary_le_add (renPair av bv ah bh (g.side d)).1
      (renPair av bv ah bh (g.side d)).2 k
    rw [hren] at hle
    refine ⟨?_, Or.inr ⟨x, by omega, y, by omega, k', by omega, k, hklt, d, hren, rfl,
      (hR.mark x y d k).mpr hk⟩⟩
    have := markPos_lt_bound (n := u.length) (g.side d) (by omega : symX g (u.length + 1) x y ≤ u.length + 1)
      (by omega : symY g (u.length + 1) x y ≤ u.length + 1) (by omega : k' ≤ u.length + 2)
    have h1 := pairNat_mono (Nat.le_succ u.length) (Nat.le_succ u.length)
    have h2 := pairNat_mono h1 (Nat.le_refl (pair 3 (u.length + 2)))
    have h3 := pairNat_mono (pairNat_mono b2 b4) (pairNat_mono (index_le (g.side d)) (by omega :
      k' ≤ u.length + 2))
    unfold markPos
    omega

end Translate

end Tiling.Wang4
