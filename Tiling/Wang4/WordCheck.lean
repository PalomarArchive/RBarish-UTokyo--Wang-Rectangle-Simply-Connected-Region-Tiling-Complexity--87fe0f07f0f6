module

public import Tiling.Wang4.WordRead
public import Tiling.Poly.Logic
import Lean.Elab.Tactic.Omega

/-!
# Polynomial-time tests on words: the frame, and a condition on every cell

Two tests that every algorithm for a tiling problem on words uses.

* **The frame** (`inP_frameOK`). The words whose frame is well formed (every boundary edge
  has exactly one marked color) form a language in P: a single universal formula over the
  quadruples `(x, y, k, k')` checks that a boundary edge of the cell `(x, y)` has a marked
  color and that the colors `k` and `k'` are not both marked unless they are equal.
* **A condition on every cell** (`inP_of_cellCheck`). An algorithm computes a relation by the
  stage of a monotone rule behind the input word, which is first padded with `m` zeros so that
  numbers below `m` (for example the positions of the tiles in a list) are admissible
  coordinates of the relation (`relWord`). If the yes-instances are the words on which a
  formula `ok` holds for every cell of the set, the language is in P.

Positions of bitmaps are decoded into pairs and quadruples of coordinates by `exists_idx2` and
`exists_idx4`.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Decoding positions -/

theorem pos_of_lt_mul {W j k : Nat} (h : j < k * W) : 0 < W := by
  rcases Nat.eq_zero_or_pos W with hW | hW
  · subst hW; rw [Nat.mul_zero] at h; omega
  · exact hW

/-- Every number below `W²` is the position of a pair of numbers below `W`. -/
theorem exists_idx2 {W j : Nat} (h : j < W * W) : ∃ a b, a < W ∧ b < W ∧ j = idx2 W a b := by
  have hW := pos_of_lt_mul h
  refine ⟨j / W, j % W, (Nat.div_lt_iff_lt_mul hW).mpr h, Nat.mod_lt _ hW, ?_⟩
  unfold idx2
  exact (Nat.div_add_mod' j W).symm

/-- Every number below `W⁴` is the position of a quadruple of numbers below `W`. -/
theorem exists_idx4 {W j : Nat} (h : j < W * W * W * W) :
    ∃ a b c d, a < W ∧ b < W ∧ c < W ∧ d < W ∧ j = idx4 W a b c d := by
  have hW := pos_of_lt_mul h
  have h1 : j / W < W * W * W := (Nat.div_lt_iff_lt_mul hW).mpr h
  have h2 : j / W / W < W * W := (Nat.div_lt_iff_lt_mul hW).mpr h1
  refine ⟨j / W / W / W, j / W / W % W, j / W % W, j % W, (Nat.div_lt_iff_lt_mul hW).mpr h2,
    Nat.mod_lt _ hW, Nat.mod_lt _ hW, Nat.mod_lt _ hW, ?_⟩
  unfold idx4
  rw [Nat.div_add_mod' (j / W / W) W, Nat.div_add_mod' (j / W) W, Nat.div_add_mod' j W]

/-! ## Finite conjunctions and disjunctions -/

theorem eval_allOf_sides {m : Nat} (f : Side → Fm m) (w : Word) (env : Env m) :
    (Fm.allOf (allSides.map f)).eval w env ↔ ∀ s, (f s).eval w env := by
  rw [Fm.eval_allOf]
  constructor
  · intro h s; exact h _ (List.mem_map_of_mem (mem_allSides s))
  · intro h g hg
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hg
    exact h s

theorem eval_anyOf_range {m : Nat} (f : Nat → Fm m) (k : Nat) (w : Word) (env : Env m) :
    (Fm.anyOf ((List.range k).map f)).eval w env ↔ ∃ i, i < k ∧ (f i).eval w env := by
  rw [Fm.eval_anyOf]
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    exact ⟨i, List.mem_range.mp hi, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨f i, List.mem_map_of_mem (List.mem_range.mpr hi), h⟩

/-! ## The frame -/

/-- The condition of a well-formed frame for the cell `(x, y)`, the side `s` and the colors
`k` and `k'`, read in the word `w` below `n`. -/
def FrameSideW (w : Word) (n x y k k' : Nat) (s : Side) : Prop :=
  OutSW w n x y ∨ InSW w n (nbX s x) (nbY s y) ∨
    ((∃ i, i < n + 1 ∧ MarkW w n x y s i) ∧
      (¬ MarkW w n x y s k ∨ ¬ MarkW w n x y s k' ∨ k = k'))

/-- The formula of `FrameSideW`. -/
def frameSideF {m : Nat} (n x y k k' : NumExpr m) (s : Side) : Fm m :=
  .or (outSF n x y) (.or (inSF n (nbXE s x) (nbYE s y))
    (.and (.ex (.add n (.const 1)) (markF n.lift x.lift y.lift s (.var 0)))
      (.or (notMarkF n x y s k) (.or (notMarkF n x y s k') (Fm.eq k k')))))

theorem eval_frameSideF {m : Nat} (w : Word) (n x y k k' : NumExpr m) (s : Side)
    (env : Env m) :
    (frameSideF n x y k k' s).eval w env ↔
      FrameSideW w (n.eval env) (x.eval env) (y.eval env) (k.eval env) (k'.eval env) s := by
  simp only [frameSideF, FrameSideW, Fm.eval_or, Fm.eval_and, Fm.eval_ex, eval_outSF,
    eval_inSF, eval_nbXE, eval_nbYE, eval_markF, eval_notMarkF, Fm.eval_eq, NumExpr.eval,
    NumExpr.eval_lift, extend_zero]

/-- The formula of the frame test, at the position `j` of a quadruple `(x, y, k, k')`. -/
def frameOKF : Fm 2 :=
  Fm.ex4 (.add (.var 1) (.const 1))
    (.and (Fm.eq (.var 4) (idx4E (.add (.var 5) (.const 1)) (.var 3) (.var 2) (.var 1) (.var 0)))
      (Fm.allOf (allSides.map (frameSideF (.var 5) (.var 3) (.var 2) (.var 1) (.var 0)))))

theorem eval_frameOKF (w : Word) (j n : Nat) :
    frameOKF.eval w (extend j (fun _ => n)) ↔
      ∃ x, x < n + 1 ∧ ∃ y, y < n + 1 ∧ ∃ k, k < n + 1 ∧ ∃ k', k' < n + 1 ∧
        j = idx4 (n + 1) x y k k' ∧ ∀ s, FrameSideW w n x y k k' s := by
  simp only [frameOKF, Fm.eval_ex4, Fm.eval_and, Fm.eval_eq, eval_idx4E, eval_allOf_sides,
    eval_frameSideF, NumExpr.eval, extend_zero, extend_at_one, extend_at_two, extend_at_three,
    extend_at_four, extend_at_five]

/-- The frame test as a universal statement over the quadruples of numbers at most the length
of the word. -/
theorem frameOK_iff_forall (u : Word) :
    FrameOK u ↔ ∀ j, j < quads u.length → frameOKF.eval u (extend j (fun _ => u.length)) := by
  have hR := reads_self u
  constructor
  · intro hF j hj
    unfold quads at hj
    obtain ⟨x, y, k, k', hx, hy, hk, hk', rfl⟩ := exists_idx4 hj
    rw [eval_frameOKF]
    refine ⟨x, hx, y, hy, k, hk, k', hk', rfl, fun s => ?_⟩
    by_cases hin : InSW u u.length x y
    · have hc := (hR.cell x y).mp hin
      obtain ⟨h1, h2⟩ := one_le_of_wordCells hc
      by_cases hnb : InSW u u.length (nbX s x) (nbY s y)
      · exact Or.inr (Or.inl hnb)
      · have hn : ¬ wordCells u (neighbor ((x : Int), (y : Int)) s) :=
          fun h => hnb ((hR.cell_neighbor s h1 h2).mpr h)
        obtain ⟨⟨k₀, hk₀⟩, huniq⟩ := hF _ s hc hn
        refine Or.inr (Or.inr ⟨⟨k₀, by have := lt_length_of_wordMarks hk₀; omega,
          (hR.mark x y s k₀).mpr hk₀⟩, ?_⟩)
        by_cases m1 : MarkW u u.length x y s k
        · by_cases m2 : MarkW u u.length x y s k'
          · exact Or.inr (Or.inr (huniq k k' ((hR.mark x y s k).mp m1) ((hR.mark x y s k').mp m2)))
          · exact Or.inr (Or.inl m2)
        · exact Or.inl m1
    · exact Or.inl ((outSW_iff_not _ _ _ _).mpr hin)
  · intro h c s hc hn
    obtain ⟨x, y, rfl, hx1, hy1, hx, hy⟩ := exists_natCell hc
    have hin : InSW u u.length x y := (hR.cell x y).mpr hc
    have hnb : ¬ InSW u u.length (nbX s x) (nbY s y) :=
      fun h' => hn ((hR.cell_neighbor s hx1 hy1).mp h')
    -- the condition at the quadruple `(x, y, k, k')`
    have at_quad : ∀ k k', k < u.length + 1 → k' < u.length + 1 →
        FrameSideW u u.length x y k k' s := by
      intro k k' hk hk'
      have hj := idx4_lt (W := u.length + 1) (a := x) (b := y) (c := k) (d := k') (by omega)
        (by omega) hk hk'
      have := h _ (by unfold quads; exact hj)
      rw [eval_frameOKF] at this
      obtain ⟨x', -, y', hy', k₁, hk₁, k₂, hk₂, he, hall⟩ := this
      obtain ⟨rfl, rfl, rfl, rfl⟩ := idx4_inj (W := u.length + 1) (b := y) (c := k) (d := k')
        (b' := y') (c' := k₁) (d' := k₂) (by omega) hk hk' hy' hk₁ hk₂ he
      exact hall s
    have third : ∀ k k', k < u.length + 1 → k' < u.length + 1 →
        (∃ i, i < u.length + 1 ∧ MarkW u u.length x y s i) ∧
          (¬ MarkW u u.length x y s k ∨ ¬ MarkW u u.length x y s k' ∨ k = k') := by
      intro k k' hk hk'
      rcases at_quad k k' hk hk' with h1 | h1 | h1
      · exact absurd hin ((outSW_iff_not _ _ _ _).mp h1)
      · exact absurd h1 hnb
      · exact h1
    refine ⟨?_, fun k k' hk hk' => ?_⟩
    · obtain ⟨⟨i, -, hi⟩, -⟩ := third 0 0 (by omega) (by omega)
      exact ⟨i, (hR.mark x y s i).mp hi⟩
    · have h1 := lt_length_of_wordMarks hk
      have h2 := lt_length_of_wordMarks hk'
      rcases (third k k' (by omega) (by omega)).2 with m | m | m
      · exact absurd ((hR.mark x y s k).mpr hk) m
      · exact absurd ((hR.mark x y s k').mpr hk') m
      · exact m

/-- **The frame test is in P.** -/
theorem inP_frameOK : InP FrameOK :=
  inP_of_forall_formula (quadsE (.var 0)) frameOKF (fun u => by
    rw [frameOK_iff_forall]
    rfl)

/-! ## A condition on every cell, after a stage -/

/-- The word `u`, padded with `m` zeros, followed by the bitmap of the relation that is the
closure of the rule `body`. -/
def relWord (m : Nat) (body : Fm 5) (u : Word) : Word := relStage body (pad (.const m) u)

theorem polyTime_relWord (m : Nat) (body : Fm 5) : PolyTime (relWord m body) := by
  have h : PolyTime (fun u => relStage body (pad (.const m) u)) :=
    polyTime_comp (polyTime_relStage body) (polyTime_pad _)
  exact h

/-- The word of a stage reads the input. -/
theorem reads_relWord (m : Nat) (body : Fm 5) (u : Word) :
    Reads u (relWord m body u) (pad (.const m) u).length :=
  reads_pad _ u (staged_relStage body _).extends

/-- The variables of a condition on a cell inside the cell test. -/
def okRen : Fin 3 → Fin 5 := fun i => ⟨i.val, by omega⟩

theorem extend_okRen (y x n j len : Nat) :
    (fun i => extend y (extend x (extend n (extend j (fun _ => len)))) (okRen i)) =
      extend y (extend x (fun _ => n)) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

/-- The cell test: at the position `j` of a pair `(x, y)`, the cell `(x, y)` is outside the
set or satisfies `ok`, a formula in the variables `y`, `x` and `n` (the variables `0`, `1`,
`2`), where `n` is the length of the padded input. -/
def cellCheckF (ok : Fm 3) : Fm 2 :=
  Fm.exLen quadsM (.var 1)
    (.or (.le (.mul (.add (.var 0) (.const 1)) (.add (.var 0) (.const 1))) (.var 1))
      (Fm.ex2 (.add (.var 0) (.const 1))
        (.and (Fm.eq (.var 3) (idx2E (.add (.var 2) (.const 1)) (.var 1) (.var 0)))
          (.or (outSF (.var 2) (.var 1) (.var 0)) (ok.rename okRen)))))

theorem le_quads (n : Nat) : (n + 1) * (n + 1) ≤ quads n := by
  unfold quads
  have h : 1 ≤ (n + 1) * (n + 1) := Nat.mul_pos (by omega) (by omega)
  have := Nat.mul_le_mul_left ((n + 1) * (n + 1)) h
  rw [Nat.mul_one, ← Nat.mul_assoc] at this
  exact this

/-- **A condition on every cell is decided in polynomial time.** If the yes-instances are the
words `u` such that every cell of `u` satisfies the formula `ok` on the word of the stage of a
relation (behind `u` padded with `m` zeros), the language is in P. -/
theorem inP_of_cellCheck (m : Nat) (body : Fm 5) (ok : Fm 3) {P : Word → Prop}
    (hP : ∀ u, P u ↔ ∀ x y : Nat, x ≤ (pad (.const m) u).length →
      y ≤ (pad (.const m) u).length → InSW (relWord m body u) (pad (.const m) u).length x y →
      ok.eval (relWord m body u) (extend y (extend x (fun _ => (pad (.const m) u).length)))) :
    InP P := by
  have hL : InP (fun w : Word => ∀ j, j < w.length →
      (cellCheckF ok).eval w (extend j (fun _ => w.length))) :=
    inP_of_forall_formula (.var 0) (cellCheckF ok) (fun _ => Iff.rfl)
  refine InP.congr (InP.comp hL (polyTime_relWord m body)) (fun u => ?_)
  rw [hP u]
  generalize hv : pad (.const m) u = v
  have hw : relWord m body u = relStage body v := by rw [← hv]; rfl
  rw [hw]
  generalize hn : v.length = n
  have hlen : (relStage body v).length = n + quadsM.eval (fun _ => n) := by
    rw [length_relStage, hn]; rfl
  have hq := le_quads n
  have key : ∀ j, (cellCheckF ok).eval (relStage body v)
      (extend j (fun _ => (relStage body v).length)) ↔
      ((n + 1) * (n + 1) ≤ j ∨ ∃ x, x < n + 1 ∧ ∃ y, y < n + 1 ∧ j = idx2 (n + 1) x y ∧
        (OutSW (relStage body v) n x y ∨
          ok.eval (relStage body v) (extend y (extend x (fun _ => n))))) := by
    intro j
    unfold cellCheckF
    rw [Fm.eval_exLen monoSize_quadsM _ _ _ _ (by simp only [NumExpr.eval, extend_at_one]; exact hlen)]
    simp only [Fm.eval_or, Fm.eval_le, Fm.eval_ex2, Fm.eval_and, Fm.eval_eq, eval_idx2E,
      eval_outSF, Fm.eval_rename, extend_okRen, NumExpr.eval, extend_zero, extend_at_one,
      extend_at_two, extend_at_three]
  constructor
  · intro h x y hx hy hin
    have hj : idx2 (n + 1) x y < (n + 1) * (n + 1) := idx2_lt (by omega) (by omega)
    have hj' : idx2 (n + 1) x y < (relStage body v).length := by
      rw [hlen]
      show _ < n + quads n
      omega
    have := (key _).mp (h _ hj')
    rcases this with h1 | ⟨x', hx', y', hy', he, h2⟩
    · omega
    · obtain ⟨rfl, rfl⟩ := idx2_inj (W := n + 1) (a := x) (b := y) (a' := x') (b' := y')
        (by omega) hy' he
      rcases h2 with h2 | h2
      · exact absurd hin ((outSW_iff_not _ _ _ _).mp h2)
      · exact h2
  · intro h j _
    rw [key]
    by_cases hj : (n + 1) * (n + 1) ≤ j
    · exact Or.inl hj
    · obtain ⟨x, y, hx, hy, rfl⟩ := exists_idx2 (Nat.lt_of_not_le hj)
      refine Or.inr ⟨x, hx, y, hy, rfl, ?_⟩
      by_cases hin : InSW (relStage body v) n x y
      · exact Or.inr (h x y (by omega) (by omega) hin)
      · exact Or.inl ((outSW_iff_not _ _ _ _).mpr hin)

end Tiling.Wang4
