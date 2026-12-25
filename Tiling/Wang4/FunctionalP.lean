module

public import Tiling.Wang4.WordCheck
public import Tiling.Poly.RegionTest
import Lean.Elab.Tactic.Omega

/-!
# A functional side, and a constant side: the tiling problem is in P

Let the side `d` be functional for the list `T` of tiles, and let `e` be the next side. The
algorithm of the derived colors and of the surviving candidates (`ColR`, `SurvR`) is computed
by one stage of a monotone rule on the input word, padded with `|T|` zeros. The relation of the
stage holds the quadruples `(x, y, j, 0)` of the derived colors (the tile at the position `j`
of `T` has the derived color on the side `d` of the cell `(x, y)`) and the quadruples
`(x, y, j, 1)` of the surviving candidates (`functionalBody`). The rule is written with finite
disjunctions over the positions of the tiles, so that it needs no quantifier.

* The relation of the stage is exactly the set of these facts (`functional_exact`).
* A word is a yes-instance exactly if its set of cells is a region, its frame is well formed,
  and every cell has a surviving candidate (`functional_check_iff`).
* Hence **the tiling problem of a set of tiles with a functional side is in P**
  (`wangTiling_inP_of_functional`), and in particular **the tiling problem of a set of tiles
  with one color on some side is in P** (`wangTiling_inP_of_constant_side`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Ranks of the cells of a word -/

/-- A rank of the cells of a word that decreases toward the side `s`. -/
def wordRank (u : Word) (s : Side) (c : Cell) : Nat := (sideCoord s c + u.length).toNat

theorem wordRank_lt (u : Word) (s : Side) {c : Cell} (h : wordCells u c) :
    wordRank u s c < 2 * u.length := by
  have := wordCells_bound u c h
  unfold wordRank
  cases s <;> simp only [sideCoord] <;> omega

theorem wordRank_neighbor (u : Word) (s : Side) {c : Cell} (h : wordCells u c)
    (hn : wordCells u (neighbor c s)) : wordRank u s (neighbor c s) < wordRank u s c := by
  have h1 := wordCells_bound u c h
  have h2 := wordCells_bound u _ hn
  have e := sideCoord_neighbor s c
  unfold wordRank
  rw [e]
  cases s <;> simp only [sideCoord, neighbor] at h1 h2 ⊢ <;> omega

/-! ## Formulas -/

section Formulas

variable {p : Nat}

/-- The bit of the quadruple `(x, y, j, ph)` of the relation. -/
def relBitF (n x y : NumExpr p) (j ph : Nat) : Fm p :=
  Fm.one (cposE n x y (.const j) (.const ph))

@[simp] theorem eval_relBitF (w : Word) (n x y : NumExpr p) (j ph : Nat) (env : Env p) :
    (relBitF n x y j ph).eval w env ↔ CBit w (n.eval env) (x.eval env) (y.eval env) j ph := by
  simp only [relBitF, Fm.eval_one, eval_cposE, NumExpr.eval]
  rfl

/-- Some tile with the color `a` on the side `d` has the bit of a derived color at `(x, y)`. -/
def ColAtW (T : List WangTile) (d : Side) (w : Word) (n x y a : Nat) : Prop :=
  ∃ j, j < T.length ∧ (tileAt T j).color d = a ∧ CBit w n x y j 0

/-- The formula of `ColAtW`. -/
def colAtF (T : List WangTile) (d : Side) (n x y : NumExpr p) (a : Nat) : Fm p :=
  Fm.anyOf ((List.range T.length).map fun j =>
    .and (Fm.ofBool (decide ((tileAt T j).color d = a))) (relBitF n x y j 0))

theorem eval_colAtF (T : List WangTile) (d : Side) (w : Word) (n x y : NumExpr p) (a : Nat)
    (env : Env p) :
    (colAtF T d n x y a).eval w env ↔ ColAtW T d w (n.eval env) (x.eval env) (y.eval env) a := by
  simp only [colAtF, eval_anyOf_range, Fm.eval_and, Fm.eval_ofBool, decide_eq_true_eq,
    eval_relBitF]
  rfl

/-- The rule of the derived colors at `(x, y)` for the tile position `j`. -/
def ColRuleW (T : List WangTile) (d : Side) (w : Word) (n x y j : Nat) : Prop :=
  InSW w n x y ∧
    ((OutSW w n (nbX d x) (nbY d y) ∧ MarkW w n x y d ((tileAt T j).color d)) ∨
      (InSW w n (nbX d x) (nbY d y) ∧
        ∃ i, i < T.length ∧ (tileAt T i).color d.opposite = (tileAt T j).color d ∧
          (∀ s, LocalSideW T w n (nbX d x) (nbY d y) (tileAt T i) s) ∧
          ColAtW T d w n (nbX d x) (nbY d y) ((tileAt T i).color d)))

/-- The formula of `ColRuleW`. -/
def colRuleF (T : List WangTile) (d : Side) (n x y : NumExpr p) (j : Nat) : Fm p :=
  .and (inSF n x y)
    (.or (.and (outSF n (nbXE d x) (nbYE d y)) (markF n x y d (.const ((tileAt T j).color d))))
      (.and (inSF n (nbXE d x) (nbYE d y))
        (Fm.anyOf ((List.range T.length).map fun i =>
          .and (Fm.ofBool (decide ((tileAt T i).color d.opposite = (tileAt T j).color d)))
            (.and (localF T n (nbXE d x) (nbYE d y) (tileAt T i))
              (colAtF T d n (nbXE d x) (nbYE d y) ((tileAt T i).color d)))))))

theorem eval_colRuleF (T : List WangTile) (d : Side) (w : Word) (n x y : NumExpr p) (j : Nat)
    (env : Env p) :
    (colRuleF T d n x y j).eval w env ↔
      ColRuleW T d w (n.eval env) (x.eval env) (y.eval env) j := by
  simp only [colRuleF, ColRuleW, Fm.eval_and, Fm.eval_or, eval_inSF, eval_outSF, eval_nbXE,
    eval_nbYE, eval_markF, NumExpr.eval, eval_anyOf_range, Fm.eval_ofBool, decide_eq_true_eq,
    eval_localF, eval_colAtF]

/-- The rule of the surviving candidates at `(x, y)` for the tile position `j`. -/
def SurvRuleW (T : List WangTile) (d e : Side) (w : Word) (n x y j : Nat) : Prop :=
  InSW w n x y ∧ (∀ s, LocalSideW T w n x y (tileAt T j) s) ∧
    ColAtW T d w n x y ((tileAt T j).color d) ∧
    (OutSW w n (nbX d.opposite x) (nbY d.opposite y) ∨
      (InSW w n (nbX d.opposite x) (nbY d.opposite y) ∧
        ColAtW T d w n (nbX d.opposite x) (nbY d.opposite y) ((tileAt T j).color d.opposite))) ∧
    (OutSW w n (nbX e x) (nbY e y) ∨
      (InSW w n (nbX e x) (nbY e y) ∧
        ∃ i, i < T.length ∧ (tileAt T i).color e.opposite = (tileAt T j).color e ∧
          CBit w n (nbX e x) (nbY e y) i 1))

/-- The formula of `SurvRuleW`. -/
def survRuleF (T : List WangTile) (d e : Side) (n x y : NumExpr p) (j : Nat) : Fm p :=
  .and (inSF n x y)
    (.and (localF T n x y (tileAt T j))
      (.and (colAtF T d n x y ((tileAt T j).color d))
        (.and
          (.or (outSF n (nbXE d.opposite x) (nbYE d.opposite y))
            (.and (inSF n (nbXE d.opposite x) (nbYE d.opposite y))
              (colAtF T d n (nbXE d.opposite x) (nbYE d.opposite y)
                ((tileAt T j).color d.opposite))))
          (.or (outSF n (nbXE e x) (nbYE e y))
            (.and (inSF n (nbXE e x) (nbYE e y))
              (Fm.anyOf ((List.range T.length).map fun i =>
                .and (Fm.ofBool (decide ((tileAt T i).color e.opposite = (tileAt T j).color e)))
                  (relBitF n (nbXE e x) (nbYE e y) i 1))))))))

theorem eval_survRuleF (T : List WangTile) (d e : Side) (w : Word) (n x y : NumExpr p) (j : Nat)
    (env : Env p) :
    (survRuleF T d e n x y j).eval w env ↔
      SurvRuleW T d e w (n.eval env) (x.eval env) (y.eval env) j := by
  simp only [survRuleF, SurvRuleW, Fm.eval_and, Fm.eval_or, eval_inSF, eval_outSF, eval_nbXE,
    eval_nbYE, eval_anyOf_range, Fm.eval_ofBool, decide_eq_true_eq, eval_localF, eval_colAtF,
    eval_relBitF]

end Formulas

/-- The rule of the stage of the algorithm for a functional side `d` with the adjacent side `e`.
Its variables are the phase (`0` for the derived colors, `1` for the survivors), the position
of a tile, the coordinates `y` and `x`, and the length `n` of the padded word. -/
def functionalBody (T : List WangTile) (d e : Side) : Fm 5 :=
  .or (.and (Fm.eq (.var 0) (.const 0)) (Fm.anyOf ((List.range T.length).map fun j =>
        .and (Fm.eq (.var 1) (.const j)) (colRuleF T d (.var 4) (.var 3) (.var 2) j))))
    (.and (Fm.eq (.var 0) (.const 1)) (Fm.anyOf ((List.range T.length).map fun j =>
        .and (Fm.eq (.var 1) (.const j)) (survRuleF T d e (.var 4) (.var 3) (.var 2) j))))

theorem eval_functionalBody (T : List WangTile) (d e : Side) (w : Word) (a b c ph n : Nat) :
    (functionalBody T d e).eval w (extend ph (extend c (extend b (extend a (fun _ => n))))) ↔
      (ph = 0 ∧ c < T.length ∧ ColRuleW T d w n a b c) ∨
        (ph = 1 ∧ c < T.length ∧ SurvRuleW T d e w n a b c) := by
  simp only [functionalBody, Fm.eval_or, Fm.eval_and, Fm.eval_eq, eval_anyOf_range,
    eval_colRuleF, eval_survRuleF, NumExpr.eval, extend_zero, extend_at_one, extend_at_two,
    extend_at_three, extend_at_four]
  constructor
  · rintro (⟨h0, j, hj, rfl, h⟩ | ⟨h1, j, hj, rfl, h⟩)
    · exact Or.inl ⟨h0, hj, h⟩
    · exact Or.inr ⟨h1, hj, h⟩
  · rintro (⟨h0, hc, h⟩ | ⟨h1, hc, h⟩)
    · exact Or.inl ⟨h0, c, hc, rfl, h⟩
    · exact Or.inr ⟨h1, c, hc, rfl, h⟩

/-- The condition on a cell: some tile has the bit of a surviving candidate. -/
def functionalOk (T : List WangTile) : Fm 3 :=
  Fm.anyOf ((List.range T.length).map fun j => relBitF (.var 2) (.var 1) (.var 0) j 1)

/-! ## The relation of the stage -/

section Exact

variable (T : List WangTile) (d e : Side) (u : Word)

/-- The facts of the algorithm for the quadruple `(a, b, c, ph)`: the tile at the position `c`
has the derived color at `(a, b)` (phase `0`), or is a surviving candidate there (phase
`1`). -/
def FunSem (a b c ph : Nat) : Prop :=
  c < T.length ∧
    ((ph = 0 ∧ ColR T d (wordCells u) (frameOfWord u) ((a : Int), (b : Int))
        ((tileAt T c).color d)) ∨
      (ph = 1 ∧ SurvR T d (wordCells u) (frameOfWord u) e ((a : Int), (b : Int)) (tileAt T c)))

variable {T d e u}

theorem le_length_pad (m : Nat) (u : Word) : m ≤ (pad (.const m) u).length := by
  rw [length_pad]
  exact Nat.le_add_left _ _

/-- The facts read from the bits of the derived colors. -/
theorem colR_of_colAtW {w : Word} {n : Nat}
    (hs : ∀ a b c ph, a ≤ n → b ≤ n → c ≤ n → ph ≤ n → CBit w n a b c ph → FunSem T d e u a b c ph)
    {x y a : Nat} (hx : x ≤ n) (hy : y ≤ n) (hm : T.length ≤ n) (h : ColAtW T d w n x y a) :
    ColR T d (wordCells u) (frameOfWord u) ((x : Int), (y : Int)) a := by
  obtain ⟨j, hj, rfl, hbit⟩ := h
  rcases (hs x y j 0 hx hy (by omega) (by omega) hbit).2 with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · omega

/-- **The relation of the stage is the set of the facts of the algorithm.** -/
theorem functional_exact (hF : FrameOK u) {a b c ph : Nat}
    (ha : a ≤ (pad (.const T.length) u).length) (hb : b ≤ (pad (.const T.length) u).length)
    (hc : c ≤ (pad (.const T.length) u).length) (hph : ph ≤ (pad (.const T.length) u).length) :
    CBit (relWord T.length (functionalBody T d e) u) (pad (.const T.length) u).length a b c ph ↔
      FunSem T d e u a b c ph := by
  have hm := le_length_pad T.length u
  refine relStage_exact (functionalBody T d e) _ (FunSem T d e u) ?_ ?_ ha hb hc hph
  · -- soundness
    intro w hw hs a b c ph ha hb hc hph hbody
    have hR := reads_pad _ u hw.extends
    rw [eval_functionalBody] at hbody
    rcases hbody with ⟨rfl, hcl, hin, hrule⟩ | ⟨rfl, hcl, hin, hloc, hcol, hopp, hnext⟩
    · -- a derived color
      have hcell := (hR.cell a b).mp hin
      obtain ⟨h1, h2⟩ := one_le_of_wordCells hcell
      refine ⟨hcl, Or.inl ⟨rfl, ?_⟩⟩
      rcases hrule with ⟨hout, hmark⟩ | ⟨hnb, i, hi, hcond, hloc, hcolat⟩
      · have hn := (hR.out_neighbor d h1 h2).mp hout
        have := (wordMarks_iff_frameOfWord hF hcell hn _).mp ((hR.mark a b d _).mp hmark)
        rw [this]
        exact ColR.border hcell hn
      · have hncell := (hR.cell_neighbor d h1 h2).mp hnb
        obtain ⟨hx', hy'⟩ := lt_of_inSW hnb
        have hcolnb := colR_of_colAtW hs (by omega) (by omega) hm hcolat
        rw [← neighbor_natCast d h1 h2] at hcolnb
        have hlocnb : IsLocal T (wordCells u) (frameOfWord u) (neighbor ((a : Int), (b : Int)) d)
            (tileAt T i) := by
          rw [neighbor_natCast d h1 h2]
          rw [neighbor_natCast d h1 h2] at hncell
          exact (localW_iff hR hF hncell (tileAt_mem hi)).mp hloc
        have := ColR.step hcell hncell hcolnb hlocnb
        rwa [hcond] at this
    · -- a surviving candidate
      have hcell := (hR.cell a b).mp hin
      obtain ⟨h1, h2⟩ := one_le_of_wordCells hcell
      refine ⟨hcl, Or.inr ⟨rfl, ?_⟩⟩
      have hcand : IsCand T d (wordCells u) (frameOfWord u) ((a : Int), (b : Int)) (tileAt T c) := by
        refine ⟨hcell, (localW_iff hR hF hcell (tileAt_mem hcl)).mp hloc,
          colR_of_colAtW hs ha hb (by omega) hcol, fun hn => ?_⟩
        rcases hopp with hout | ⟨hnb, hcolat⟩
        · exact absurd hn ((hR.out_neighbor _ h1 h2).mp hout)
        · obtain ⟨hx', hy'⟩ := lt_of_inSW hnb
          have := colR_of_colAtW hs (by omega) (by omega) hm hcolat
          rwa [← neighbor_natCast _ h1 h2] at this
      rcases hnext with hout | ⟨hnb, i, hi, hcond, hbit⟩
      · exact SurvR.first hcand ((hR.out_neighbor e h1 h2).mp hout)
      · obtain ⟨hx', hy'⟩ := lt_of_inSW hnb
        rcases (hs _ _ i 1 (by omega) (by omega) (by omega) (by omega) hbit).2 with
          ⟨h, -⟩ | ⟨-, hsurv⟩
        · omega
        · rw [← neighbor_natCast e h1 h2] at hsurv
          exact SurvR.next hcand ((hR.cell_neighbor e h1 h2).mp hnb) hsurv hcond
  · -- completeness
    intro w hw hcl
    have hR := reads_pad _ u hw.extends
    have bound : ∀ {x y : Nat}, wordCells u ((x : Int), (y : Int)) →
        x ≤ (pad (.const T.length) u).length ∧ y ≤ (pad (.const T.length) u).length := by
      intro x y h
      have := wordCells_bound u _ h
      have := hR.len
      omega
    -- the derived colors
    have col : ∀ (cell : Cell) (a' : Nat), ColR T d (wordCells u) (frameOfWord u) cell a' →
        ∀ x y : Nat, cell = ((x : Int), (y : Int)) → ∀ j, j < T.length →
          (tileAt T j).color d = a' → CBit w (pad (.const T.length) u).length x y j 0 := by
      intro cell a' h
      induction h with
      | border hcell hn =>
        intro x y hxy j hj hcolor
        subst hxy
        obtain ⟨h1, h2⟩ := one_le_of_wordCells hcell
        obtain ⟨bx, byy⟩ := bound hcell
        apply hcl x y j 0 bx byy (by omega) (Nat.zero_le _)
        rw [eval_functionalBody]
        refine Or.inl ⟨rfl, hj, (hR.cell x y).mpr hcell, Or.inl ⟨(hR.out_neighbor d h1 h2).mpr hn, ?_⟩⟩
        rw [hR.mark, hcolor]
        exact (wordMarks_iff_frameOfWord hF hcell hn _).mpr rfl
      | @step cell t hcell hn hcolnb htloc ih =>
        intro x y hxy j hj hcolor
        subst hxy
        obtain ⟨h1, h2⟩ := one_le_of_wordCells hcell
        obtain ⟨bx, byy⟩ := bound hcell
        obtain ⟨i, hi, rfl⟩ := exists_tileAt htloc.1
        have hncell := hn
        rw [neighbor_natCast d h1 h2] at hncell htloc
        have hbit := ih (nbX d x) (nbY d y) (neighbor_natCast d h1 h2) i hi rfl
        apply hcl x y j 0 bx byy (by omega) (Nat.zero_le _)
        rw [eval_functionalBody]
        refine Or.inl ⟨rfl, hj, (hR.cell x y).mpr hcell, Or.inr ⟨(hR.cell _ _).mpr hncell, i, hi,
          hcolor.symm, (localW_iff hR hF hncell (tileAt_mem hi)).mpr htloc, i, hi, rfl, hbit⟩⟩
    -- the surviving candidates
    have surv : ∀ (cell : Cell) (t : WangTile),
        SurvR T d (wordCells u) (frameOfWord u) e cell t →
        ∀ x y : Nat, cell = ((x : Int), (y : Int)) → ∀ j, j < T.length → tileAt T j = t →
          CBit w (pad (.const T.length) u).length x y j 1 := by
      -- the conditions of a candidate
      have cand : ∀ {x y j : Nat}, j < T.length →
          IsCand T d (wordCells u) (frameOfWord u) ((x : Int), (y : Int)) (tileAt T j) →
          InSW w (pad (.const T.length) u).length x y ∧
          (∀ s, LocalSideW T w (pad (.const T.length) u).length x y (tileAt T j) s) ∧
          ColAtW T d w (pad (.const T.length) u).length x y ((tileAt T j).color d) ∧
          (OutSW w (pad (.const T.length) u).length (nbX d.opposite x) (nbY d.opposite y) ∨
            (InSW w (pad (.const T.length) u).length (nbX d.opposite x) (nbY d.opposite y) ∧
              ColAtW T d w (pad (.const T.length) u).length (nbX d.opposite x)
                (nbY d.opposite y) ((tileAt T j).color d.opposite))) := by
        intro x y j hj hcand
        obtain ⟨hcell, hloc, hcolc, hcolo⟩ := hcand
        obtain ⟨h1, h2⟩ := one_le_of_wordCells hcell
        refine ⟨(hR.cell x y).mpr hcell, (localW_iff hR hF hcell (tileAt_mem hj)).mpr hloc,
          ⟨j, hj, rfl, col _ _ hcolc x y rfl j hj rfl⟩, ?_⟩
        by_cases hn : wordCells u (neighbor ((x : Int), (y : Int)) d.opposite)
        · have hshow := (hloc.2 d.opposite).1 hn
          rw [opposite_opposite] at hshow
          obtain ⟨t', ht', hcol'⟩ := hshow
          obtain ⟨j₁, hj₁, rfl⟩ := exists_tileAt ht'
          have hco := hcolo hn
          rw [neighbor_natCast _ h1 h2] at hco hn
          refine Or.inr ⟨(hR.cell _ _).mpr hn, j₁, hj₁, hcol', ?_⟩
          exact col _ _ hco _ _ rfl j₁ hj₁ hcol'
        · exact Or.inl ((hR.out_neighbor _ h1 h2).mpr hn)
      intro cell t h
      induction h with
      | @first cell t hcand hn =>
        intro x y hxy j hj htj
        subst hxy htj
        have hcell := hcand.1
        obtain ⟨h1, h2⟩ := one_le_of_wordCells hcell
        obtain ⟨bx, byy⟩ := bound hcell
        apply hcl x y j 1 bx byy (by omega) (by omega)
        rw [eval_functionalBody]
        obtain ⟨c1, c2, c3, c4⟩ := cand hj hcand
        exact Or.inr ⟨rfl, hj, c1, c2, c3, c4, Or.inl ((hR.out_neighbor e h1 h2).mpr hn)⟩
      | @next cell t t' hcand hn hsurv hm ih =>
        intro x y hxy j hj htj
        subst hxy htj
        have hcell := hcand.1
        obtain ⟨h1, h2⟩ := one_le_of_wordCells hcell
        obtain ⟨bx, byy⟩ := bound hcell
        obtain ⟨-, ⟨ht'T, -⟩, -⟩ := survR_isCand hsurv
        obtain ⟨i, hi, rfl⟩ := exists_tileAt ht'T
        have hbit := ih (nbX e x) (nbY e y) (neighbor_natCast e h1 h2) i hi rfl
        have hncell := hn
        rw [neighbor_natCast e h1 h2] at hncell
        apply hcl x y j 1 bx byy (by omega) (by omega)
        rw [eval_functionalBody]
        obtain ⟨c1, c2, c3, c4⟩ := cand hj hcand
        exact Or.inr ⟨rfl, hj, c1, c2, c3, c4, Or.inr ⟨(hR.cell _ _).mpr hncell, i, hi, hm, hbit⟩⟩
    intro a b c ph ha hb hc hph hsem
    obtain ⟨hcl', ⟨rfl, hcol⟩ | ⟨rfl, hsurv⟩⟩ := hsem
    · exact col _ _ hcol a b rfl c hcl' rfl
    · exact surv _ _ hsurv a b rfl c hcl' rfl

end Exact

/-! ## The tiling problem is in P -/

/-- **The test of the algorithm on a word.** For a word with a well-formed frame, every cell
of the set has a surviving candidate exactly if the stage of the algorithm has, at every cell
of the set, the bit of a surviving candidate. -/
theorem functional_check_iff {T : List WangTile} {d e : Side} {u : Word} (hF : FrameOK u) :
    (∀ x y : Nat, x ≤ (pad (.const T.length) u).length → y ≤ (pad (.const T.length) u).length →
      InSW (relWord T.length (functionalBody T d e) u) (pad (.const T.length) u).length x y →
      (functionalOk T).eval (relWord T.length (functionalBody T d e) u)
        (extend y (extend x (fun _ => (pad (.const T.length) u).length)))) ↔
    ∀ c, wordCells u c → ∃ t, SurvR T d (wordCells u) (frameOfWord u) e c t := by
  have hR := reads_relWord T.length (functionalBody T d e) u
  have hm := le_length_pad T.length u
  have heval : ∀ x y, (functionalOk T).eval (relWord T.length (functionalBody T d e) u)
      (extend y (extend x (fun _ => (pad (.const T.length) u).length))) ↔
      ∃ j, j < T.length ∧ CBit (relWord T.length (functionalBody T d e) u)
        (pad (.const T.length) u).length x y j 1 := by
    intro x y
    simp only [functionalOk, eval_anyOf_range, eval_relBitF, NumExpr.eval, extend_zero,
      extend_at_one, extend_at_two]
  constructor
  · intro h c hc
    obtain ⟨x, y, rfl, -, -, hx, hy⟩ := exists_natCell hc
    have := hR.len
    obtain ⟨j, hj, hbit⟩ := (heval x y).mp (h x y (by omega) (by omega) ((hR.cell x y).mpr hc))
    rcases ((functional_exact hF (by omega) (by omega) (by omega) (by omega)).mp hbit).2 with
      ⟨h0, -⟩ | ⟨-, hs⟩
    · omega
    · exact ⟨_, hs⟩
  · intro h x y hx hy hin
    have hc := (hR.cell x y).mp hin
    obtain ⟨t, ht⟩ := h _ hc
    obtain ⟨-, ⟨htT, -⟩, -⟩ := survR_isCand ht
    obtain ⟨j, hj, rfl⟩ := exists_tileAt htT
    exact (heval x y).mpr ⟨j, hj, (functional_exact hF hx hy (by omega) (by omega)).mpr
      ⟨hj, Or.inr ⟨rfl, ht⟩⟩⟩

/-- **The tiling problem of a set of tiles with a functional side is in P.** -/
theorem wangTiling_inP_of_functional (T : List WangTile) (d : Side) (hfun : Functional T d) :
    InP (WangTiling T) := by
  have hcheck := inP_of_cellCheck T.length (functionalBody T d (nextSide d)) (functionalOk T)
    (P := fun u => ∀ x y : Nat, x ≤ (pad (.const T.length) u).length →
      y ≤ (pad (.const T.length) u).length →
      InSW (relWord T.length (functionalBody T d (nextSide d)) u)
        (pad (.const T.length) u).length x y →
      (functionalOk T).eval (relWord T.length (functionalBody T d (nextSide d)) u)
        (extend y (extend x (fun _ => (pad (.const T.length) u).length)))) (fun _ => Iff.rfl)
  refine InP.congr (InP.and regionTest_inP (InP.and inP_frameOK hcheck)) (fun u => ?_)
  rw [wangTiling_iff]
  have alg : FrameOK u → ((∃ tile, IsWangTiling T (wordCells u) (frameOfWord u) tile) ↔
      ∀ c, wordCells u c → ∃ t, SurvR T d (wordCells u) (frameOfWord u) (nextSide d) c t) :=
    fun _ => exists_tiling_iff_survR (sidesAdj_nextSide d) hfun (wordRank u)
      (fun s c hc hn => wordRank_neighbor u s hc hn) (fun s c hc => wordRank_lt u s hc)
  constructor
  · rintro ⟨hreg, hF, hc⟩
    exact ⟨hreg, hF, (alg hF).mpr ((functional_check_iff hF).mp hc)⟩
  · rintro ⟨hreg, hF, ht⟩
    exact ⟨hreg, hF, (functional_check_iff hF).mpr ((alg hF).mp ht)⟩

/-- **One color on a side.** If all tiles of a finite set `T` of Wang tiles have the same color
`k` on the side `d`, the tiling problem of `T` is in P: the opposite side is functional. -/
theorem wangTiling_inP_of_constant_side (T : List WangTile) (d : Side) (k : Nat)
    (h : ∀ t ∈ T, t.color d = k) : InP (WangTiling T) :=
  wangTiling_inP_of_functional T d.opposite (functional_of_constant h)

end Tiling.Wang4
