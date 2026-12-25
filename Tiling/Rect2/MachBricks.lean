module

public import Tiling.Rect2.MachRows
public import Tiling.Rect2.MachBrickConn
import Lean.Elab.Tactic.Omega

/-!
# Common factors in polynomial time: the words of the classes of bricks

Let `a, b > 0` and let `B` be the tiling of the set of a word `u` by bricks `a × b`. The class set
of `(i, j)` consists of the indices `Z` of the bricks of `B` with lower left cell
`(i + a Z.1, j + b Z.2)`. Its word `classW a b i j u` is computed by one round on the word of the
stage of the anchors: the cell `(X, Y)`, `X, Y ≥ 1`, of the class word is the index
`(X - 1, Y - 1)`, and it is present exactly if the cell `(i + a (X - 1), j + b (Y - 1))` of the set
is its own anchor (`wordCells_classW`).

For two rectangles with positive sides and `a = gcd m r`, `b = gcd n s`, a word belongs to the
tiling language exactly if its set has a tiling by bricks and every class word belongs to the
tiling language of the reduced sizes (`tileLang_two_iff_classes`). The class words have a
connected complement when the input has one (`complConn_classW`). Hence a decision of the
reduced sizes under the promise `ComplConn` gives one of the sizes (`PromiseP.of_classes`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Anchors of their own -/

/-- The cell `(qx, qy)` belongs to the set and is its own anchor, read on the word of the
stage. -/
def AnchorAtW (w : Word) (n qx qy : Nat) : Prop :=
  qx ≤ n ∧ qy ≤ n ∧ InSW w n qx qy ∧ CBit w n 0 qx qx qy ∧ CBit w n 1 qy qx qy

/-- The formula of `AnchorAtW`. -/
def anchorAtF {k : Nat} (n qx qy : NumExpr k) : Fm k :=
  .and (.le qx n) (.and (.le qy n) (.and (inSF n qx qy)
    (.and (relF n (.const 0) qx qx qy) (relF n (.const 1) qy qx qy))))

theorem eval_anchorAtF {k : Nat} (w : Word) (n qx qy : NumExpr k) (env : Env k) :
    (anchorAtF n qx qy).eval w env ↔ AnchorAtW w (n.eval env) (qx.eval env) (qy.eval env) := by
  simp only [anchorAtF, AnchorAtW, Fm.eval_and, Fm.eval_le, eval_inSF, eval_relF, NumExpr.eval]

theorem anchorAtW_iff (a b : Nat) (u : Word) (qx qy : Nat) :
    AnchorAtW (relWord 0 (anchorBody a b) u) (pad (.const 0) u).length qx qy ↔
      wordCells u ((qx : Int), (qy : Int)) ∧ AX a (wordCells u) (qx : Int) ((qx : Int), (qy : Int)) ∧
        AY b (wordCells u) (qy : Int) ((qx : Int), (qy : Int)) := by
  have hn := length_pad_const 0 u
  have hcell := inSW_relWord 0 (anchorBody a b) u
  constructor
  · rintro ⟨h1, h2, hin, r1, r2⟩
    have hbd := wordCells_bound u _ ((hcell _ _).mp hin)
    dsimp only at hbd
    rcases (anchor_exact (ph := 0) (p := qx) (x := qx) (y := qy) 0 u (Nat.zero_le _) h1 h1
      h2).mp r1 with ⟨_, r1⟩ | ⟨h, _⟩
    · rcases (anchor_exact (ph := 1) (p := qy) (x := qx) (y := qy) 0 u (by omega) h2 h1
        h2).mp r2 with ⟨h, _⟩ | ⟨_, r2⟩
      · omega
      · exact ⟨(hcell _ _).mp hin, r1, r2⟩
    · omega
  · rintro ⟨hS, r1, r2⟩
    have hb := wordCells_bound u _ hS
    dsimp only at hb
    refine ⟨by omega, by omega, (hcell _ _).mpr hS,
      (anchor_exact 0 u (by omega) (by omega) (by omega) (by omega)).mpr (Or.inl ⟨rfl, r1⟩),
      (anchor_exact 0 u (by omega) (by omega) (by omega) (by omega)).mpr (Or.inr ⟨rfl, r2⟩)⟩

/-! ## The class words -/

/-- The bit at the position `p` of the class word: `p = 2 pair X Y` for `X, Y ≥ 1` such that
`(i + a (X - 1), j + b (Y - 1))` is its own anchor. -/
def classF (a b i j : Nat) : Fm 2 :=
  Fm.exLen quadsM (.var 1)
    (Fm.ex2 (.add (.var 0) (.const 1))
      (.and (Fm.eq (.var 3) (.mul (.const 2) (pairE (.var 1) (.var 0))))
        (.and (.le (.const 1) (.var 1)) (.and (.le (.const 1) (.var 0))
          (anchorAtF (.var 2) (.add (.const i) (.mul (.const a) (.sub (.var 1) (.const 1))))
            (.add (.const j) (.mul (.const b) (.sub (.var 0) (.const 1)))))))))

/-- **The word of the class `(i, j)`.** -/
def classW (a b i j : Nat) (u : Word) : Word :=
  parStep transLen (classF a b i j) (relWord 0 (anchorBody a b) u)

theorem polyTime_classW (a b i j : Nat) : PolyTime (classW a b i j) := by
  have h : PolyTime (fun u => parStep transLen (classF a b i j) (relWord 0 (anchorBody a b) u)) :=
    polyTime_comp (polyTime_parStep _ _) (polyTime_relWord 0 _)
  exact h

theorem classW_bit (a b i j : Nat) (u : Word) (p : Nat) :
    (classW a b i j u)[p]? = some true ↔
      p < 2 * pair (relWord 0 (anchorBody a b) u).length (relWord 0 (anchorBody a b) u).length + 1 ∧
      ∃ X, X < (pad (.const 0) u).length + 1 ∧ ∃ Y, Y < (pad (.const 0) u).length + 1 ∧
        p = 2 * pair X Y ∧ 1 ≤ X ∧ 1 ≤ Y ∧
        AnchorAtW (relWord 0 (anchorBody a b) u) (pad (.const 0) u).length
          (i + a * (X - 1)) (j + b * (Y - 1)) := by
  unfold classW
  rw [parStep_eq_true]
  have hlen : (relWord 0 (anchorBody a b) u).length =
      (pad (.const 0) u).length + quadsM.eval (fun _ => (pad (.const 0) u).length) :=
    length_relStage _ _
  unfold classF
  rw [Fm.eval_exLen monoSize_quadsM _ _ _ _ (by simp only [NumExpr.eval, extend_at_one]; exact hlen)]
  simp only [transLen, Fm.eval_ex2, Fm.eval_and, Fm.eval_eq, Fm.eval_le, eval_anchorAtF,
    NumExpr.eval, eval_pairE, extend_zero, extend_at_one, extend_at_two, extend_at_three]

theorem cast_affine (i a X : Nat) (hX : 1 ≤ X) :
    ((i + a * (X - 1) : Nat) : Int) = (i : Int) + (a : Int) * ((X : Int) - 1) := by
  rw [Int.natCast_add, Int.natCast_mul, Int.ofNat_sub hX]
  rfl

/-- An index of a brick of a set with positive coordinates is positive or zero, and below the
length of the word. -/
theorem index_bounds {a i : Nat} (ha : 0 < a) (hi : i < a) {Z : Int} {L : Nat}
    (h1 : 1 ≤ (i : Int) + a * Z) (h2 : (i : Int) + a * Z < L) : 0 ≤ Z ∧ Z < L := by
  constructor
  · apply Classical.byContradiction
    intro hneg
    have : (a : Int) * Z ≤ (a : Int) * (-1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · have hZ : 0 ≤ Z := by
      apply Classical.byContradiction
      intro hneg
      have : (a : Int) * Z ≤ (a : Int) * (-1) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    have : Z * 1 ≤ Z * (a : Int) := Int.mul_le_mul_of_nonneg_left (by omega) hZ
    rw [Int.mul_comm Z (a : Int)] at this
    omega

/-- **The class word describes the class set**, translated by `(1, 1)`. -/
theorem wordCells_classW {a b i j : Nat} (ha : 0 < a) (hb : 0 < b) (hi : i < a) (hj : j < b)
    (u : Word) {B : List (Nat × Nat × Cell)} (hB : IsRectTiling [(a, b)] (wordCells u) B) :
    wordCells (classW a b i j u) = translate (classSet a b B i j) 1 1 := by
  have hn := length_pad_const 0 u
  have hv : (pad (.const 0) u).length ≤ (relWord 0 (anchorBody a b) u).length := by
    unfold relWord; rw [length_relStage]; omega
  funext c
  apply propext
  unfold translate classSet brickAt
  dsimp only
  rw [mem_tiling_one_iff ha hb (posCells_wordCells u) hB]
  dsimp only
  constructor
  · rintro ⟨hc1, hc2, hbit⟩
    obtain ⟨_, X, _, Y, _, he, hX, hY, hanc⟩ := (classW_bit a b i j u _).mp hbit
    obtain ⟨e1, e2⟩ := pair_inj (Nat.eq_of_mul_eq_mul_left (by omega) he)
    rw [anchorAtW_iff, cast_affine i a X hX, cast_affine j b Y hY] at hanc
    rw [show (X : Int) = c.1 by omega, show (Y : Int) = c.2 by omega] at hanc
    exact hanc
  · intro hanc
    have hS := hanc.1
    have hbd := wordCells_bound u _ hS
    dsimp only at hbd
    obtain ⟨z1, z1'⟩ := index_bounds ha hi hbd.1 hbd.2.1
    obtain ⟨z2, z2'⟩ := index_bounds hb hj hbd.2.2.1 hbd.2.2.2
    refine ⟨by omega, by omega, (classW_bit a b i j u _).mpr ⟨?_, c.1.toNat, by omega, c.2.toNat,
      by omega, rfl, by omega, by omega, ?_⟩⟩
    · have := pair_le_pair (show c.1.toNat ≤ (relWord 0 (anchorBody a b) u).length by omega)
        (show c.2.toNat ≤ (relWord 0 (anchorBody a b) u).length by omega)
      omega
    · rw [anchorAtW_iff, cast_affine i a _ (by omega), cast_affine j b _ (by omega)]
      rw [show ((c.1.toNat : Nat) : Int) = c.1 by omega, show ((c.2.toNat : Nat) : Int) = c.2 by omega]
      exact hanc

/-- The class words keep the promise. -/
theorem complConn_classW {a b i j : Nat} (ha : 0 < a) (hb : 0 < b) (hi : i < a) (hj : j < b)
    {u : Word} (hu : ComplConn u) (hB : TileLang [(a, b)] u) : ComplConn (classW a b i j u) := by
  obtain ⟨B, hB⟩ := hB
  unfold ComplConn
  rw [wordCells_classW ha hb hi hj u hB]
  exact connected_translate 1 1
    (connected_compl_classSet_cc a b ha hb (isFinite_wordCells u) hu hB i j)

/-- **The reduction by bricks on words.** -/
theorem tileLang_two_iff_classes {m n r s : Nat} (hm : 0 < m) (hn : 0 < n) (u : Word) :
    TileLang [(m, n), (r, s)] u ↔ TileLang [(Nat.gcd m r, Nat.gcd n s)] u ∧
      ∀ i, i < Nat.gcd m r → ∀ j, j < Nat.gcd n s →
        TileLang (reduceSizes (Nat.gcd m r) (Nat.gcd n s) [(m, n), (r, s)])
          (classW (Nat.gcd m r) (Nat.gcd n s) i j u) := by
  have ha : 0 < Nat.gcd m r := Nat.gcd_pos_of_pos_left r hm
  have hb : 0 < Nat.gcd n s := Nat.gcd_pos_of_pos_left s hn
  have hdiv : ∀ z, z ∈ [(m, n), (r, s)] → Nat.gcd m r ∣ z.1 ∧ Nat.gcd n s ∣ z.2 := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact ⟨Nat.gcd_dvd_left m r, Nat.gcd_dvd_left n s⟩
    · exact ⟨Nat.gcd_dvd_right m r, Nat.gcd_dvd_right n s⟩
  have hclass : ∀ {B : List (Nat × Nat × Cell)},
      IsRectTiling [(Nat.gcd m r, Nat.gcd n s)] (wordCells u) B → ∀ i j : Nat,
      i < Nat.gcd m r → j < Nat.gcd n s →
      (TileLang (reduceSizes (Nat.gcd m r) (Nat.gcd n s) [(m, n), (r, s)])
        (classW (Nat.gcd m r) (Nat.gcd n s) i j u) ↔
      Tileable (reduceSizes (Nat.gcd m r) (Nat.gcd n s) [(m, n), (r, s)])
        (classSet (Nat.gcd m r) (Nat.gcd n s) B i j)) := by
    intro B hB i j hi hj
    unfold TileLang
    rw [wordCells_classW ha hb hi hj u hB]
    exact tileable_translate 1 1
  constructor
  · intro h
    obtain ⟨B, hB⟩ := tileable_bricks _ _ ha hb hdiv h
    refine ⟨⟨B, hB⟩, fun i hi j hj => ?_⟩
    rw [hclass hB i j hi hj]
    exact (tileable_iff_classes _ _ ha hb hdiv (isFinite_wordCells u) hB).mp h i j hi hj
  · rintro ⟨⟨B, hB⟩, h⟩
    apply (tileable_iff_classes _ _ ha hb hdiv (isFinite_wordCells u) hB).mpr
    intro i j hi hj
    exact (hclass hB i j hi hj).mp (h i hi j hj)

/-- **Decisions for the reduced sizes give decisions for two rectangles with positive sides.** -/
theorem PromiseP.of_classes {m n r s : Nat} (hm : 0 < m) (hn : 0 < n)
    (h : PromiseP ComplConn
      (TileLang (reduceSizes (Nat.gcd m r) (Nat.gcd n s) [(m, n), (r, s)]))) :
    PromiseP ComplConn (TileLang [(m, n), (r, s)]) := by
  have ha : 0 < Nat.gcd m r := Nat.gcd_pos_of_pos_left r hm
  have hb : 0 < Nat.gcd n s := Nat.gcd_pos_of_pos_left s hn
  apply PromiseP.congr _ (fun u _ => (tileLang_two_iff_classes hm hn u).symm)
  apply PromiseP.and_inP (inP_tileLang_one _ _)
  apply PromiseP.forall_lt (fun i u => ∀ j, j < Nat.gcd n s →
    TileLang (reduceSizes (Nat.gcd m r) (Nat.gcd n s) [(m, n), (r, s)])
      (classW (Nat.gcd m r) (Nat.gcd n s) i j u))
  intro i hi
  apply PromiseP.forall_lt
  intro j hj
  exact PromiseP.comp (polyTime_classW _ _ i j) h
    (fun u hu => complConn_classW ha hb hi hj hu.1 hu.2) (fun _ _ => Iff.rfl)

end Tiling.Rect2
