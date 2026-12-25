module

public import Tiling.Wang4.FunctionalRel
public import Tiling.Poly.Cells
public import Tiling.Poly.Relation
import Lean.Elab.Tactic.Omega

/-!
# Instances given by words: frames, cells and marks in formulas

A word describes a set of cells (`wordCells`) and marks colors on the sides of cells
(`wordMarks`). This file connects these descriptions with tilings and with formulas.

* **Frames.** A word describes a frame of its set of cells exactly if every boundary edge has
  exactly one marked color (`FrameOK`, `exists_frame_iff`); the frame is then `frameOfWord`,
  the least marked color of each edge, and a word is a yes-instance of the tiling problem
  exactly if its set is a region, its frame is well formed, and the set has a tiling with the
  frame `frameOfWord` (`wangTiling_iff`).
* **Reading words.** Formulas are evaluated on longer words that start with the input. The
  structure `Reads u w n` says that the word `w` shows the cells and the marks of `u`, read
  with the guard `n` on the positions; this holds for `u` itself (`reads_self`) and for every
  word that starts with `u` followed by zeros (`reads_pad`).
* **Formulas.** The neighbors of a cell in coordinates that are natural numbers (`nbX`, `nbY`,
  `neighbor_natCast`), the marks (`markF`, `notMarkF`), and the local tiles of a cell
  (`localF`, `localW_iff`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Marks and frames -/

/-- The position of the mark of the color `k` on the side `s` of the cell `(x, y)`. -/
def markPos (x y : Nat) (s : Side) (k : Nat) : Nat := 2 * pair (pair x y) (pair s.index k) + 1

instance (u : Word) (c : Cell) (s : Side) (k : Nat) : Decidable (wordMarks u c s k) := by
  unfold wordMarks; exact inferInstance

theorem wordMarks_natCast (u : Word) (x y : Nat) (s : Side) (k : Nat) :
    wordMarks u ((x : Int), (y : Int)) s k ↔ u[markPos x y s k]? = some true := by
  unfold wordMarks markPos
  simp only [Int.toNat_natCast]

/-- A marked color is smaller than the length of the word. -/
theorem lt_length_of_wordMarks {u : Word} {c : Cell} {s : Side} {k : Nat}
    (h : wordMarks u c s k) : k < u.length := by
  unfold wordMarks at h
  have hlt := (List.getElem?_eq_some_iff.mp h).1
  have h1 := pair_ge (pair c.1.toNat c.2.toNat) (pair s.index k)
  have h2 := pair_ge s.index k
  omega

/-- The frame of a word is well formed: every boundary edge of its set of cells has exactly
one marked color. -/
def FrameOK (u : Word) : Prop :=
  ∀ c s, wordCells u c → ¬ wordCells u (neighbor c s) →
    (∃ k, wordMarks u c s k) ∧ ∀ k k', wordMarks u c s k → wordMarks u c s k' → k = k'

/-- The frame of a word: the least marked color of each edge (`0` if there is none). -/
def frameOfWord (u : Word) (c : Cell) (s : Side) : Nat :=
  ((List.range u.length).find? fun k => decide (wordMarks u c s k)).getD 0

theorem wordMarks_frameOfWord {u : Word} {c : Cell} {s : Side} (h : ∃ k, wordMarks u c s k) :
    wordMarks u c s (frameOfWord u c s) := by
  obtain ⟨k, hk⟩ := h
  unfold frameOfWord
  cases hf : (List.range u.length).find? (fun k => decide (wordMarks u c s k)) with
  | none =>
    have := List.find?_eq_none.mp hf k (List.mem_range.mpr (lt_length_of_wordMarks hk))
    exact absurd (decide_eq_true hk) this
  | some k' =>
    have hp := List.find?_some hf
    exact of_decide_eq_true hp

/-- On a boundary edge of a word with a well-formed frame, the marked colors are exactly the
color of `frameOfWord`. -/
theorem wordMarks_iff_frameOfWord {u : Word} (hF : FrameOK u) {c : Cell} {s : Side}
    (hc : wordCells u c) (hn : ¬ wordCells u (neighbor c s)) (k : Nat) :
    wordMarks u c s k ↔ k = frameOfWord u c s := by
  obtain ⟨hex, huniq⟩ := hF c s hc hn
  have hm := wordMarks_frameOfWord hex
  constructor
  · intro hk; exact huniq k _ hk hm
  · rintro rfl; exact hm

theorem isFrameOf_frameOfWord {u : Word} (hF : FrameOK u) :
    IsFrameOf u (wordCells u) (frameOfWord u) :=
  fun _ _ hc hn k => wordMarks_iff_frameOfWord hF hc hn k

theorem frameOK_of_isFrameOf {u : Word} {frame : Cell → Side → Nat}
    (h : IsFrameOf u (wordCells u) frame) : FrameOK u := by
  intro c s hc hn
  refine ⟨⟨frame c s, (h c s hc hn _).mpr rfl⟩, fun k k' hk hk' => ?_⟩
  rw [(h c s hc hn k).mp hk, (h c s hc hn k').mp hk']

/-- A word describes a frame of its set of cells exactly if the frame is well formed. -/
theorem exists_frame_iff (u : Word) :
    (∃ frame, IsFrameOf u (wordCells u) frame) ↔ FrameOK u :=
  ⟨fun ⟨_, h⟩ => frameOK_of_isFrameOf h, fun h => ⟨_, isFrameOf_frameOfWord h⟩⟩

/-- **The yes-instances of the tiling problem**: the set of cells of the word is a region, its
frame is well formed, and the set has a tiling with the frame of the word. -/
theorem wangTiling_iff (T : List WangTile) (u : Word) :
    WangTiling T u ↔ IsRegion (wordCells u) ∧ FrameOK u ∧
      ∃ tile, IsWangTiling T (wordCells u) (frameOfWord u) tile := by
  constructor
  · rintro ⟨hR, frame, hfr, tile, ht⟩
    have hF := frameOK_of_isFrameOf hfr
    refine ⟨hR, hF, tile, isWangTiling_congr_frame (fun c s hc hn => ?_) ht⟩
    exact (wordMarks_iff_frameOfWord hF hc hn _).mp ((hfr c s hc hn _).mpr rfl)
  · rintro ⟨hR, hF, tile, ht⟩
    exact ⟨hR, frameOfWord u, isFrameOf_frameOfWord hF, tile, ht⟩

/-! ## Cells in coordinates that are natural numbers -/

/-- A cell of a word has positive coordinates below the length of the word. -/
theorem exists_natCell {u : Word} {c : Cell} (h : wordCells u c) :
    ∃ x y : Nat, c = ((x : Int), (y : Int)) ∧ 1 ≤ x ∧ 1 ≤ y ∧ x < u.length ∧ y < u.length := by
  obtain ⟨h1, h2, h3, h4⟩ := wordCells_bound u c h
  refine ⟨c.1.toNat, c.2.toNat, ?_, by omega, by omega, by omega, by omega⟩
  obtain ⟨a, b⟩ := c
  simp only at h1 h3 ⊢
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]

theorem one_le_of_wordCells {u : Word} {x y : Nat} (h : wordCells u ((x : Int), (y : Int))) :
    1 ≤ x ∧ 1 ≤ y := by
  obtain ⟨h1, h2, -⟩ := h
  simp only at h1 h2
  omega

/-- The first coordinate of the neighbor on a side. -/
def nbX : Side → Nat → Nat
  | .north, x => x
  | .east, x => x + 1
  | .south, x => x
  | .west, x => x - 1

/-- The second coordinate of the neighbor on a side. -/
def nbY : Side → Nat → Nat
  | .north, y => y - 1
  | .east, y => y
  | .south, y => y + 1
  | .west, y => y

/-- The neighbor of a cell with positive coordinates. -/
theorem neighbor_natCast (s : Side) {x y : Nat} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    neighbor ((x : Int), (y : Int)) s = (((nbX s x : Nat) : Int), ((nbY s y : Nat) : Int)) := by
  cases s <;> refine Prod.ext ?_ ?_ <;> simp only [neighbor, nbX, nbY] <;> omega

/-- The numeric expression of `nbX`. -/
def nbXE {m : Nat} : Side → NumExpr m → NumExpr m
  | .north, x => x
  | .east, x => .add x (.const 1)
  | .south, x => x
  | .west, x => .sub x (.const 1)

/-- The numeric expression of `nbY`. -/
def nbYE {m : Nat} : Side → NumExpr m → NumExpr m
  | .north, y => .sub y (.const 1)
  | .east, y => y
  | .south, y => .add y (.const 1)
  | .west, y => y

@[simp] theorem eval_nbXE {m : Nat} (s : Side) (x : NumExpr m) (env : Env m) :
    (nbXE s x).eval env = nbX s (x.eval env) := by
  cases s <;> rfl

@[simp] theorem eval_nbYE {m : Nat} (s : Side) (y : NumExpr m) (env : Env m) :
    (nbYE s y).eval env = nbY s (y.eval env) := by
  cases s <;> rfl

/-! ## Reading a word inside a longer word -/

/-- The mark of the color `k` on the side `s` of the cell `(x, y)` is a one of `w` at a
position below `n`. -/
def MarkW (w : Word) (n x y : Nat) (s : Side) (k : Nat) : Prop :=
  markPos x y s k < n ∧ w[markPos x y s k]? = some true

/-- The word `w`, read below the position `n`, shows the cells and the marks of the word
`u`. -/
structure Reads (u w : Word) (n : Nat) : Prop where
  /-- The cells. -/
  cell : ∀ x y : Nat, InSW w n x y ↔ wordCells u ((x : Int), (y : Int))
  /-- The marks. -/
  mark : ∀ (x y : Nat) (s : Side) (k : Nat),
    MarkW w n x y s k ↔ wordMarks u ((x : Int), (y : Int)) s k
  /-- The bound is at least the length of `u`. -/
  len : u.length ≤ n

/-- A word reads itself. -/
theorem reads_self (u : Word) : Reads u u u.length where
  cell x y := by rw [(Extends.refl u).inSW, wordCells_natCast]
  mark x y s k := by
    rw [wordMarks_natCast]
    unfold MarkW
    exact ⟨fun h => h.2, fun h => ⟨(List.getElem?_eq_some_iff.mp h).1, h⟩⟩
  len := Nat.le_refl _

/-- A word that starts with `u` followed by zeros reads `u`. -/
theorem reads_pad (M : NumExpr 1) (u : Word) {w : Word} (h : Extends (pad M u) w) :
    Reads u w (pad M u).length where
  cell x y := by
    rw [h.inSW, wordCells_natCast]
    simp only [cellBit, pad_eq_true]
  mark x y s k := by
    rw [wordMarks_natCast, ← pad_eq_true M, ← h.one_iff]
    rfl
  len := by rw [length_pad]; exact Nat.le_add_right _ _

theorem Reads.cell_neighbor {u w : Word} {n : Nat} (hR : Reads u w n) (s : Side) {x y : Nat}
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    InSW w n (nbX s x) (nbY s y) ↔ wordCells u (neighbor ((x : Int), (y : Int)) s) := by
  rw [neighbor_natCast s hx hy, hR.cell]

theorem Reads.out_neighbor {u w : Word} {n : Nat} (hR : Reads u w n) (s : Side) {x y : Nat}
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    OutSW w n (nbX s x) (nbY s y) ↔ ¬ wordCells u (neighbor ((x : Int), (y : Int)) s) := by
  rw [outSW_iff_not, hR.cell_neighbor s hx hy]

/-- A cell read inside the guard has coordinates below the guard. -/
theorem lt_of_inSW {w : Word} {n x y : Nat} (h : InSW w n x y) : x < n ∧ y < n := by
  obtain ⟨-, -, h3, -⟩ := h
  have := pair_ge x y
  omega

/-! ## Formulas for marks -/

/-- The numeric expression of `markPos`. -/
def markPosE {m : Nat} (x y : NumExpr m) (s : Side) (k : NumExpr m) : NumExpr m :=
  .add (.mul (.const 2) (pairE (pairE x y) (pairE (.const s.index) k))) (.const 1)

@[simp] theorem eval_markPosE {m : Nat} (x y : NumExpr m) (s : Side) (k : NumExpr m)
    (env : Env m) :
    (markPosE x y s k).eval env = markPos (x.eval env) (y.eval env) s (k.eval env) := rfl

/-- The formula of `MarkW`. -/
def markF {m : Nat} (n x y : NumExpr m) (s : Side) (k : NumExpr m) : Fm m :=
  .and (Fm.lt (markPosE x y s k) n) (Fm.one (markPosE x y s k))

@[simp] theorem eval_markF {m : Nat} (w : Word) (n x y : NumExpr m) (s : Side) (k : NumExpr m)
    (env : Env m) :
    (markF n x y s k).eval w env ↔
      MarkW w (n.eval env) (x.eval env) (y.eval env) s (k.eval env) := by
  simp only [markF, Fm.eval_and, Fm.eval_lt, Fm.eval_one, eval_markPosE]
  rfl

/-- The formula of the negation of `MarkW`. -/
def notMarkF {m : Nat} (n x y : NumExpr m) (s : Side) (k : NumExpr m) : Fm m :=
  .or (.le n (markPosE x y s k)) (Fm.notOne (markPosE x y s k))

@[simp] theorem eval_notMarkF {m : Nat} (w : Word) (n x y : NumExpr m) (s : Side)
    (k : NumExpr m) (env : Env m) :
    (notMarkF n x y s k).eval w env ↔
      ¬ MarkW w (n.eval env) (x.eval env) (y.eval env) s (k.eval env) := by
  simp only [notMarkF, Fm.eval_or, Fm.eval_le, Fm.eval_notOne, eval_markPosE, MarkW]
  constructor
  · rintro (h | h) ⟨h1, h2⟩
    · omega
    · exact h h2
  · intro h
    by_cases h1 : n.eval env ≤ markPos (x.eval env) (y.eval env) s (k.eval env)
    · exact Or.inl h1
    · exact Or.inr fun h2 => h ⟨by omega, h2⟩

/-! ## Tiles of a list by their positions -/

/-- The tile at the position `j` of the list (a default tile beyond its end). -/
def tileAt (T : List WangTile) (j : Nat) : WangTile := T.getD j default

theorem tileAt_mem {T : List WangTile} {j : Nat} (h : j < T.length) : tileAt T j ∈ T := by
  unfold tileAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem exists_tileAt {T : List WangTile} {t : WangTile} (h : t ∈ T) :
    ∃ j, j < T.length ∧ tileAt T j = t := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  refine ⟨j, hj, ?_⟩
  unfold tileAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rfl

/-! ## Local tiles in formulas -/

/-- The condition of a local tile on one side, read in the word `w`. -/
def LocalSideW (T : List WangTile) (w : Word) (n x y : Nat) (t : WangTile) (s : Side) : Prop :=
  (InSW w n (nbX s x) (nbY s y) ∧ Shows T s.opposite (t.color s)) ∨
    (OutSW w n (nbX s x) (nbY s y) ∧ MarkW w n x y s (t.color s))

/-- The formula of `LocalSideW`. -/
def localSideF {m : Nat} (T : List WangTile) (n x y : NumExpr m) (t : WangTile) (s : Side) :
    Fm m :=
  .or (.and (inSF n (nbXE s x) (nbYE s y)) (Fm.ofBool (decide (Shows T s.opposite (t.color s)))))
    (.and (outSF n (nbXE s x) (nbYE s y)) (markF n x y s (.const (t.color s))))

/-- The formula of a local tile: the condition holds on the four sides. -/
def localF {m : Nat} (T : List WangTile) (n x y : NumExpr m) (t : WangTile) : Fm m :=
  Fm.allOf (allSides.map (localSideF T n x y t))

theorem eval_localF {m : Nat} (T : List WangTile) (w : Word) (n x y : NumExpr m) (t : WangTile)
    (env : Env m) :
    (localF T n x y t).eval w env ↔
      ∀ s, LocalSideW T w (n.eval env) (x.eval env) (y.eval env) t s := by
  unfold localF
  rw [Fm.eval_allOf]
  constructor
  · intro h s
    have := h _ (List.mem_map_of_mem (mem_allSides s))
    simp only [localSideF, Fm.eval_or, Fm.eval_and, eval_inSF, eval_outSF, Fm.eval_ofBool,
      decide_eq_true_eq, eval_markF, eval_nbXE, eval_nbYE, NumExpr.eval] at this
    exact this
  · intro h f hf
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hf
    simp only [localSideF, Fm.eval_or, Fm.eval_and, eval_inSF, eval_outSF, Fm.eval_ofBool,
      decide_eq_true_eq, eval_markF, eval_nbXE, eval_nbYE, NumExpr.eval]
    exact h s

/-- **Local tiles read in a word.** For a cell of the set of `u` and a tile of `T`, the
formula of a local tile holds exactly if the tile is local for the frame of the word. -/
theorem localW_iff {T : List WangTile} {u w : Word} {n : Nat} (hR : Reads u w n)
    (hF : FrameOK u) {x y : Nat} (hc : wordCells u ((x : Int), (y : Int))) {t : WangTile}
    (ht : t ∈ T) :
    (∀ s, LocalSideW T w n x y t s) ↔
      IsLocal T (wordCells u) (frameOfWord u) ((x : Int), (y : Int)) t := by
  obtain ⟨hx, hy⟩ := one_le_of_wordCells hc
  have side : ∀ s, LocalSideW T w n x y t s ↔
      ((wordCells u (neighbor ((x : Int), (y : Int)) s) →
        Shows T s.opposite (t.color s)) ∧
      (¬ wordCells u (neighbor ((x : Int), (y : Int)) s) →
        t.color s = frameOfWord u ((x : Int), (y : Int)) s)) := by
    intro s
    unfold LocalSideW
    rw [hR.cell_neighbor s hx hy, hR.out_neighbor s hx hy, hR.mark]
    by_cases hn : wordCells u (neighbor ((x : Int), (y : Int)) s)
    · constructor
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact ⟨fun _ => h, fun h' => absurd hn h'⟩
        · exact absurd hn h
      · rintro ⟨h, -⟩
        exact Or.inl ⟨hn, h hn⟩
    · rw [wordMarks_iff_frameOfWord hF hc hn]
      constructor
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd h hn
        · exact ⟨fun h' => absurd h' hn, fun _ => h⟩
      · rintro ⟨-, h⟩
        exact Or.inr ⟨hn, h hn⟩
  unfold IsLocal
  constructor
  · intro h
    exact ⟨ht, fun s => (side s).mp (h s)⟩
  · rintro ⟨-, h⟩ s
    exact (side s).mpr (h s)

end Tiling.Wang4
