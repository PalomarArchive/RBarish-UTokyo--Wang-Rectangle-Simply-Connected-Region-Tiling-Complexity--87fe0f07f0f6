module

public import Tiling.Wang4.FunctionalP
import Lean.Elab.Tactic.Omega

/-!
# A separating corner: the tiling problem is in P

Let the adjacent sides `d₁` and `d₂` separate the tiles of `T`. The corner algorithm, written
as a least fixed point:

* `KnownR c s a`: the color `a` on the side `s` of the cell `c` is known, from the frame if the
  neighbor on the side `s` is outside the set, or from a tile of `T` whose colors on the sides
  `d₁` and `d₂` are known at the neighbor. Known colors are unique (`knownR_unique`), and in a
  tiling the colors of the tiles on the sides `d₁` and `d₂` are known (`knownR_of_tiling`).
* `PlacedR c t`: the colors of `t` on the sides `d₁` and `d₂` are known at `c`; at most one tile
  is placed on a cell (`placedR_unique`).
* **Correctness** (`exists_tiling_iff_cornerOK`): the framed set has a tiling exactly if every
  cell has a placed tile that agrees with the frame and with a placed tile of every neighbor
  (`CornerOK`).

The known colors on the sides `d₁` and `d₂` are the quadruples `(x, y, j, 0)` and
`(x, y, j, 1)` of the stage of a monotone rule (`cornerBody`, `corner_exact`), and the
condition `CornerOK` is a formula on every cell. Hence **the tiling problem of a set of tiles
with a separating corner is in P** (`wangTiling_inP_of_separates`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## The corner algorithm as a least fixed point -/

section Rel

variable (T : List WangTile) (d₁ d₂ : Side) (S : Cell → Prop) (frame : Cell → Side → Nat)

/-- The known colors of the corner algorithm. -/
inductive KnownR : Cell → Side → Nat → Prop
  | border {c : Cell} {s : Side} (hc : S c) (hn : ¬ S (neighbor c s)) : KnownR c s (frame c s)
  | inner {c : Cell} {s : Side} {t : WangTile} (hc : S c) (hn : S (neighbor c s)) (ht : t ∈ T)
      (h₁ : KnownR (neighbor c s) d₁ (t.color d₁)) (h₂ : KnownR (neighbor c s) d₂ (t.color d₂)) :
      KnownR c s (t.color s.opposite)

/-- The tile `t` is placed on the cell `c`: its colors on the sides `d₁` and `d₂` are known. -/
def PlacedR (c : Cell) (t : WangTile) : Prop :=
  S c ∧ t ∈ T ∧ KnownR T d₁ d₂ S frame c d₁ (t.color d₁) ∧
    KnownR T d₁ d₂ S frame c d₂ (t.color d₂)

/-- The cell has a placed tile that agrees with the frame and with a placed tile of every
neighbor. -/
def CornerOK (c : Cell) : Prop :=
  ∃ t, PlacedR T d₁ d₂ S frame c t ∧ ∀ s,
    (S (neighbor c s) →
      ∃ u, PlacedR T d₁ d₂ S frame (neighbor c s) u ∧ u.color s.opposite = t.color s) ∧
    (¬ S (neighbor c s) → t.color s = frame c s)

end Rel

section RelFacts

variable {T : List WangTile} {d₁ d₂ : Side} {S : Cell → Prop} {frame : Cell → Side → Nat}

/-- **Known colors are unique** if the sides `d₁` and `d₂` separate the tiles. -/
theorem knownR_unique (hsep : Separates T d₁ d₂) {c : Cell} {s : Side} {a : Nat}
    (h : KnownR T d₁ d₂ S frame c s a) : ∀ {b : Nat}, KnownR T d₁ d₂ S frame c s b → a = b := by
  induction h with
  | border hc hn =>
    intro b hb
    cases hb with
    | border => rfl
    | inner _ hn' => exact absurd hn' hn
  | inner hc hn ht h₁ h₂ ih₁ ih₂ =>
    intro b hb
    cases hb with
    | border _ hn' => exact absurd hn hn'
    | inner _ _ ht' h₁' h₂' =>
      rw [hsep _ ht _ ht' (ih₁ h₁') (ih₂ h₂')]

/-- At most one tile is placed on a cell. -/
theorem placedR_unique (hsep : Separates T d₁ d₂) {c : Cell} {t t' : WangTile}
    (h : PlacedR T d₁ d₂ S frame c t) (h' : PlacedR T d₁ d₂ S frame c t') : t = t' :=
  hsep _ h.2.1 _ h'.2.1 (knownR_unique hsep h.2.2.1 h'.2.2.1) (knownR_unique hsep h.2.2.2 h'.2.2.2)

/-- In a tiling, the colors of the tiles on the sides `d₁` and `d₂` are known. -/
theorem knownR_of_tiling {tile : Cell → WangTile} (ht : IsWangTiling T S frame tile)
    (rank : Cell → Nat)
    (hr₁ : ∀ c, S c → S (neighbor c d₁) → rank (neighbor c d₁) < rank c)
    (hr₂ : ∀ c, S c → S (neighbor c d₂) → rank (neighbor c d₂) < rank c) :
    ∀ c, S c → PlacedR T d₁ d₂ S frame c (tile c) := by
  have key : ∀ k c, S c → rank c < k → PlacedR T d₁ d₂ S frame c (tile c) := by
    intro k
    induction k with
    | zero => intro c _ h; omega
    | succ k ih =>
      intro c hc hk
      obtain ⟨hmem, hsides⟩ := ht c hc
      have side : ∀ s, (S c → S (neighbor c s) → rank (neighbor c s) < rank c) →
          KnownR T d₁ d₂ S frame c s ((tile c).color s) := by
        intro s hrs
        by_cases hn : S (neighbor c s)
        · obtain ⟨-, hm, k₁, k₂⟩ := ih _ hn (by have := hrs hc hn; omega)
          have := KnownR.inner (s := s) hc hn hm k₁ k₂
          rwa [← (hsides s).1 hn] at this
        · rw [(hsides s).2 hn]
          exact KnownR.border hc hn
      exact ⟨hc, hmem, side d₁ (hr₁ c), side d₂ (hr₂ c)⟩
  exact fun c hc => key _ c hc (Nat.lt_succ_self _)

/-- **Correctness of the corner algorithm, as a least fixed point.** If the adjacent sides
`d₁` and `d₂` separate the tiles and a rank function decreases toward both sides, the framed
set has a tiling exactly if every cell satisfies `CornerOK`. -/
theorem exists_tiling_iff_cornerOK (hsep : Separates T d₁ d₂) (rank : Cell → Nat)
    (hr₁ : ∀ c, S c → S (neighbor c d₁) → rank (neighbor c d₁) < rank c)
    (hr₂ : ∀ c, S c → S (neighbor c d₂) → rank (neighbor c d₂) < rank c) :
    (∃ tile, IsWangTiling T S frame tile) ↔ ∀ c, S c → CornerOK T d₁ d₂ S frame c := by
  constructor
  · rintro ⟨tile, ht⟩ c hc
    have hp := knownR_of_tiling ht rank hr₁ hr₂
    refine ⟨tile c, hp c hc, fun s => ⟨fun hn => ⟨tile (neighbor c s), hp _ hn, ?_⟩,
      ((ht c hc).2 s).2⟩⟩
    exact (((ht c hc).2 s).1 hn).symm
  · intro h
    have hex : ∀ c, ∃ t : WangTile, S c → PlacedR T d₁ d₂ S frame c t ∧ ∀ s,
        (S (neighbor c s) →
          ∃ u, PlacedR T d₁ d₂ S frame (neighbor c s) u ∧ u.color s.opposite = t.color s) ∧
        (¬ S (neighbor c s) → t.color s = frame c s) := by
      intro c
      by_cases hc : S c
      · obtain ⟨t, ht⟩ := h c hc
        exact ⟨t, fun _ => ht⟩
      · exact ⟨default, fun h' => absurd h' hc⟩
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice hex
    refine ⟨f, fun c hc => ⟨(hf c hc).1.2.1, fun s => ⟨fun hn => ?_, ((hf c hc).2 s).2⟩⟩⟩
    obtain ⟨u, hu, hm⟩ := ((hf c hc).2 s).1 hn
    rw [← placedR_unique hsep hu (hf _ hn).1, hm]

end RelFacts

/-! ## Formulas -/

section Formulas

variable {p : Nat}

/-- Some tile with the color `a` on the side `s` has the bit of the phase `ph` at `(x, y)`. -/
def AtW (T : List WangTile) (s : Side) (ph : Nat) (w : Word) (n x y a : Nat) : Prop :=
  ∃ j, j < T.length ∧ (tileAt T j).color s = a ∧ CBit w n x y j ph

/-- The formula of `AtW`. -/
def atF (T : List WangTile) (s : Side) (ph : Nat) (n x y : NumExpr p) (a : Nat) : Fm p :=
  Fm.anyOf ((List.range T.length).map fun j =>
    .and (Fm.ofBool (decide ((tileAt T j).color s = a))) (relBitF n x y j ph))

theorem eval_atF (T : List WangTile) (s : Side) (ph : Nat) (w : Word) (n x y : NumExpr p)
    (a : Nat) (env : Env p) :
    (atF T s ph n x y a).eval w env ↔ AtW T s ph w (n.eval env) (x.eval env) (y.eval env) a := by
  simp only [atF, eval_anyOf_range, Fm.eval_and, Fm.eval_ofBool, decide_eq_true_eq,
    eval_relBitF]
  rfl

/-- The tile at the position `i` is placed at `(x, y)`, read in `w`. -/
def PlacedW (T : List WangTile) (d₁ d₂ : Side) (w : Word) (n x y i : Nat) : Prop :=
  AtW T d₁ 0 w n x y ((tileAt T i).color d₁) ∧ AtW T d₂ 1 w n x y ((tileAt T i).color d₂)

/-- The formula of `PlacedW`. -/
def placedF (T : List WangTile) (d₁ d₂ : Side) (n x y : NumExpr p) (i : Nat) : Fm p :=
  .and (atF T d₁ 0 n x y ((tileAt T i).color d₁)) (atF T d₂ 1 n x y ((tileAt T i).color d₂))

theorem eval_placedF (T : List WangTile) (d₁ d₂ : Side) (w : Word) (n x y : NumExpr p)
    (i : Nat) (env : Env p) :
    (placedF T d₁ d₂ n x y i).eval w env ↔
      PlacedW T d₁ d₂ w (n.eval env) (x.eval env) (y.eval env) i := by
  simp only [placedF, PlacedW, Fm.eval_and, eval_atF]

/-- The side `s` of `(x, y)` for the tile at the position `j`: a boundary edge with the color
of the tile marked, or an edge to a neighbor with a placed tile of the matching color. -/
def SideW (T : List WangTile) (d₁ d₂ s : Side) (w : Word) (n x y j : Nat) : Prop :=
  (OutSW w n (nbX s x) (nbY s y) ∧ MarkW w n x y s ((tileAt T j).color s)) ∨
    (InSW w n (nbX s x) (nbY s y) ∧ ∃ i, i < T.length ∧
      (tileAt T i).color s.opposite = (tileAt T j).color s ∧
      PlacedW T d₁ d₂ w n (nbX s x) (nbY s y) i)

/-- The formula of `SideW`. -/
def sideF (T : List WangTile) (d₁ d₂ s : Side) (n x y : NumExpr p) (j : Nat) : Fm p :=
  .or (.and (outSF n (nbXE s x) (nbYE s y)) (markF n x y s (.const ((tileAt T j).color s))))
    (.and (inSF n (nbXE s x) (nbYE s y))
      (Fm.anyOf ((List.range T.length).map fun i =>
        .and (Fm.ofBool (decide ((tileAt T i).color s.opposite = (tileAt T j).color s)))
          (placedF T d₁ d₂ n (nbXE s x) (nbYE s y) i))))

theorem eval_sideF (T : List WangTile) (d₁ d₂ s : Side) (w : Word) (n x y : NumExpr p)
    (j : Nat) (env : Env p) :
    (sideF T d₁ d₂ s n x y j).eval w env ↔
      SideW T d₁ d₂ s w (n.eval env) (x.eval env) (y.eval env) j := by
  simp only [sideF, SideW, Fm.eval_or, Fm.eval_and, eval_inSF, eval_outSF, eval_nbXE,
    eval_nbYE, eval_markF, NumExpr.eval, eval_anyOf_range, Fm.eval_ofBool, decide_eq_true_eq,
    eval_placedF]

end Formulas

/-- The rule of the stage of the corner algorithm: the phase `0` holds the known colors on the
sides `d₁` and the phase `1` those on the sides `d₂`. -/
def cornerBody (T : List WangTile) (d₁ d₂ : Side) : Fm 5 :=
  .or (.and (Fm.eq (.var 0) (.const 0)) (Fm.anyOf ((List.range T.length).map fun j =>
        .and (Fm.eq (.var 1) (.const j))
          (.and (inSF (.var 4) (.var 3) (.var 2)) (sideF T d₁ d₂ d₁ (.var 4) (.var 3) (.var 2) j)))))
    (.and (Fm.eq (.var 0) (.const 1)) (Fm.anyOf ((List.range T.length).map fun j =>
        .and (Fm.eq (.var 1) (.const j))
          (.and (inSF (.var 4) (.var 3) (.var 2)) (sideF T d₁ d₂ d₂ (.var 4) (.var 3) (.var 2) j)))))

theorem eval_cornerBody (T : List WangTile) (d₁ d₂ : Side) (w : Word) (a b c ph n : Nat) :
    (cornerBody T d₁ d₂).eval w (extend ph (extend c (extend b (extend a (fun _ => n))))) ↔
      (ph = 0 ∧ c < T.length ∧ InSW w n a b ∧ SideW T d₁ d₂ d₁ w n a b c) ∨
        (ph = 1 ∧ c < T.length ∧ InSW w n a b ∧ SideW T d₁ d₂ d₂ w n a b c) := by
  simp only [cornerBody, Fm.eval_or, Fm.eval_and, Fm.eval_eq, eval_anyOf_range, eval_inSF,
    eval_sideF, NumExpr.eval, extend_zero, extend_at_one, extend_at_two, extend_at_three,
    extend_at_four]
  constructor
  · rintro (⟨h0, j, hj, rfl, h⟩ | ⟨h1, j, hj, rfl, h⟩)
    · exact Or.inl ⟨h0, hj, h⟩
    · exact Or.inr ⟨h1, hj, h⟩
  · rintro (⟨h0, hc, h⟩ | ⟨h1, hc, h⟩)
    · exact Or.inl ⟨h0, c, hc, rfl, h⟩
    · exact Or.inr ⟨h1, c, hc, rfl, h⟩

/-- The condition on a cell: a placed tile whose four sides agree with the frame and with the
placed tiles of the neighbors. -/
def cornerOkF (T : List WangTile) (d₁ d₂ : Side) : Fm 3 :=
  Fm.anyOf ((List.range T.length).map fun j =>
    .and (placedF T d₁ d₂ (.var 2) (.var 1) (.var 0) j)
      (Fm.allOf (allSides.map fun s => sideF T d₁ d₂ s (.var 2) (.var 1) (.var 0) j)))

/-! ## The relation of the stage -/

section Exact

variable (T : List WangTile) (d₁ d₂ : Side) (u : Word)

/-- The facts of the corner algorithm for the quadruple `(a, b, c, ph)`. -/
def CornerSem (a b c ph : Nat) : Prop :=
  c < T.length ∧
    ((ph = 0 ∧ KnownR T d₁ d₂ (wordCells u) (frameOfWord u) ((a : Int), (b : Int)) d₁
        ((tileAt T c).color d₁)) ∨
      (ph = 1 ∧ KnownR T d₁ d₂ (wordCells u) (frameOfWord u) ((a : Int), (b : Int)) d₂
        ((tileAt T c).color d₂)))

variable {T d₁ d₂ u}

/-- Bits of known colors give known colors. -/
theorem placedR_of_placedW {w : Word} {n : Nat}
    (hs : ∀ a b c ph, a ≤ n → b ≤ n → c ≤ n → ph ≤ n → CBit w n a b c ph →
      CornerSem T d₁ d₂ u a b c ph)
    {x y i : Nat} (hx : x ≤ n) (hy : y ≤ n) (hm : T.length ≤ n) (hi : i < T.length)
    (hcell : wordCells u ((x : Int), (y : Int))) (h : PlacedW T d₁ d₂ w n x y i) :
    PlacedR T d₁ d₂ (wordCells u) (frameOfWord u) ((x : Int), (y : Int)) (tileAt T i) := by
  obtain ⟨⟨j₁, hj₁, hc₁, hb₁⟩, ⟨j₂, hj₂, hc₂, hb₂⟩⟩ := h
  refine ⟨hcell, tileAt_mem hi, ?_, ?_⟩
  · rcases (hs x y j₁ 0 hx hy (by omega) (by omega) hb₁).2 with ⟨-, h⟩ | ⟨h, -⟩
    · rwa [hc₁] at h
    · omega
  · rcases (hs x y j₂ 1 hx hy (by omega) (by omega) hb₂).2 with ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · rwa [hc₂] at h

/-- The side condition read in a word whose bits are known colors gives the side condition of
the corner algorithm. -/
theorem sideW_sound (hF : FrameOK u) {w : Word} {n : Nat}
    (hR : Reads u w n)
    (hs : ∀ a b c ph, a ≤ n → b ≤ n → c ≤ n → ph ≤ n → CBit w n a b c ph →
      CornerSem T d₁ d₂ u a b c ph)
    (hm : T.length ≤ n) {x y j : Nat} (s : Side)
    (hcell : wordCells u ((x : Int), (y : Int))) (h : SideW T d₁ d₂ s w n x y j) :
    (wordCells u (neighbor ((x : Int), (y : Int)) s) →
      ∃ i, i < T.length ∧ PlacedR T d₁ d₂ (wordCells u) (frameOfWord u)
        (neighbor ((x : Int), (y : Int)) s) (tileAt T i) ∧
        (tileAt T i).color s.opposite = (tileAt T j).color s) ∧
    (¬ wordCells u (neighbor ((x : Int), (y : Int)) s) →
      (tileAt T j).color s = frameOfWord u ((x : Int), (y : Int)) s) := by
  obtain ⟨h1, h2⟩ := one_le_of_wordCells hcell
  rcases h with ⟨hout, hmark⟩ | ⟨hnb, i, hi, hcond, hpl⟩
  · have hn := (hR.out_neighbor s h1 h2).mp hout
    exact ⟨fun h' => absurd h' hn,
      fun _ => (wordMarks_iff_frameOfWord hF hcell hn _).mp ((hR.mark x y s _).mp hmark)⟩
  · have hncell := (hR.cell_neighbor s h1 h2).mp hnb
    obtain ⟨hx', hy'⟩ := lt_of_inSW hnb
    have hcellnb := hncell
    rw [neighbor_natCast s h1 h2] at hcellnb
    have hp := placedR_of_placedW hs (by omega) (by omega) hm hi hcellnb hpl
    rw [← neighbor_natCast s h1 h2] at hp
    exact ⟨fun _ => ⟨i, hi, hp, hcond⟩, fun h' => absurd hncell h'⟩

/-- The side condition of the corner algorithm gives the side condition read in a word that
contains the bits of all known colors. -/
theorem sideW_complete (hF : FrameOK u) {w : Word} {n : Nat} (hR : Reads u w n)
    (hc : ∀ x y j : Nat, j < T.length →
      (KnownR T d₁ d₂ (wordCells u) (frameOfWord u) ((x : Int), (y : Int)) d₁
        ((tileAt T j).color d₁) → CBit w n x y j 0) ∧
      (KnownR T d₁ d₂ (wordCells u) (frameOfWord u) ((x : Int), (y : Int)) d₂
        ((tileAt T j).color d₂) → CBit w n x y j 1))
    {x y j : Nat} (s : Side) (hcell : wordCells u ((x : Int), (y : Int)))
    (h1 : wordCells u (neighbor ((x : Int), (y : Int)) s) →
      ∃ t, PlacedR T d₁ d₂ (wordCells u) (frameOfWord u) (neighbor ((x : Int), (y : Int)) s) t ∧
        t.color s.opposite = (tileAt T j).color s)
    (h2 : ¬ wordCells u (neighbor ((x : Int), (y : Int)) s) →
      (tileAt T j).color s = frameOfWord u ((x : Int), (y : Int)) s) :
    SideW T d₁ d₂ s w n x y j := by
  obtain ⟨hx1, hy1⟩ := one_le_of_wordCells hcell
  by_cases hn : wordCells u (neighbor ((x : Int), (y : Int)) s)
  · obtain ⟨t, ⟨-, htT, k₁, k₂⟩, hm⟩ := h1 hn
    obtain ⟨i, hi, rfl⟩ := exists_tileAt htT
    rw [neighbor_natCast s hx1 hy1] at hn k₁ k₂
    exact Or.inr ⟨(hR.cell _ _).mpr hn, i, hi, hm,
      ⟨i, hi, rfl, (hc _ _ i hi).1 k₁⟩, ⟨i, hi, rfl, (hc _ _ i hi).2 k₂⟩⟩
  · refine Or.inl ⟨(hR.out_neighbor s hx1 hy1).mpr hn, ?_⟩
    rw [hR.mark, h2 hn]
    exact (wordMarks_iff_frameOfWord hF hcell hn _).mpr rfl

/-- **The relation of the stage is the set of the known colors.** -/
theorem corner_exact (hadj : SidesAdj d₁ d₂) (hF : FrameOK u) {a b c ph : Nat}
    (ha : a ≤ (pad (.const T.length) u).length) (hb : b ≤ (pad (.const T.length) u).length)
    (hc : c ≤ (pad (.const T.length) u).length) (hph : ph ≤ (pad (.const T.length) u).length) :
    CBit (relWord T.length (cornerBody T d₁ d₂) u) (pad (.const T.length) u).length a b c ph ↔
      CornerSem T d₁ d₂ u a b c ph := by
  have hm := le_length_pad T.length u
  have hd : d₁ ≠ d₂ := hadj.1
  refine relStage_exact (cornerBody T d₁ d₂) _ (CornerSem T d₁ d₂ u) ?_ ?_ ha hb hc hph
  · -- soundness
    intro w hw hs a b c ph ha hb hc hph hbody
    have hR := reads_pad _ u hw.extends
    rw [eval_cornerBody] at hbody
    rcases hbody with ⟨rfl, hcl, hin, hside⟩ | ⟨rfl, hcl, hin, hside⟩
    · have hcell := (hR.cell a b).mp hin
      refine ⟨hcl, Or.inl ⟨rfl, ?_⟩⟩
      obtain ⟨hA, hB⟩ := sideW_sound hF hR hs hm d₁ hcell hside
      by_cases hn : wordCells u (neighbor ((a : Int), (b : Int)) d₁)
      · obtain ⟨i, hi, ⟨-, htT, k₁, k₂⟩, hcond⟩ := hA hn
        have := KnownR.inner hcell hn htT k₁ k₂
        rwa [hcond] at this
      · rw [hB hn]
        exact KnownR.border hcell hn
    · have hcell := (hR.cell a b).mp hin
      refine ⟨hcl, Or.inr ⟨rfl, ?_⟩⟩
      obtain ⟨hA, hB⟩ := sideW_sound hF hR hs hm d₂ hcell hside
      by_cases hn : wordCells u (neighbor ((a : Int), (b : Int)) d₂)
      · obtain ⟨i, hi, ⟨-, htT, k₁, k₂⟩, hcond⟩ := hA hn
        have := KnownR.inner hcell hn htT k₁ k₂
        rwa [hcond] at this
      · rw [hB hn]
        exact KnownR.border hcell hn
  · -- completeness
    intro w hw hcl
    have hR := reads_pad _ u hw.extends
    have bound : ∀ {x y : Nat}, wordCells u ((x : Int), (y : Int)) →
        x ≤ (pad (.const T.length) u).length ∧ y ≤ (pad (.const T.length) u).length := by
      intro x y h
      have := wordCells_bound u _ h
      have := hR.len
      omega
    have key : ∀ (cell : Cell) (s : Side) (a' : Nat),
        KnownR T d₁ d₂ (wordCells u) (frameOfWord u) cell s a' →
        ∀ x y : Nat, cell = ((x : Int), (y : Int)) → ∀ j, j < T.length →
          (s = d₁ → (tileAt T j).color d₁ = a' →
            CBit w (pad (.const T.length) u).length x y j 0) ∧
          (s = d₂ → (tileAt T j).color d₂ = a' →
            CBit w (pad (.const T.length) u).length x y j 1) := by
      intro cell s a' h
      induction h with
      | @border cell s hcell hn =>
        intro x y hxy j hj
        subst hxy
        obtain ⟨bx, byy⟩ := bound hcell
        obtain ⟨hx1, hy1⟩ := one_le_of_wordCells hcell
        have side : (tileAt T j).color s = frameOfWord u ((x : Int), (y : Int)) s →
            SideW T d₁ d₂ s w (pad (.const T.length) u).length x y j := by
          intro he
          refine Or.inl ⟨(hR.out_neighbor s hx1 hy1).mpr hn, ?_⟩
          rw [hR.mark, he]
          exact (wordMarks_iff_frameOfWord hF hcell hn _).mpr rfl
        refine ⟨fun hs hcol => ?_, fun hs hcol => ?_⟩
        · subst hs
          apply hcl x y j 0 bx byy (by omega) (Nat.zero_le _)
          rw [eval_cornerBody]
          exact Or.inl ⟨rfl, hj, (hR.cell x y).mpr hcell, side hcol⟩
        · subst hs
          apply hcl x y j 1 bx byy (by omega) (by omega)
          rw [eval_cornerBody]
          exact Or.inr ⟨rfl, hj, (hR.cell x y).mpr hcell, side hcol⟩
      | @inner cell s t hcell hn htT k₁ k₂ ih₁ ih₂ =>
        intro x y hxy j hj
        subst hxy
        obtain ⟨hx1, hy1⟩ := one_le_of_wordCells hcell
        obtain ⟨bx, byy⟩ := bound hcell
        obtain ⟨i, hi, rfl⟩ := exists_tileAt htT
        have hb₁ := (ih₁ (nbX s x) (nbY s y) (neighbor_natCast s hx1 hy1) i hi).1 rfl rfl
        have hb₂ := (ih₂ (nbX s x) (nbY s y) (neighbor_natCast s hx1 hy1) i hi).2 rfl rfl
        have hncell := hn
        rw [neighbor_natCast s hx1 hy1] at hncell
        have side : (tileAt T i).color s.opposite = (tileAt T j).color s →
            SideW T d₁ d₂ s w (pad (.const T.length) u).length x y j :=
          fun he => Or.inr ⟨(hR.cell _ _).mpr hncell, i, hi, he,
            ⟨i, hi, rfl, hb₁⟩, ⟨i, hi, rfl, hb₂⟩⟩
        refine ⟨fun hs hcol => ?_, fun hs hcol => ?_⟩
        · subst hs
          apply hcl x y j 0 bx byy (by omega) (Nat.zero_le _)
          rw [eval_cornerBody]
          exact Or.inl ⟨rfl, hj, (hR.cell x y).mpr hcell, side hcol.symm⟩
        · subst hs
          apply hcl x y j 1 bx byy (by omega) (by omega)
          rw [eval_cornerBody]
          exact Or.inr ⟨rfl, hj, (hR.cell x y).mpr hcell, side hcol.symm⟩
    intro a b c ph ha hb hc hph hsem
    obtain ⟨hcl', ⟨rfl, hk⟩ | ⟨rfl, hk⟩⟩ := hsem
    · exact (key _ _ _ hk a b rfl c hcl').1 rfl rfl
    · exact (key _ _ _ hk a b rfl c hcl').2 rfl rfl

end Exact

/-! ## The tiling problem is in P -/

/-- A rank of the cells of a word that decreases toward the sides `d₁` and `d₂`. -/
def wordRank₂ (u : Word) (d₁ d₂ : Side) (c : Cell) : Nat :=
  (sideCoord d₁ c + sideCoord d₂ c + 2 * u.length).toNat

theorem wordRank₂_neighbor (u : Word) {d₁ d₂ : Side} (hadj : SidesAdj d₁ d₂) {c : Cell}
    (h : wordCells u c) (s : Side) (hs : s = d₁ ∨ s = d₂) (hn : wordCells u (neighbor c s)) :
    wordRank₂ u d₁ d₂ (neighbor c s) < wordRank₂ u d₁ d₂ c := by
  have h1 := wordCells_bound u c h
  have h2 := wordCells_bound u _ hn
  unfold wordRank₂
  rcases hs with rfl | rfl
  · rw [sideCoord_neighbor, sideCoord_neighbor_adj hadj.symm]
    cases s <;> cases d₂ <;> simp only [sideCoord, neighbor] at h1 h2 ⊢ <;> omega
  · rw [sideCoord_neighbor, sideCoord_neighbor_adj hadj]
    cases s <;> cases d₁ <;> simp only [sideCoord, neighbor] at h1 h2 ⊢ <;> omega

/-- **The test of the corner algorithm on a word**, for a word `w` whose relation is the set
of the known colors. -/
theorem corner_check_iff {T : List WangTile} {d₁ d₂ : Side}
    {u : Word} (hF : FrameOK u) {w : Word} {n : Nat} (hR : Reads u w n) (hm : T.length ≤ n)
    (hex : ∀ a b c ph, a ≤ n → b ≤ n → c ≤ n → ph ≤ n →
      (CBit w n a b c ph ↔ CornerSem T d₁ d₂ u a b c ph)) :
    (∀ x y : Nat, x ≤ n → y ≤ n → InSW w n x y →
      (cornerOkF T d₁ d₂).eval w (extend y (extend x (fun _ => n)))) ↔
    ∀ c, wordCells u c → CornerOK T d₁ d₂ (wordCells u) (frameOfWord u) c := by
  have hlen := hR.len
  have hs : ∀ a b c ph, a ≤ n → b ≤ n → c ≤ n → ph ≤ n → CBit w n a b c ph →
      CornerSem T d₁ d₂ u a b c ph := fun _ _ _ _ ha hb hc hph h => (hex _ _ _ _ ha hb hc hph).mp h
  have hcomp : ∀ x y j : Nat, j < T.length →
      (KnownR T d₁ d₂ (wordCells u) (frameOfWord u) ((x : Int), (y : Int)) d₁
        ((tileAt T j).color d₁) → CBit w n x y j 0) ∧
      (KnownR T d₁ d₂ (wordCells u) (frameOfWord u) ((x : Int), (y : Int)) d₂
        ((tileAt T j).color d₂) → CBit w n x y j 1) := by
    intro x y j hj
    have bnd : ∀ {s a}, KnownR T d₁ d₂ (wordCells u) (frameOfWord u)
        ((x : Int), (y : Int)) s a → x ≤ n ∧ y ≤ n := by
      intro s a h
      have hcell : wordCells u ((x : Int), (y : Int)) := by
        cases h with
        | border hc _ => exact hc
        | inner hc _ _ _ _ => exact hc
      have := wordCells_bound u _ hcell
      omega
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨bx, byy⟩ := bnd h
      exact (hex _ _ _ _ bx byy (by omega) (by omega)).mpr ⟨hj, Or.inl ⟨rfl, h⟩⟩
    · obtain ⟨bx, byy⟩ := bnd h
      exact (hex _ _ _ _ bx byy (by omega) (by omega)).mpr ⟨hj, Or.inr ⟨rfl, h⟩⟩
  have heval : ∀ x y, (cornerOkF T d₁ d₂).eval w (extend y (extend x (fun _ => n))) ↔
      ∃ j, j < T.length ∧ PlacedW T d₁ d₂ w n x y j ∧ ∀ s, SideW T d₁ d₂ s w n x y j := by
    intro x y
    simp only [cornerOkF, eval_anyOf_range, Fm.eval_and, eval_placedF, eval_allOf_sides,
      eval_sideF, NumExpr.eval, extend_zero, extend_at_one, extend_at_two]
  constructor
  · intro h c hc
    obtain ⟨x, y, rfl, -, -, hx, hy⟩ := exists_natCell hc
    obtain ⟨j, hj, hpl, hsides⟩ :=
      (heval x y).mp (h x y (by omega) (by omega) ((hR.cell x y).mpr hc))
    refine ⟨tileAt T j, placedR_of_placedW hs (by omega) (by omega) hm hj hc hpl,
      fun s => ?_⟩
    obtain ⟨hA, hB⟩ := sideW_sound hF hR hs hm s hc (hsides s)
    refine ⟨fun hn => ?_, hB⟩
    obtain ⟨i, -, hp, hcond⟩ := hA hn
    exact ⟨_, hp, hcond⟩
  · intro h x y hx hy hin
    have hc := (hR.cell x y).mp hin
    obtain ⟨t, ⟨-, htT, k₁, k₂⟩, hsides⟩ := h _ hc
    obtain ⟨j, hj, rfl⟩ := exists_tileAt htT
    refine (heval x y).mpr ⟨j, hj, ⟨⟨j, hj, rfl, (hcomp x y j hj).1 k₁⟩,
      ⟨j, hj, rfl, (hcomp x y j hj).2 k₂⟩⟩, fun s => ?_⟩
    exact sideW_complete hF hR hcomp s hc (hsides s).1 (hsides s).2

/-- **The tiling problem of a set of tiles with a separating corner is in P.** -/
theorem wangTiling_inP_of_separates (T : List WangTile) {d₁ d₂ : Side} (hadj : SidesAdj d₁ d₂)
    (hsep : Separates T d₁ d₂) : InP (WangTiling T) := by
  have hcheck := inP_of_cellCheck T.length (cornerBody T d₁ d₂) (cornerOkF T d₁ d₂)
    (P := fun u => ∀ x y : Nat, x ≤ (pad (.const T.length) u).length →
      y ≤ (pad (.const T.length) u).length →
      InSW (relWord T.length (cornerBody T d₁ d₂) u) (pad (.const T.length) u).length x y →
      (cornerOkF T d₁ d₂).eval (relWord T.length (cornerBody T d₁ d₂) u)
        (extend y (extend x (fun _ => (pad (.const T.length) u).length)))) (fun _ => Iff.rfl)
  refine InP.congr (InP.and regionTest_inP (InP.and inP_frameOK hcheck)) (fun u => ?_)
  rw [wangTiling_iff]
  have alg : (∃ tile, IsWangTiling T (wordCells u) (frameOfWord u) tile) ↔
      ∀ c, wordCells u c → CornerOK T d₁ d₂ (wordCells u) (frameOfWord u) c :=
    exists_tiling_iff_cornerOK hsep (wordRank₂ u d₁ d₂)
      (fun c hc hn => wordRank₂_neighbor u hadj hc d₁ (Or.inl rfl) hn)
      (fun c hc hn => wordRank₂_neighbor u hadj hc d₂ (Or.inr rfl) hn)
  have check := fun (hF : FrameOK u) => corner_check_iff hF
    (reads_relWord T.length (cornerBody T d₁ d₂) u) (le_length_pad T.length u)
    (fun _ _ _ _ ha hb hc hph => corner_exact hadj hF ha hb hc hph)
  constructor
  · rintro ⟨hreg, hF, hc⟩
    exact ⟨hreg, hF, alg.mpr ((check hF).mp hc)⟩
  · rintro ⟨hreg, hF, ht⟩
    exact ⟨hreg, hF, (check hF).mpr (alg.mp ht)⟩

/-- The tiling problem of a set of tiles with a separating corner is in P. -/
theorem wangTiling_inP_of_hasSeparatingCorner (T : List WangTile) (h : HasSeparatingCorner T) :
    InP (WangTiling T) := by
  obtain ⟨d₁, d₂, hadj, hsep⟩ := h
  exact wangTiling_inP_of_separates T hadj hsep

/-- The tiling problem of a set of tiles with a functional side is in P. -/
theorem wangTiling_inP_of_hasFunctionalSide (T : List WangTile) (h : HasFunctionalSide T) :
    InP (WangTiling T) := by
  obtain ⟨d, hd⟩ := h
  exact wangTiling_inP_of_functional T d hd

end Tiling.Wang4
