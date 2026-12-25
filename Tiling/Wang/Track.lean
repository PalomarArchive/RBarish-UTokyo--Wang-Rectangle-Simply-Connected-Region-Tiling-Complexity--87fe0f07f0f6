module

public import Tiling.Wang.Edges
import Lean.Elab.Tactic.Omega

/-!
# The columns of an elementary operation

A bundle of wires occupies an interval of wire numbers, and an elementary operation acts on
the bundle in one column, or in three columns for a switch at a `1`: a switch at a `0` is a
column with the signal `0` in the north and `1` in the south, and a switch at a `1` is such a
column between two columns that complement all bits. Wires that end or start do so behind an
idle column, with caps of the prescribed colors.

A column of a board has two parts; the bundle is one of them, and the other part, if there is
one, is idle. This file shows that edge bits satisfy the columns of an operation exactly if
the words of the bundle before and behind the columns are related by the operation.
-/

@[expose] public section

namespace Tiling

/-- A column of a bundle: its interval of wires and its two signals. -/
abbrev TCol := Nat × Nat × Bool × Bool

/-- The columns of an elementary operation on the bundle with the wires `a, …, b - 1`. -/
def Op.tcols : Op → Nat → Nat → List TCol
  | .sw false, a, b => [(a, b, false, true)]
  | .sw true, a, b => [(a, b, true, true), (a, b, false, true), (a, b, true, true)]
  | .endL _, a, b => [(a, b, false, false)]
  | .endR _, a, b => [(a, b, false, false)]
  | .newR _, a, b => [(a, b, false, false)]
  | .newL _, a, b => [(a, b, false, false)]

/-- The number of columns of an elementary operation. -/
def Op.width : Op → Nat
  | .sw true => 3
  | _ => 1

theorem Op.tcols_length (o : Op) (a b : Nat) : (o.tcols a b).length = o.width := by
  cases o with
  | sw c => cases c <;> rfl
  | endL p => rfl
  | endR q => rfl
  | newR p => rfl
  | newL p => rfl

theorem Op.width_pos (o : Op) : 1 ≤ o.width := by
  cases o with
  | sw c => cases c <;> decide
  | endL p => exact Nat.le_refl 1
  | endR q => exact Nat.le_refl 1
  | newR p => exact Nat.le_refl 1
  | newL p => exact Nat.le_refl 1

/-- The first wire of the bundle behind an operation. -/
def Op.nlo : Op → Nat → Nat
  | .endL p, a => a + p.length
  | .newL p, a => a - p.length
  | _, a => a

/-- The end of the bundle behind an operation. -/
def Op.nhi : Op → Nat → Nat
  | .endR _, b => b - 1
  | .newR p, b => b + p.length
  | _, b => b

/-- Caps with the colors `p` on the wires `Y₀, Y₀ + 1, …` at the time `T`. -/
def capList (T Y₀ : Nat) (p : List Bool) : List (Nat × Nat × Bool) :=
  (List.range p.length).map (fun i => (T, Y₀ + i, p.getD i false))

theorem mem_capList (T Y₀ : Nat) (p : List Bool) (T' Y : Nat) (c : Bool) :
    (T', Y, c) ∈ capList T Y₀ p ↔
      T' = T ∧ ∃ i, i < p.length ∧ Y = Y₀ + i ∧ c = p.getD i false := by
  simp only [capList, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl, rfl⟩; exact ⟨rfl, i, hi, rfl, rfl⟩
  · rintro ⟨rfl, i, hi, rfl, rfl⟩; exact ⟨i, hi, rfl, rfl, rfl⟩

/-- The caps of an elementary operation, at the time `T` behind its columns. -/
def Op.caps : Op → Nat → Nat → Nat → List (Nat × Nat × Bool)
  | .sw _, _, _, _ => []
  | .endL p, T, a, _ => capList T a p
  | .endR q, T, _, b => [(T, b - 1, q)]
  | .newR p, T, _, b => capList T b p
  | .newL p, T, a, _ => capList T (a - p.length) p

theorem Op.caps_time (o : Op) (T a b T' Y : Nat) (c : Bool) (h : (T', Y, c) ∈ o.caps T a b) :
    T' = T := by
  cases o with
  | sw d => simp [Op.caps] at h
  | endL p => exact ((mem_capList _ _ _ _ _ _).mp h).1
  | endR q => simp only [Op.caps, List.mem_singleton, Prod.mk.injEq] at h; exact h.1
  | newR p => exact ((mem_capList _ _ _ _ _ _).mp h).1
  | newL p => exact ((mem_capList _ _ _ _ _ _).mp h).1

/-- The operation can be carried out on the bundle with the wires `a, …, b - 1`, as far as
the numbers of wires are concerned. -/
def Op.ok : Op → Nat → Nat → Prop
  | .sw _, a, b => a < b
  | .endL p, a, b => a + p.length ≤ b
  | .endR _, a, b => a < b
  | .newR _, a, b => a ≤ b
  | .newL p, a, b => p.length ≤ a ∧ a ≤ b

/-! ## The two parts of a column -/

/-- A column whose main part is the bundle. -/
def mainCol (t : TCol) : Col := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2, 1, 1, false, false⟩

/-- A column whose side part is the bundle and whose main part, the wires `m₁, …, m₂ - 1`, is
idle. -/
def sideCol (m₁ m₂ : Nat) (t : TCol) : Col := ⟨m₁, m₂, false, false, t.1, t.2.1, t.2.2.1, t.2.2.2⟩

/-- A way to place the bundle in a column beside an idle part with the wires
`m₁, …, m₂ - 1`. -/
structure Emb (emb : TCol → Col) (m₁ m₂ : Nat) : Prop where
  rows : ∀ (h : Nat → Nat → Bool) (X : Nat) (t : TCol), RowKs h X (emb t) ↔
    (t.1 < t.2.1 → RowK h X t.1 t.2.1 t.2.2.1 t.2.2.2) ∧ (m₁ < m₂ → RowK h X m₁ m₂ false false)
  mem : ∀ (t : TCol) (Y : Nat), (emb t).In Y ↔ Iv t.1 t.2.1 Y ∨ Iv m₁ m₂ Y

theorem emb_main : Emb mainCol 1 1 := by
  constructor
  · intro h X t
    simp [RowKs, mainCol]
  · intro t Y
    simp [Col.In, mainCol, Iv]

theorem emb_side (m₁ m₂ : Nat) : Emb (sideCol m₁ m₂) m₁ m₂ := by
  constructor
  · intro h X t
    simp only [RowKs, sideCol]
    exact and_comm
  · intro t Y
    simp only [Col.In, sideCol, Iv]
    exact or_comm

/-! ## Words read from edge bits -/

theorem idle_rd (h : Nat → Nat → Bool) (X m₁ m₂ : Nat)
    (H : m₁ < m₂ → RowK h X m₁ m₂ false false) : rd h (X + 1) m₁ m₂ = rd h X m₁ m₂ := by
  by_cases hm : m₁ < m₂
  · exact (rowK_iff h X m₁ m₂ false false hm).mp (H hm)
  · rw [rd_nil h _ m₁ m₂ (by omega), rd_nil h _ m₁ m₂ (by omega)]

theorem getD_append_left' (l₁ l₂ : List Bool) (i : Nat) (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i false = l₁.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_append_right' (l₁ l₂ : List Bool) (i : Nat) :
    (l₁ ++ l₂).getD (l₁.length + i) false = l₂.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-- The word read on the wires `Y₀, Y₀ + 1, …` is `p` if the edge bits are the letters of
`p`. -/
theorem rd_eq_of_get (h : Nat → Nat → Bool) (T Y₀ : Nat) (p : List Bool)
    (H : ∀ i, i < p.length → h T (Y₀ + i) = p.getD i false) : rd h T Y₀ (Y₀ + p.length) = p := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < p.length
  · rw [rd_getElem? h T Y₀ _ i (by omega), H i hi, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi]
    rfl
  · rw [List.getElem?_eq_none (by rw [rd_length]; omega), List.getElem?_eq_none (by omega)]

theorem rd_eq_of_get' (h : Nat → Nat → Bool) (T lo hi : Nat) (p : List Bool)
    (hlen : hi = lo + p.length) (H : ∀ i, i < p.length → h T (lo + i) = p.getD i false) :
    rd h T lo hi = p := by
  subst hlen
  exact rd_eq_of_get h T lo p H

theorem get_of_rd (h : Nat → Nat → Bool) (T lo hi : Nat) (p : List Bool) (H : rd h T lo hi = p)
    (i : Nat) (hi' : lo + i < hi) : h T (lo + i) = p.getD i false := by
  have := rd_getElem? h T lo hi i hi'
  rw [H] at this
  rw [List.getD_eq_getElem?_getD, this]
  rfl

theorem sw_true_of_three (x s₁ s₂ s₃ : List Bool) (h1 : s₁ = x.map not) (h2 : Sw false s₁ s₂)
    (h3 : s₃ = s₂.map not) : Sw true x s₃ := by
  obtain ⟨pre, post, e1, e2⟩ := h2
  refine ⟨pre.map not, post.map not, ?_, ?_⟩
  · have : x = (x.map not).map not := by simp [List.map_map, Function.comp_def]
    rw [this, ← h1, e1]
    simp
  · rw [h3, e2]
    simp [List.map_map, Function.comp_def]

theorem three_of_sw_true (x x' : List Bool) (h : Sw true x x') :
    Sw false (x.map not) (x'.map not) := by
  obtain ⟨pre, post, e1, e2⟩ := h
  refine ⟨pre.map not, post.map not, ?_, ?_⟩
  · rw [e1]; simp
  · rw [e2]; simp [List.map_map, Function.comp_def]

/-! ## From edge bits to the operation -/

/-- **The columns of an operation, read from edge bits.** If edge bits satisfy the columns of
an elementary operation, the words of the bundle before and behind the columns are related by
the operation, and the word of the idle part is unchanged. -/
theorem op_fwd {emb : TCol → Col} {m₁ m₂ : Nat} (he : Emb emb m₁ m₂) (h : Nat → Nat → Bool)
    (caps : List (Nat × Nat × Bool)) (o : Op) (X a b : Nat) (hok : o.ok a b)
    (hd : ∀ Y, Iv m₁ m₂ Y → ¬ Iv a b Y ∧ ¬ Iv (o.nlo a) (o.nhi b) Y)
    (hcaps : ∀ c, c ∈ o.caps (X + o.width) a b → c ∈ caps)
    (P Q : Nat → Prop) (hQ : ∀ Y, Q Y ↔ Iv (o.nlo a) (o.nhi b) Y ∨ Iv m₁ m₂ Y)
    (hsat : SatTo h caps Q P X ((o.tcols a b).map emb)) :
    o.Rel (rd h X a b) (rd h (X + o.width) (o.nlo a) (o.nhi b)) ∧
      rd h (X + o.width) m₁ m₂ = rd h X m₁ m₂ := by
  -- the use of a cap behind a single column
  have huse : ∀ (t : TCol), t.1 = a → t.2.1 = b → EdgeOK h caps (X + 1) (emb t).In Q →
      ∀ Y c, (X + 1, Y, c) ∈ caps → ¬ (Iv a b Y ↔ Iv (o.nlo a) (o.nhi b) Y) →
      h (X + 1) Y = c := by
    intro t ht1 ht2 hedge Y c hc hx
    apply hedge Y c hc
    intro hiff
    rw [he.mem, hQ, ht1, ht2] at hiff
    apply hx
    constructor
    · intro h1
      rcases hiff.mp (Or.inl h1) with h2 | h2
      · exact h2
      · exact absurd h1 (hd Y h2).1
    · intro h1
      rcases hiff.mpr (Or.inl h1) with h2 | h2
      · exact h2
      · exact absurd h1 (hd Y h2).2
  cases o with
  | sw c =>
    cases c with
    | false =>
      obtain ⟨_, hrow, _⟩ := hsat
      obtain ⟨h1, h2⟩ := (he.rows h X _).mp hrow
      exact ⟨(rowK_iff h X a b false true hok).mp (h1 hok), idle_rd h X m₁ m₂ h2⟩
    | true =>
      obtain ⟨_, hrow1, _, hrow2, _, hrow3, _⟩ := hsat
      obtain ⟨h1, h2⟩ := (he.rows h X _).mp hrow1
      obtain ⟨h3, h4⟩ := (he.rows h (X + 1) _).mp hrow2
      obtain ⟨h5, h6⟩ := (he.rows h (X + 1 + 1) _).mp hrow3
      refine ⟨sw_true_of_three _ _ _ _ ((rowK_iff h X a b true true hok).mp (h1 hok))
        ((rowK_iff h (X + 1) a b false true hok).mp (h3 hok))
        ((rowK_iff h (X + 1 + 1) a b true true hok).mp (h5 hok)), ?_⟩
      show rd h (X + 1 + 1 + 1) m₁ m₂ = rd h X m₁ m₂
      rw [idle_rd h (X + 1 + 1) m₁ m₂ h6, idle_rd h (X + 1) m₁ m₂ h4, idle_rd h X m₁ m₂ h2]
  | endL p =>
    obtain ⟨_, hrow, hexit⟩ := hsat
    obtain ⟨h1, h2⟩ := (he.rows h X _).mp hrow
    refine ⟨?_, idle_rd h X m₁ m₂ h2⟩
    have hok' : a + p.length ≤ b := hok
    have hsame : rd h (X + 1) a b = rd h X a b := idle_rd h X a b h1
    have hp : rd h (X + 1) a (a + p.length) = p := by
      apply rd_eq_of_get
      intro i hi
      refine huse _ rfl rfl hexit _ _ (hcaps _ ((mem_capList _ _ _ _ _ _).mpr ⟨rfl, i, hi, rfl, rfl⟩)) ?_
      simp only [Op.nlo, Op.nhi, Iv]
      omega
    show rd h X a b = p ++ rd h (X + 1) (a + p.length) b
    rw [← hsame, rd_append h (X + 1) a (a + p.length) b (by omega) hok', hp]
  | endR q =>
    obtain ⟨_, hrow, hexit⟩ := hsat
    obtain ⟨h1, h2⟩ := (he.rows h X _).mp hrow
    refine ⟨?_, idle_rd h X m₁ m₂ h2⟩
    have hok' : a < b := hok
    have hsame : rd h (X + 1) a b = rd h X a b := idle_rd h X a b h1
    have hq : h (X + 1) (b - 1) = q := by
      refine huse _ rfl rfl hexit _ _ (hcaps _ (by simp [Op.caps, Op.width])) ?_
      simp only [Op.nlo, Op.nhi, Iv]
      omega
    show rd h X a b = rd h (X + 1) a (b - 1) ++ [q]
    rw [← hsame, rd_append h (X + 1) a (b - 1) b (by omega) (by omega),
      rd_cons h (X + 1) (b - 1) b (by omega), rd_nil h (X + 1) (b - 1 + 1) b (by omega), hq]
  | newR p =>
    obtain ⟨_, hrow, hexit⟩ := hsat
    obtain ⟨h1, h2⟩ := (he.rows h X _).mp hrow
    refine ⟨?_, idle_rd h X m₁ m₂ h2⟩
    have hok' : a ≤ b := hok
    have hsame : rd h (X + 1) a b = rd h X a b := idle_rd h X a b h1
    have hp : rd h (X + 1) b (b + p.length) = p := by
      apply rd_eq_of_get
      intro i hi
      refine huse _ rfl rfl hexit _ _ (hcaps _ ((mem_capList _ _ _ _ _ _).mpr ⟨rfl, i, hi, rfl, rfl⟩)) ?_
      simp only [Op.nlo, Op.nhi, Iv]
      omega
    show rd h (X + 1) a (b + p.length) = rd h X a b ++ p
    rw [rd_append h (X + 1) a b (b + p.length) hok' (by omega), hp, hsame]
  | newL p =>
    obtain ⟨_, hrow, hexit⟩ := hsat
    obtain ⟨h1, h2⟩ := (he.rows h X _).mp hrow
    refine ⟨?_, idle_rd h X m₁ m₂ h2⟩
    have hok' : p.length ≤ a ∧ a ≤ b := hok
    have hsame : rd h (X + 1) a b = rd h X a b := idle_rd h X a b h1
    have hp : rd h (X + 1) (a - p.length) a = p := by
      apply rd_eq_of_get' h (X + 1) (a - p.length) a p (by omega)
      intro i hi
      refine huse _ rfl rfl hexit _ _ (hcaps _ ((mem_capList _ _ _ _ _ _).mpr ⟨rfl, i, hi, rfl, rfl⟩)) ?_
      simp only [Op.nlo, Op.nhi, Iv]
      omega
    show rd h (X + 1) (a - p.length) b = p ++ rd h X a b
    rw [rd_append h (X + 1) (a - p.length) a b (by omega) hok'.2, hp, hsame]

/-! ## From the operation to edge bits -/

/-- Edge bits that carry the word `y` on the idle part and are given by `g` elsewhere. -/
def mix (m₁ m₂ : Nat) (y : List Bool) (g : Nat → Nat → Bool) : Nat → Nat → Bool :=
  fun T Y => if m₁ ≤ Y ∧ Y < m₂ then y.getD (Y - m₁) false else g T Y

theorem mix_idle (m₁ m₂ : Nat) (y : List Bool) (g : Nat → Nat → Bool) (T : Nat)
    (hy : y.length = m₂ - m₁) : rd (mix m₁ m₂ y g) T m₁ m₂ = y := by
  by_cases hm : m₁ ≤ m₂
  · apply rd_eq_of_get' _ T m₁ m₂ y (by omega)
    intro i hi
    simp only [mix]
    rw [ite_eq_left (by omega : m₁ ≤ m₁ + i ∧ m₁ + i < m₂), Nat.add_sub_cancel_left]
  · rw [rd_nil _ _ _ _ (by omega)]
    exact (List.eq_nil_of_length_eq_zero (by omega)).symm

theorem mix_out (m₁ m₂ : Nat) (y : List Bool) (g : Nat → Nat → Bool) (T Y : Nat)
    (h : ¬ Iv m₁ m₂ Y) : mix m₁ m₂ y g T Y = g T Y := by
  simp only [mix]
  rw [ite_eq_right (show ¬ (m₁ ≤ Y ∧ Y < m₂) from h)]

theorem rd_mix (m₁ m₂ : Nat) (y : List Bool) (g : Nat → Nat → Bool) (T lo hi : Nat)
    (hd : ∀ Y, lo ≤ Y → Y < hi → ¬ Iv m₁ m₂ Y) : rd (mix m₁ m₂ y g) T lo hi = rd g T lo hi :=
  rd_congr _ _ T lo hi (fun Y h1 h2 => mix_out m₁ m₂ y g T Y (hd Y h1 h2))

theorem rowK_mix_idle (m₁ m₂ : Nat) (y : List Bool) (g : Nat → Nat → Bool) (X : Nat)
    (hy : y.length = m₂ - m₁) (hm : m₁ < m₂) : RowK (mix m₁ m₂ y g) X m₁ m₂ false false := by
  rw [rowK_iff _ X m₁ m₂ false false hm]
  show rd _ (X + 1) m₁ m₂ = rd _ X m₁ m₂
  rw [mix_idle m₁ m₂ y g (X + 1) hy, mix_idle m₁ m₂ y g X hy]

theorem sw_length {b : Bool} {x x' : List Bool} (h : Sw b x x') : x'.length = x.length := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  simp

/-- The conditions of a single column beside the idle part, for edge bits that are given by
`g` on the bundle. -/
theorem single_col {emb : TCol → Col} {m₁ m₂ : Nat} (he : Emb emb m₁ m₂)
    (caps : List (Nat × Nat × Bool)) (X a b a' b' : Nat) (α β : Bool) (P Q : Nat → Prop)
    (hP : ∀ Y, P Y ↔ Iv a b Y ∨ Iv m₁ m₂ Y) (hQ : ∀ Y, Q Y ↔ Iv a' b' Y ∨ Iv m₁ m₂ Y)
    (hd : ∀ Y, Iv m₁ m₂ Y → ¬ Iv a b Y) (y : List Bool) (hy : y.length = m₂ - m₁)
    (g : Nat → Nat → Bool) (hrow : a < b → RowRel α β (rd g X a b) (rd g (X + 1) a b))
    (hcap : ∀ Y c, (X + 1, Y, c) ∈ caps → ¬ (Iv a b Y ↔ Iv a' b' Y) → g (X + 1) Y = c) :
    SatTo (mix m₁ m₂ y g) caps Q P X [emb (a, b, α, β)] := by
  have hdis : ∀ Y, a ≤ Y → Y < b → ¬ Iv m₁ m₂ Y := fun Y h1 h2 hm => hd Y hm ⟨h1, h2⟩
  refine ⟨edgeOK_refl _ _ _ _ _ (fun Y => by rw [hP, he.mem]), (he.rows _ _ _).mpr
    ⟨fun hlt => ?_, fun hm => rowK_mix_idle m₁ m₂ y g X hy hm⟩, ?_⟩
  · rw [rowK_iff _ X a b α β hlt, rd_mix m₁ m₂ y g X a b hdis, rd_mix m₁ m₂ y g (X + 1) a b hdis]
    exact hrow hlt
  · intro Y c hc hx
    have hnm : ¬ Iv m₁ m₂ Y := fun hm =>
      hx ⟨fun _ => (hQ Y).mpr (Or.inr hm), fun _ => (he.mem _ Y).mpr (Or.inr hm)⟩
    rw [mix_out m₁ m₂ y g _ Y hnm]
    apply hcap Y c hc
    intro hiff
    apply hx
    rw [he.mem, hQ]
    constructor
    · rintro (h1 | h1)
      · exact Or.inl (hiff.mp h1)
      · exact Or.inr h1
    · rintro (h1 | h1)
      · exact Or.inl (hiff.mpr h1)
      · exact Or.inr h1

/-- **Edge bits for the columns of an operation.** If two words are related by an elementary
operation, some edge bits satisfy the columns of the operation, carry the two words before and
behind the columns, and carry a given word on the idle part at all times. -/
theorem op_bwd {emb : TCol → Col} {m₁ m₂ : Nat} (he : Emb emb m₁ m₂)
    (caps : List (Nat × Nat × Bool)) (o : Op) (X a b : Nat) (hok : o.ok a b)
    (hd : ∀ Y, Iv m₁ m₂ Y → ¬ Iv a b Y ∧ ¬ Iv (o.nlo a) (o.nhi b) Y)
    (hcapsT : ∀ T Y c, (T, Y, c) ∈ caps → X < T → T ≤ X + o.width →
      (T, Y, c) ∈ o.caps (X + o.width) a b)
    (P Q : Nat → Prop) (hP : ∀ Y, P Y ↔ Iv a b Y ∨ Iv m₁ m₂ Y)
    (hQ : ∀ Y, Q Y ↔ Iv (o.nlo a) (o.nhi b) Y ∨ Iv m₁ m₂ Y)
    (x x' y : List Bool) (hx : x.length = b - a) (hy : y.length = m₂ - m₁) (hrel : o.Rel x x') :
    ∃ h, SatTo h caps Q P X ((o.tcols a b).map emb) ∧ rd h X a b = x ∧
      rd h (X + o.width) (o.nlo a) (o.nhi b) = x' ∧ ∀ T, rd h T m₁ m₂ = y := by
  have hd1 : ∀ Y, Iv m₁ m₂ Y → ¬ Iv a b Y := fun Y hm => (hd Y hm).1
  have hdis : ∀ Y, a ≤ Y → Y < b → ¬ Iv m₁ m₂ Y := fun Y h1 h2 hm => hd1 Y hm ⟨h1, h2⟩
  have hdis' : ∀ Y, o.nlo a ≤ Y → Y < o.nhi b → ¬ Iv m₁ m₂ Y :=
    fun Y h1 h2 hm => (hd Y hm).2 ⟨h1, h2⟩
  cases o with
  | sw c =>
    have hok' : a < b := hok
    have hlen := sw_length hrel
    cases c with
    | false =>
      let g : Nat → Nat → Bool := fun T Y =>
        if T ≤ X then x.getD (Y - a) false else x'.getD (Y - a) false
      have hgdef : ∀ T Y, g T Y =
          if T ≤ X then x.getD (Y - a) false else x'.getD (Y - a) false := fun _ _ => rfl
      have hg0 : rd g X a b = x := by
        apply rd_eq_of_get' g X a b x (by omega)
        intro i _
        rw [hgdef, ite_eq_left (Nat.le_refl X), Nat.add_sub_cancel_left]
      have hg1 : rd g (X + 1) a b = x' := by
        apply rd_eq_of_get' g (X + 1) a b x' (by omega)
        intro i _
        rw [hgdef, ite_eq_right (by omega : ¬ X + 1 ≤ X), Nat.add_sub_cancel_left]
      refine ⟨mix m₁ m₂ y g, ?_, ?_, ?_, fun T => mix_idle m₁ m₂ y g T hy⟩
      · refine single_col he caps X a b a b false true P Q hP hQ hd1 y hy g
          (fun _ => by rw [hg0, hg1]; exact hrel) ?_
        intro Y c hc _
        have := hcapsT _ Y c hc (by omega) (Nat.le_refl _)
        simp [Op.caps] at this
      · rw [rd_mix m₁ m₂ y g X a b hdis, hg0]
      · show rd (mix m₁ m₂ y g) (X + 1) a b = x'
        rw [rd_mix m₁ m₂ y g (X + 1) a b hdis, hg1]
    | true =>
      let g : Nat → Nat → Bool := fun T Y =>
        if T ≤ X then x.getD (Y - a) false
        else if T = X + 1 then (x.map not).getD (Y - a) false
        else if T = X + 2 then (x'.map not).getD (Y - a) false
        else x'.getD (Y - a) false
      have hgdef : ∀ T Y, g T Y =
          if T ≤ X then x.getD (Y - a) false
          else if T = X + 1 then (x.map not).getD (Y - a) false
          else if T = X + 2 then (x'.map not).getD (Y - a) false
          else x'.getD (Y - a) false := fun _ _ => rfl
      have hg0 : rd g X a b = x := by
        apply rd_eq_of_get' g X a b x (by omega)
        intro i _
        rw [hgdef, ite_eq_left (Nat.le_refl X), Nat.add_sub_cancel_left]
      have hg1 : rd g (X + 1) a b = x.map not := by
        apply rd_eq_of_get' g (X + 1) a b _ (by simp; omega)
        intro i _
        rw [hgdef, ite_eq_right (by omega : ¬ X + 1 ≤ X), ite_eq_left rfl,
          Nat.add_sub_cancel_left]
      have hg2 : rd g (X + 1 + 1) a b = x'.map not := by
        apply rd_eq_of_get' g (X + 1 + 1) a b _ (by simp; omega)
        intro i _
        rw [hgdef, ite_eq_right (by omega : ¬ X + 1 + 1 ≤ X),
          ite_eq_right (by omega : ¬ X + 1 + 1 = X + 1), ite_eq_left (by omega : X + 1 + 1 = X + 2),
          Nat.add_sub_cancel_left]
      have hg3 : rd g (X + 1 + 1 + 1) a b = x' := by
        apply rd_eq_of_get' g (X + 1 + 1 + 1) a b _ (by omega)
        intro i _
        rw [hgdef, ite_eq_right (by omega : ¬ X + 1 + 1 + 1 ≤ X),
          ite_eq_right (by omega : ¬ X + 1 + 1 + 1 = X + 1),
          ite_eq_right (by omega : ¬ X + 1 + 1 + 1 = X + 2), Nat.add_sub_cancel_left]
      have hin : ∀ (α β : Bool) (Y : Nat), (emb (a, b, α, β)).In Y ↔ Iv a b Y ∨ Iv m₁ m₂ Y :=
        fun α β Y => he.mem _ Y
      have hrowK : ∀ (T : Nat) (α β : Bool), RowRel α β (rd g T a b) (rd g (T + 1) a b) →
          RowKs (mix m₁ m₂ y g) T (emb (a, b, α, β)) := by
        intro T α β hr
        refine (he.rows _ _ _).mpr ⟨fun hlt => ?_, fun hm => rowK_mix_idle m₁ m₂ y g T hy hm⟩
        rw [rowK_iff _ T a b α β hlt, rd_mix m₁ m₂ y g T a b hdis,
          rd_mix m₁ m₂ y g (T + 1) a b hdis]
        exact hr
      refine ⟨mix m₁ m₂ y g, ?_, ?_, ?_, fun T => mix_idle m₁ m₂ y g T hy⟩
      · refine ⟨edgeOK_refl _ _ _ _ _ (fun Y => by rw [hP, hin]), hrowK X true true ?_,
          edgeOK_refl _ _ _ _ _ (fun Y => by rw [hin, hin]), hrowK (X + 1) false true ?_,
          edgeOK_refl _ _ _ _ _ (fun Y => by rw [hin, hin]), hrowK (X + 1 + 1) true true ?_, ?_⟩
        · rw [hg0, hg1]; rfl
        · rw [hg1, hg2]; exact three_of_sw_true x x' hrel
        · rw [hg2, hg3]
          show x' = (x'.map not).map not
          simp [List.map_map, Function.comp_def]
        · intro Y c hc _
          have := hcapsT _ Y c hc (by omega) (by show X + 1 + 1 + 1 ≤ X + 3; omega)
          simp [Op.caps] at this
      · rw [rd_mix m₁ m₂ y g X a b hdis, hg0]
      · show rd (mix m₁ m₂ y g) (X + 1 + 1 + 1) a b = x'
        rw [rd_mix m₁ m₂ y g _ a b hdis, hg3]
  | endL p =>
    have hok' : a + p.length ≤ b := hok
    have hrel' : x = p ++ x' := hrel
    have hlen : x.length = p.length + x'.length := by rw [hrel']; simp
    let g : Nat → Nat → Bool := fun _ Y => x.getD (Y - a) false
    have hg : ∀ T, rd g T a b = x := by
      intro T
      apply rd_eq_of_get' g T a b x (by omega)
      intro i _
      simp [g]
    refine ⟨mix m₁ m₂ y g, ?_, ?_, ?_, fun T => mix_idle m₁ m₂ y g T hy⟩
    · refine single_col he caps X a b (a + p.length) b false false P Q hP hQ hd1 y hy g
        (fun _ => by rw [hg, hg]; rfl) ?_
      intro Y c hc _
      have := hcapsT _ Y c hc (by omega) (Nat.le_refl _)
      obtain ⟨_, i, hi, rfl, rfl⟩ := (mem_capList _ _ _ _ _ _).mp this
      show x.getD (a + i - a) false = p.getD i false
      rw [Nat.add_sub_cancel_left, hrel', getD_append_left' p x' i hi]
    · rw [rd_mix m₁ m₂ y g X a b hdis, hg]
    · show rd (mix m₁ m₂ y g) (X + 1) (a + p.length) b = x'
      rw [rd_mix m₁ m₂ y g (X + 1) (a + p.length) b (fun Y h1 h2 => hdis Y (by omega) h2)]
      apply rd_eq_of_get' g (X + 1) (a + p.length) b x' (by omega)
      intro i _
      show x.getD (a + p.length + i - a) false = x'.getD i false
      rw [show a + p.length + i - a = p.length + i by omega, hrel', getD_append_right']
  | endR q =>
    have hok' : a < b := hok
    have hrel' : x = x' ++ [q] := hrel
    have hlen : x.length = x'.length + 1 := by rw [hrel']; simp
    let g : Nat → Nat → Bool := fun _ Y => x.getD (Y - a) false
    have hg : ∀ T, rd g T a b = x := by
      intro T
      apply rd_eq_of_get' g T a b x (by omega)
      intro i _
      simp [g]
    refine ⟨mix m₁ m₂ y g, ?_, ?_, ?_, fun T => mix_idle m₁ m₂ y g T hy⟩
    · refine single_col he caps X a b a (b - 1) false false P Q hP hQ hd1 y hy g
        (fun _ => by rw [hg, hg]; rfl) ?_
      intro Y c hc _
      have := hcapsT _ Y c hc (by omega) (Nat.le_refl _)
      simp only [Op.caps, List.mem_singleton, Prod.mk.injEq] at this
      obtain ⟨_, rfl, rfl⟩ := this
      show x.getD (b - 1 - a) false = c
      rw [show b - 1 - a = x'.length + 0 by omega, hrel', getD_append_right']
      rfl
    · rw [rd_mix m₁ m₂ y g X a b hdis, hg]
    · show rd (mix m₁ m₂ y g) (X + 1) a (b - 1) = x'
      rw [rd_mix m₁ m₂ y g (X + 1) a (b - 1) (fun Y h1 h2 => hdis Y h1 (by omega))]
      apply rd_eq_of_get' g (X + 1) a (b - 1) x' (by omega)
      intro i hi
      show x.getD (a + i - a) false = x'.getD i false
      rw [Nat.add_sub_cancel_left, hrel', getD_append_left' x' [q] i hi]
  | newR p =>
    have hok' : a ≤ b := hok
    have hrel' : x' = x ++ p := hrel
    have hlen : x'.length = x.length + p.length := by rw [hrel']; simp
    let g : Nat → Nat → Bool := fun _ Y => x'.getD (Y - a) false
    have hg : ∀ T, rd g T a b = x := by
      intro T
      apply rd_eq_of_get' g T a b x (by omega)
      intro i hi
      show x'.getD (a + i - a) false = x.getD i false
      rw [Nat.add_sub_cancel_left, hrel', getD_append_left' x p i hi]
    refine ⟨mix m₁ m₂ y g, ?_, ?_, ?_, fun T => mix_idle m₁ m₂ y g T hy⟩
    · refine single_col he caps X a b a (b + p.length) false false P Q hP hQ hd1 y hy g
        (fun _ => by rw [hg, hg]; rfl) ?_
      intro Y c hc _
      have := hcapsT _ Y c hc (by omega) (Nat.le_refl _)
      obtain ⟨_, i, hi, rfl, rfl⟩ := (mem_capList _ _ _ _ _ _).mp this
      show x'.getD (b + i - a) false = p.getD i false
      rw [show b + i - a = x.length + i by omega, hrel', getD_append_right']
    · rw [rd_mix m₁ m₂ y g X a b hdis, hg]
    · show rd (mix m₁ m₂ y g) (X + 1) a (b + p.length) = x'
      rw [rd_mix m₁ m₂ y g (X + 1) a (b + p.length) hdis']
      apply rd_eq_of_get' g (X + 1) a (b + p.length) x' (by omega)
      intro i _
      show x'.getD (a + i - a) false = x'.getD i false
      rw [Nat.add_sub_cancel_left]
  | newL p =>
    have hok' : p.length ≤ a ∧ a ≤ b := hok
    have hrel' : x' = p ++ x := hrel
    have hlen : x'.length = p.length + x.length := by rw [hrel']; simp
    let g : Nat → Nat → Bool := fun _ Y => x'.getD (Y - (a - p.length)) false
    have hg : ∀ T, rd g T a b = x := by
      intro T
      apply rd_eq_of_get' g T a b x (by omega)
      intro i _
      show x'.getD (a + i - (a - p.length)) false = x.getD i false
      rw [show a + i - (a - p.length) = p.length + i by omega, hrel', getD_append_right']
    refine ⟨mix m₁ m₂ y g, ?_, ?_, ?_, fun T => mix_idle m₁ m₂ y g T hy⟩
    · refine single_col he caps X a b (a - p.length) b false false P Q hP hQ hd1 y hy g
        (fun _ => by rw [hg, hg]; rfl) ?_
      intro Y c hc _
      have := hcapsT _ Y c hc (by omega) (Nat.le_refl _)
      obtain ⟨_, i, hi, rfl, rfl⟩ := (mem_capList _ _ _ _ _ _).mp this
      show x'.getD (a - p.length + i - (a - p.length)) false = p.getD i false
      rw [Nat.add_sub_cancel_left, hrel', getD_append_left' p x i hi]
    · rw [rd_mix m₁ m₂ y g X a b hdis, hg]
    · show rd (mix m₁ m₂ y g) (X + 1) (a - p.length) b = x'
      rw [rd_mix m₁ m₂ y g (X + 1) (a - p.length) b hdis']
      apply rd_eq_of_get' g (X + 1) (a - p.length) b x' (by omega)
      intro i _
      show x'.getD (a - p.length + i - (a - p.length)) false = x'.getD i false
      rw [Nat.add_sub_cancel_left]

end Tiling
