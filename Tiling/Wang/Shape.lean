module

public import Tiling.Wang.Runs
public import Tiling.Wang.Region
import Lean.Elab.Tactic.Omega

/-!
# The shape of the board of a list of operations

Consecutive columns of the board of a list of operations are linked: the wires that belong to
exactly one of two consecutive columns have caps, and the columns fit together as the region
theorem asks. This holds under conditions on the numbers of wires that are stronger than those
of the runs: the main bundle is never empty, a patch stays to the south of the main bundle
behind a free wire, the piece of a cut stays to the north of the main bundle behind a free
wire, and consecutive columns of a patch or a piece share a wire.

The conditions of a patch and of a piece do not depend on the place of the main bundle; they
are stated for one place and carried over to all others.
-/

@[expose] public section

namespace Tiling

/-! ## Links between consecutive columns -/

/-- Every wire that belongs to exactly one of the sets `P` and `Q` has a cap at the time
`T`. -/
def CapAt (caps : List (Nat × Nat × Bool)) (T : Nat) (P Q : Nat → Prop) : Prop :=
  ∀ Y, ¬ (P Y ↔ Q Y) → ∃ b, (T, Y, b) ∈ caps

theorem capAt_congr {caps : List (Nat × Nat × Bool)} {T : Nat} {P P' Q Q' : Nat → Prop}
    (hP : ∀ Y, P Y ↔ P' Y) (hQ : ∀ Y, Q Y ↔ Q' Y) (h : CapAt caps T P Q) :
    CapAt caps T P' Q' := by
  intro Y hY
  exact h Y (by rw [hP, hQ]; exact hY)

theorem capAt_refl (caps : List (Nat × Nat × Bool)) (T : Nat) (P : Nat → Prop) :
    CapAt caps T P P := fun _ h => absurd Iff.rfl h

theorem capAt_mono {caps caps' : List (Nat × Nat × Bool)} {T : Nat} {P Q : Nat → Prop}
    (hsub : ∀ x ∈ caps, x ∈ caps') (h : CapAt caps T P Q) : CapAt caps' T P Q := by
  intro Y hY
  obtain ⟨b, hb⟩ := h Y hY
  exact ⟨b, hsub _ hb⟩

/-- Caps for a bundle are caps for the bundle beside an idle part. -/
theorem capAt_side {caps : List (Nat × Nat × Bool)} {T : Nat} {P Q : Nat → Prop}
    (M : Nat → Prop) (h : CapAt caps T P Q) :
    CapAt caps T (fun Y => P Y ∨ M Y) (fun Y => Q Y ∨ M Y) := by
  intro Y hY
  apply h Y
  intro hPQ
  apply hY
  show (P Y ∨ M Y) ↔ (Q Y ∨ M Y)
  rw [hPQ]

/-- The conditions between a column and the next column, which has the time `T`. -/
def Link (caps : List (Nat × Nat × Bool)) (T : Nat) (c c' : Col) : Prop :=
  CapAt caps T c.In c'.In ∧ RegLink c c' ∧ ColGood c'

/-- The conditions of a list of columns that starts at the time `T` behind the column `p`. -/
def LinkFrom (caps : List (Nat × Nat × Bool)) : Col → Nat → List Col → Prop
  | _, _, [] => True
  | p, T, c :: cs => Link caps T p c ∧ LinkFrom caps c (T + 1) cs

/-- The last column of a list, or `p` for the empty list. -/
def lastCol : Col → List Col → Col
  | p, [] => p
  | _, c :: cs => lastCol c cs

theorem lastCol_append (A B : List Col) : ∀ p, lastCol p (A ++ B) = lastCol (lastCol p A) B := by
  induction A with
  | nil => intro p; rfl
  | cons c A ih => intro p; exact ih c

theorem linkFrom_append (caps : List (Nat × Nat × Bool)) (B : List Col) :
    ∀ (A : List Col) (p : Col) (T : Nat), LinkFrom caps p T (A ++ B) ↔
      LinkFrom caps p T A ∧ LinkFrom caps (lastCol p A) (T + A.length) B := by
  intro A
  induction A with
  | nil => intro p T; simp [LinkFrom, lastCol]
  | cons c A ih =>
    intro p T
    simp only [List.cons_append, LinkFrom, lastCol, List.length_cons]
    rw [ih c (T + 1), show T + 1 + A.length = T + (A.length + 1) by omega]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- A column with the main part `ℓ, …, r - 1` and no side part may follow a column in place of
another such column. -/
theorem regLink_congr {p v c : Col} (h : RegLink p v) (h1 : v.lo = c.lo) (h2 : v.hi = c.hi)
    (h3 : v.shi ≤ v.slo) (h4 : c.shi ≤ c.slo) : RegLink p c := by
  unfold RegLink Col.south Col.north at h ⊢
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  refine ⟨by omega, ?_, fun hn => by omega, fun hn => ⟨fun hn' => by omega, ?_⟩,
    fun hs => by omega⟩
  · intro hs
    have := (a2 hs).2 (by omega)
    exact ⟨fun hs' => by omega, fun _ => by omega⟩
  · have := (a4 hn).2
    omega

/-! ## The caps of an elementary operation -/

theorem capList_cover (T Y₀ : Nat) (p : List Bool) (Y : Nat) (h1 : Y₀ ≤ Y)
    (h2 : Y < Y₀ + p.length) : ∃ c, (T, Y, c) ∈ capList T Y₀ p :=
  ⟨p.getD (Y - Y₀) false, (mem_capList _ _ _ _ _ _).mpr ⟨rfl, Y - Y₀, by omega, by omega, rfl⟩⟩

/-- The caps of an elementary operation cover the wires that end or start. -/
theorem Op.caps_cover (o : Op) (T a b : Nat) (hok : o.ok a b) :
    CapAt (o.caps T a b) T (Iv a b) (Iv (o.nlo a) (o.nhi b)) := by
  intro Y hY
  cases o with
  | sw c => exact absurd Iff.rfl hY
  | endL p =>
    simp only [Op.nlo, Op.nhi, Op.ok, Op.caps, Iv] at hY hok ⊢
    apply capList_cover
    · apply Classical.byContradiction
      intro hn
      exact hY ⟨fun h => by omega, fun h => by omega⟩
    · apply Classical.byContradiction
      intro hn
      exact hY ⟨fun h => by omega, fun h => by omega⟩
  | endR q =>
    simp only [Op.nlo, Op.nhi, Op.ok, Op.caps, Iv] at hY hok ⊢
    have hYb : Y = b - 1 := by
      apply Classical.byContradiction
      intro hn
      exact hY ⟨fun h => by omega, fun h => by omega⟩
    rw [hYb]
    exact ⟨q, List.mem_singleton.mpr rfl⟩
  | newR p =>
    simp only [Op.nlo, Op.nhi, Op.ok, Op.caps, Iv] at hY hok ⊢
    apply capList_cover
    · apply Classical.byContradiction
      intro hn
      exact hY ⟨fun h => by omega, fun h => by omega⟩
    · apply Classical.byContradiction
      intro hn
      exact hY ⟨fun h => by omega, fun h => by omega⟩
  | newL p =>
    simp only [Op.nlo, Op.nhi, Op.ok, Op.caps, Iv] at hY hok ⊢
    apply capList_cover
    · apply Classical.byContradiction
      intro hn
      exact hY ⟨fun h => by omega, fun h => by omega⟩
    · apply Classical.byContradiction
      intro hn
      exact hY ⟨fun h => by omega, fun h => by omega⟩

theorem Op.nlo_or_nhi (o : Op) (a b : Nat) : o.nlo a = a ∨ o.nhi b = b := by
  cases o with
  | sw c => exact Or.inl rfl
  | endL p => exact Or.inr rfl
  | endR q => exact Or.inl rfl
  | newR p => exact Or.inl rfl
  | newL p => exact Or.inr rfl

/-- The columns of an elementary operation are linked if columns with the same bundle are. -/
theorem link_op_cols (caps : List (Nat × Nat × Bool)) (emb : TCol → Col) (a b : Nat)
    (hsame : ∀ T α β α' β', Link caps T (emb (a, b, α, β)) (emb (a, b, α', β')))
    (o : Op) (X : Nat) (p : Col) (hp : ∀ α β, Link caps X p (emb (a, b, α, β))) :
    LinkFrom caps p X ((o.tcols a b).map emb) ∧
      ∃ α β, lastCol p ((o.tcols a b).map emb) = emb (a, b, α, β) := by
  cases o with
  | sw c =>
    cases c with
    | false => exact ⟨⟨hp _ _, trivial⟩, _, _, rfl⟩
    | true => exact ⟨⟨hp _ _, hsame _ _ _ _ _, hsame _ _ _ _ _, trivial⟩, _, _, rfl⟩
  | endL q => exact ⟨⟨hp _ _, trivial⟩, _, _, rfl⟩
  | endR q => exact ⟨⟨hp _ _, trivial⟩, _, _, rfl⟩
  | newR q => exact ⟨⟨hp _ _, trivial⟩, _, _, rfl⟩
  | newL q => exact ⟨⟨hp _ _, trivial⟩, _, _, rfl⟩

/-! ## Side bundles -/

/-- The operation can be carried out, as a truth value. -/
def Op.okb : Op → Nat → Nat → Bool
  | .sw _, a, b => decide (a < b)
  | .endL p, a, b => decide (a + p.length ≤ b)
  | .endR _, a, b => decide (a < b)
  | .newR _, a, b => decide (a ≤ b)
  | .newL p, a, b => decide (p.length ≤ a) && decide (a ≤ b)

theorem Op.okb_iff (o : Op) (a b : Nat) : o.okb a b = true ↔ o.ok a b := by
  cases o <;> simp [Op.okb, Op.ok]

/-- The conditions of a side bundle: every operation can be carried out, every bundle has the
place `pl`, and consecutive bundles are related by `ov`. -/
def sideOK (pl : Nat → Nat → Bool) (ov : Nat → Nat → Nat → Nat → Bool) :
    List Op → Nat → Nat → Bool
  | [], a, b => pl a b
  | o :: os, a, b =>
      o.okb a b && pl a b && ov a b (o.nlo a) (o.nhi b) && sideOK pl ov os (o.nlo a) (o.nhi b)

theorem sideOK_head {pl : Nat → Nat → Bool} {ov : Nat → Nat → Nat → Nat → Bool} {os : List Op}
    {a b : Nat} (h : sideOK pl ov os a b = true) : pl a b = true := by
  cases os with
  | nil => exact h
  | cons o os =>
    simp only [sideOK, Bool.and_eq_true] at h
    exact h.1.1.2

theorem sideOK_trackOK {pl : Nat → Nat → Bool} {ov : Nat → Nat → Nat → Nat → Bool} :
    ∀ (os : List Op) (a b : Nat), sideOK pl ov os a b = true → trackOK os a b := by
  intro os
  induction os with
  | nil => intro a b _; trivial
  | cons o os ih =>
    intro a b h
    simp only [sideOK, Bool.and_eq_true] at h
    exact ⟨(o.okb_iff a b).mp h.1.1.1, ih _ _ h.2⟩

theorem sideOK_clear {pl : Nat → Nat → Bool} {ov : Nat → Nat → Nat → Nat → Bool} {m₁ m₂ : Nat}
    (hpl : ∀ a b, pl a b = true → ∀ Y, Iv m₁ m₂ Y → ¬ Iv a b Y) :
    ∀ (os : List Op) (a b : Nat), sideOK pl ov os a b = true → trackClear m₁ m₂ os a b := by
  intro os
  induction os with
  | nil => intro a b h; exact hpl a b h
  | cons o os ih =>
    intro a b h
    simp only [sideOK, Bool.and_eq_true] at h
    exact ⟨hpl a b h.1.1.2, ih _ _ h.2⟩

theorem Op.nlo_add (o : Op) (a b d : Nat) (h : o.ok a b) : o.nlo (a + d) = o.nlo a + d := by
  cases o <;> simp only [Op.nlo, Op.ok] at h ⊢ <;> omega

theorem Op.nhi_add (o : Op) (a b d : Nat) (h : o.ok a b) : o.nhi (b + d) = o.nhi b + d := by
  cases o <;> simp only [Op.nhi, Op.ok] at h ⊢ <;> omega

theorem Op.ok_add (o : Op) (a b d : Nat) (h : o.ok a b) : o.ok (a + d) (b + d) := by
  cases o <;> simp only [Op.ok] at h ⊢ <;> omega

/-- The conditions of a side bundle at another place. -/
theorem sideOK_shift {pl pl' : Nat → Nat → Bool} {ov ov' : Nat → Nat → Nat → Nat → Bool}
    (d : Nat) (hpl : ∀ a b, pl a b = true → pl' (a + d) (b + d) = true)
    (hov : ∀ a b a' b', ov a b a' b' = true → ov' (a + d) (b + d) (a' + d) (b' + d) = true) :
    ∀ (os : List Op) (a b : Nat), sideOK pl ov os a b = true →
      sideOK pl' ov' os (a + d) (b + d) = true := by
  intro os
  induction os with
  | nil => intro a b h; exact hpl a b h
  | cons o os ih =>
    intro a b h
    simp only [sideOK, Bool.and_eq_true] at h ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hok := (o.okb_iff a b).mp h1
    rw [o.nlo_add a b d hok, o.nhi_add a b d hok]
    exact ⟨⟨⟨(o.okb_iff _ _).mpr (o.ok_add a b d hok), hpl _ _ h2⟩, hov _ _ _ _ h3⟩, ih _ _ h4⟩

theorem onlo_add : ∀ (os : List Op) (a b d : Nat), trackOK os a b →
    onlo os (a + d) = onlo os a + d := by
  intro os
  induction os with
  | nil => intro a b d _; rfl
  | cons o os ih =>
    intro a b d h
    simp only [onlo]
    rw [o.nlo_add a b d h.1]
    exact ih _ _ d h.2

theorem onhi_add : ∀ (os : List Op) (a b d : Nat), trackOK os a b →
    onhi os (b + d) = onhi os b + d := by
  intro os
  induction os with
  | nil => intro a b d _; rfl
  | cons o os ih =>
    intro a b d h
    simp only [onhi]
    rw [o.nhi_add a b d h.1]
    exact ih _ _ d h.2

/-- **The columns of a side bundle are linked.** -/
theorem link_track (caps : List (Nat × Nat × Bool)) (emb : TCol → Col)
    (pl : Nat → Nat → Bool) (ov : Nat → Nat → Nat → Nat → Bool)
    (hstep : ∀ T a b a' b' α β α' β', pl a b = true → pl a' b' = true →
      ((a = a' ∧ b = b') ∨ ov a b a' b' = true) → CapAt caps T (Iv a b) (Iv a' b') →
      Link caps T (emb (a, b, α, β)) (emb (a', b', α', β'))) :
    ∀ (os : List Op) (X a b : Nat) (p : Col), sideOK pl ov os a b = true →
      (∀ x ∈ tcapsL os X a b, x ∈ caps) → (∀ α β, Link caps X p (emb (a, b, α, β))) →
      LinkFrom caps p X ((tcolsL os a b).map emb) ∧
        ∀ α β, Link caps (X + owidth os) (lastCol p ((tcolsL os a b).map emb))
          (emb (onlo os a, onhi os b, α, β)) := by
  intro os
  induction os with
  | nil => intro X a b p _ _ hp; exact ⟨trivial, hp⟩
  | cons o os ih =>
    intro X a b p h hcaps hp
    have hpl' := sideOK_head (show sideOK pl ov os (o.nlo a) (o.nhi b) = true by
      simp only [sideOK, Bool.and_eq_true] at h; exact h.2)
    simp only [sideOK, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hok := (o.okb_iff a b).mp h1
    have hsame : ∀ T α β α' β', Link caps T (emb (a, b, α, β)) (emb (a, b, α', β')) :=
      fun T α β α' β' => hstep T a b a b α β α' β' h2 h2 (Or.inl ⟨rfl, rfl⟩) (capAt_refl _ _ _)
    obtain ⟨hA, α₀, β₀, hlast⟩ := link_op_cols caps emb a b hsame o X p hp
    simp only [tcapsL, List.mem_append] at hcaps
    have hnext : ∀ α β, Link caps (X + o.width) (emb (a, b, α₀, β₀))
        (emb (o.nlo a, o.nhi b, α, β)) := fun α β =>
      hstep _ a b _ _ α₀ β₀ α β h2 hpl' (Or.inr h3)
        (capAt_mono (fun x hx => hcaps x (Or.inl hx)) (o.caps_cover (X + o.width) a b hok))
    obtain ⟨hB, hend⟩ := ih (X + o.width) (o.nlo a) (o.nhi b) (emb (a, b, α₀, β₀)) h4
      (fun x hx => hcaps x (Or.inr hx)) hnext
    simp only [tcolsL, List.map_append, owidth, onlo, onhi]
    rw [linkFrom_append, lastCol_append, hlast, List.length_map, Op.tcols_length,
      ← Nat.add_assoc]
    exact ⟨⟨hA, hB⟩, hend⟩

/-- The place of a patch to the south of the wire `m`. -/
def plS (m a b : Nat) : Bool := decide (a < b → m < a)

/-- Consecutive bundles of a patch share a wire if the patch has wires. -/
def ovS (a b a' b' : Nat) : Bool := decide (a < b → max a a' < min b b')

/-- The place of a piece to the north of the wire `m`. -/
def plN (m a b : Nat) : Bool := decide (a < b → 1 ≤ a ∧ b < m)

/-- Consecutive bundles of a piece share a wire as long as the piece has wires. -/
def ovN (a b a' b' : Nat) : Bool := decide (a' < b' → max a a' < min b b')

theorem sideCol_in (m₁ m₂ : Nat) (t : TCol) (Y : Nat) :
    (sideCol m₁ m₂ t).In Y ↔ Iv t.1 t.2.1 Y ∨ Iv m₁ m₂ Y := (emb_side m₁ m₂).mem t Y

set_option linter.unusedVariables false in
/-- Two consecutive columns of a patch to the south of the idle main bundle. -/
theorem link_south (caps : List (Nat × Nat × Bool)) (m₁ m₂ : Nat) (hm : 1 ≤ m₁ ∧ m₁ < m₂)
    (T a b a' b' : Nat) (α β α' β' : Bool) (hpl : plS m₂ a b = true)
    (hpl' : plS m₂ a' b' = true) (hov : (a = a' ∧ b = b') ∨ ovS a b a' b' = true)
    (hcap : CapAt caps T (Iv a b) (Iv a' b')) :
    Link caps T (sideCol m₁ m₂ (a, b, α, β)) (sideCol m₁ m₂ (a', b', α', β')) := by
  simp only [plS, ovS, decide_eq_true_eq] at hpl hpl' hov
  have hov' : a < b → max a a' < min b b' := by
    rcases hov with ⟨h1, h2⟩ | h
    · intro h; omega
    · exact h
  refine ⟨?_, ?_, ?_⟩
  · exact capAt_congr (fun Y => (sideCol_in _ _ _ Y).symm) (fun Y => (sideCol_in _ _ _ Y).symm)
      (capAt_side (Iv m₁ m₂) hcap)
  · unfold RegLink Col.south Col.north
    simp only [sideCol]
    refine ⟨by omega, fun hs => ?_, fun hn => by omega, fun hn => by omega,
      fun _ => by first | rfl | trivial⟩
    have := hov' hs.1
    exact ⟨fun _ => by omega, fun _ => by omega⟩
  · unfold ColGood
    simp only [sideCol]
    omega

/-- Two consecutive columns of a piece to the north of the idle main bundle. -/
theorem link_north (caps : List (Nat × Nat × Bool)) (m₁ m₂ : Nat) (hm : 1 ≤ m₁ ∧ m₁ < m₂)
    (T a b a' b' : Nat) (α β α' β' : Bool) (hpl : plN m₁ a b = true)
    (hpl' : plN m₁ a' b' = true) (hov : (a = a' ∧ b = b') ∨ ovN a b a' b' = true)
    (hcap : CapAt caps T (Iv a b) (Iv a' b')) :
    Link caps T (sideCol m₁ m₂ (a, b, α, β)) (sideCol m₁ m₂ (a', b', α', β')) := by
  simp only [plN, ovN, decide_eq_true_eq] at hpl hpl' hov
  have hov' : a' < b' → max a a' < min b b' := by
    rcases hov with ⟨h1, h2⟩ | h
    · intro h; omega
    · exact h
  refine ⟨?_, ?_, ?_⟩
  · exact capAt_congr (fun Y => (sideCol_in _ _ _ Y).symm) (fun Y => (sideCol_in _ _ _ Y).symm)
      (capAt_side (Iv m₁ m₂) hcap)
  · unfold RegLink Col.south Col.north
    simp only [sideCol]
    refine ⟨by omega, fun hs => by omega, fun hn => ?_,
      fun _ => ⟨fun _ => by first | rfl | trivial, Nat.le_refl _⟩,
      fun _ => by first | rfl | trivial⟩
    have := hov' hn.1
    exact ⟨fun _ => by omega, fun _ => by omega⟩
  · unfold ColGood
    simp only [sideCol]
    omega

/-! ## The operations of a board -/

/-- What the columns that follow have to know about the last column `p` before them, if the
main bundle has the wires `ℓ, …, r - 1` at the time `X`: the caps of the edge, and the
conditions of the region theorem for a next column without a side part. -/
def Inv (caps : List (Nat × Nat × Bool)) (p : Col) (X ℓ r : Nat) : Prop :=
  CapAt caps X p.In (Iv ℓ r) ∧
    (1 ≤ ℓ → ℓ < r → ∀ c : Col, c.lo = ℓ → c.hi = r → c.shi ≤ c.slo → RegLink p c)

theorem col_in_of_main (c : Col) (h : c.shi ≤ c.slo) (Y : Nat) : c.In Y ↔ Iv c.lo c.hi Y := by
  unfold Col.In Iv
  constructor
  · rintro (h' | h')
    · exact h'
    · omega
  · exact Or.inl

theorem inv_link {caps : List (Nat × Nat × Bool)} {p : Col} {X ℓ r : Nat}
    (h : Inv caps p X ℓ r) (hℓ : 1 ≤ ℓ) (hr : ℓ < r) (c : Col) (h1 : c.lo = ℓ) (h2 : c.hi = r)
    (h3 : c.shi ≤ c.slo) : Link caps X p c := by
  refine ⟨?_, h.2 hℓ hr c h1 h2 h3, ?_⟩
  · exact capAt_congr (fun _ => Iff.rfl) (fun Y => by rw [col_in_of_main c h3, h1, h2]) h.1
  · unfold ColGood
    omega

/-- The operation can be carried out, with the conditions that the shape of the board needs:
the main bundle starts at a positive wire and is not empty; a patch stays to the south of the
main bundle behind a free wire, its consecutive columns share a wire, and it has outputs; the
piece of a cut stays to the north of the main bundle behind a free wire, and its consecutive
columns share a wire. -/
def GOp.fit : GOp → Nat → Nat → Prop
  | .elem o, ℓ, r => 1 ≤ ℓ ∧ ℓ < r ∧ o.ok ℓ r
  | .join C, ℓ, r => 1 ≤ ℓ ∧ ℓ < r ∧
      sideOK (plS r) ovS C (r + 2 + pbase C) (r + 2 + pbase C) = true ∧
      onlo C (r + 2 + pbase C) = r + 4 ∧ onhi C (r + 2 + pbase C) = r + 4 + patchLen C ∧
      1 ≤ patchLen C
  | .cut τ n, ℓ, r => 1 ≤ ℓ ∧ ℓ + n + 4 < r ∧
      sideOK (plN (ℓ + n + 4)) ovN τ ℓ (ℓ + n) = true ∧ onlo τ ℓ = onhi τ (ℓ + n)

theorem sideOK_last {pl : Nat → Nat → Bool} {ov : Nat → Nat → Nat → Nat → Bool} :
    ∀ (os : List Op) (a b : Nat), sideOK pl ov os a b = true →
      pl (onlo os a) (onhi os b) = true := by
  intro os
  induction os with
  | nil => intro a b h; exact h
  | cons o os ih =>
    intro a b h
    simp only [sideOK, Bool.and_eq_true] at h
    exact ih _ _ h.2

theorem trackClear_append (m₁ m₂ : Nat) (os' : List Op) : ∀ (os : List Op) (a b : Nat),
    trackClear m₁ m₂ os a b → trackClear m₁ m₂ os' (onlo os a) (onhi os b) →
    trackClear m₁ m₂ (os ++ os') a b := by
  intro os
  induction os with
  | nil => intro a b _ h; exact h
  | cons o os ih => intro a b h h'; exact ⟨h.1, ih _ _ h.2 h'⟩

theorem plS_clear (ℓ r a b : Nat) (h : plS r a b = true) (Y : Nat) (hY : Iv ℓ r Y) :
    ¬ Iv a b Y := by
  simp only [plS, decide_eq_true_eq] at h
  unfold Iv at hY ⊢
  omega

theorem plN_clear (m r a b : Nat) (h : plN m a b = true) (Y : Nat) (hY : Iv m r Y) :
    ¬ Iv a b Y := by
  simp only [plN, decide_eq_true_eq] at h
  unfold Iv at hY ⊢
  omega

/-- The conditions of the shape include the conditions of the runs. -/
theorem GOp.fit_ok {g : GOp} {ℓ r : Nat} (h : g.fit ℓ r) : g.ok ℓ r := by
  cases g with
  | elem o => exact h.2.2
  | join C =>
    obtain ⟨hℓ, hr, hside, hlo, hhi, hplen⟩ := h
    have hlast := sideOK_last C _ _ hside
    rw [hlo, hhi] at hlast
    refine ⟨by omega, ?_, ?_, hlo, hhi⟩
    · unfold ptrack
      rw [trackOK_append]
      refine ⟨sideOK_trackOK C _ _ hside, ?_, trivial⟩
      rw [hlo, hhi]
      show r + 4 + 0 ≤ r + 4 + patchLen C
      omega
    · unfold ptrack
      apply trackClear_append _ _ _ _ _ _ (sideOK_clear (fun a b h => plS_clear ℓ r a b h) C _ _ hside)
      rw [hlo, hhi]
      exact ⟨plS_clear ℓ r _ _ hlast, plS_clear ℓ r _ _ hlast⟩
  | cut τ n =>
    obtain ⟨hℓ, hr, hside, hfin⟩ := h
    exact ⟨by omega, sideOK_trackOK τ _ _ hside,
      sideOK_clear (fun a b h => plN_clear (ℓ + n + 4) r a b h) τ _ _ hside, hfin⟩

/-- **The columns of an operation are linked.** -/
theorem link_gop (caps : List (Nat × Nat × Bool)) (g : GOp) (X ℓ r : Nat) (p : Col)
    (hfit : g.fit ℓ r) (hcaps : ∀ x ∈ g.caps X ℓ r, x ∈ caps) (hp : Inv caps p X ℓ r) :
    LinkFrom caps p X (g.cols ℓ r) ∧
      Inv caps (lastCol p (g.cols ℓ r)) (X + g.width) (g.nlo ℓ) (g.nhi r) := by
  cases g with
  | elem o =>
    obtain ⟨hℓ, hr, hok⟩ := hfit
    have hsame : ∀ T α β α' β',
        Link caps T (mainCol (ℓ, r, α, β)) (mainCol (ℓ, r, α', β')) := by
      intro T α β α' β'
      refine ⟨?_, ?_, ?_⟩
      · exact capAt_congr (fun Y => (mainCol_in _ Y).symm) (fun Y => (mainCol_in _ Y).symm)
          (capAt_refl caps T (Iv ℓ r))
      · unfold RegLink Col.south Col.north
        dsimp only [mainCol]
        exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega,
          fun h => by omega⟩
      · unfold ColGood
        dsimp only [mainCol]
        omega
    obtain ⟨hA, α₀, β₀, hlast⟩ := link_op_cols caps mainCol ℓ r hsame o X p
      (fun α β => inv_link hp hℓ hr _ rfl rfl (Nat.le_refl 1))
    show LinkFrom caps p X ((o.tcols ℓ r).map mainCol) ∧
      Inv caps (lastCol p ((o.tcols ℓ r).map mainCol)) (X + o.width) (o.nlo ℓ) (o.nhi r)
    rw [hlast]
    refine ⟨hA, ?_, ?_⟩
    · exact capAt_congr (fun Y => (mainCol_in _ Y).symm) (fun _ => Iff.rfl)
        (capAt_mono hcaps (o.caps_cover (X + o.width) ℓ r hok))
    · intro hℓ' hr' c h1 h2 h3
      have := o.nlo_or_nhi ℓ r
      unfold RegLink Col.south Col.north
      dsimp only [mainCol]
      exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega,
        fun h => by omega⟩
  | join C =>
    obtain ⟨hℓ, hr, hside, hlo, hhi, hplen⟩ := hfit
    have hcols : (GOp.join C).cols ℓ r =
        (tcolsL C (r + 2 + pbase C) (r + 2 + pbase C)).map (sideCol ℓ r) ++
          [sideCol ℓ r (r + 4, r + 4 + patchLen C, false, false)] := by
      show (tcolsL (ptrack C) _ _).map _ = _
      unfold ptrack
      rw [tcolsL_append, List.map_append, hlo, hhi]
      rfl
    have hcapsC : ∀ x ∈ tcapsL C X (r + 2 + pbase C) (r + 2 + pbase C), x ∈ caps := by
      intro x hx
      apply hcaps x
      show x ∈ tcapsL (ptrack C) X _ _ ++ _
      unfold ptrack
      rw [tcapsL_append]
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hx)))
    obtain ⟨hA, hend⟩ := link_track caps (sideCol ℓ r) (plS r) ovS
      (fun T a b a' b' α β α' β' h1 h2 h3 h4 =>
        link_south caps ℓ r ⟨hℓ, hr⟩ T a b a' b' α β α' β' h1 h2 h3 h4)
      C X _ _ p hside hcapsC (fun α β => inv_link hp hℓ hr _ rfl rfl (Nat.le_refl _))
    rw [hlo, hhi] at hend
    rw [hcols, linkFrom_append, lastCol_append, List.length_map, tcolsL_length]
    refine ⟨⟨hA, hend false false, trivial⟩, ?_, ?_⟩
    · intro Y hY
      show ∃ b, (X + owidth (ptrack C), Y, b) ∈ caps
      have hY2 : ¬ ((Iv (r + 4) (r + 4 + patchLen C) Y ∨ Iv ℓ r Y) ↔ Iv ℓ (r + 4 + patchLen C) Y) := by
        intro h'
        apply hY
        show (sideCol ℓ r (r + 4, r + 4 + patchLen C, false, false)).In Y ↔ _
        rw [sideCol_in]
        exact h'
      have hY' : r ≤ Y ∧ Y < r + 4 := by
        apply Classical.byContradiction
        intro hn
        apply hY2
        unfold Iv
        constructor
        · intro h; omega
        · intro h; omega
      obtain ⟨c, hc⟩ := capList_cover (X + owidth (ptrack C)) r zero4 Y hY'.1 hY'.2
      exact ⟨c, hcaps _ (List.mem_append.mpr (Or.inr hc))⟩
    · intro hℓ' hr' c h1 h2 h3
      have h1' : c.lo = ℓ := h1
      have h2' : c.hi = r + 4 + patchLen C := h2
      show RegLink (sideCol ℓ r (r + 4, r + 4 + patchLen C, false, false)) c
      unfold RegLink Col.south Col.north
      dsimp only [sideCol]
      exact ⟨by omega, fun hs => ⟨fun hs' => by omega, fun _ => by omega⟩, fun hn => by omega,
        fun hn => by omega, fun hs => by omega⟩
  | cut τ n =>
    obtain ⟨hℓ, hr, hside, hfin⟩ := hfit
    show LinkFrom caps p X
        (mainCol (ℓ, r, false, false) :: (tcolsL τ ℓ (ℓ + n)).map (sideCol (ℓ + n + 4) r)) ∧
      Inv caps (lastCol p (mainCol (ℓ, r, false, false) ::
        (tcolsL τ ℓ (ℓ + n)).map (sideCol (ℓ + n + 4) r))) (X + (1 + owidth τ)) (ℓ + n + 4) r
    have hfirst : Link caps X p (mainCol (ℓ, r, false, false)) :=
      inv_link hp hℓ (by omega) _ rfl rfl (Nat.le_refl 1)
    have hcut : ∀ α β, Link caps (X + 1) (mainCol (ℓ, r, false, false))
        (sideCol (ℓ + n + 4) r (ℓ, ℓ + n, α, β)) := by
      intro α β
      refine ⟨?_, ?_, ?_⟩
      · intro Y hY
        rw [mainCol_in, sideCol_in] at hY
        have hY' : ℓ + n ≤ Y ∧ Y < ℓ + n + 4 := by
          apply Classical.byContradiction
          intro hn
          apply hY
          unfold Iv
          dsimp only
          constructor
          · intro h; omega
          · intro h; omega
        obtain ⟨c, hc⟩ := capList_cover (X + 1) (ℓ + n) zero4 Y hY'.1 hY'.2
        exact ⟨c, hcaps _ (List.mem_append.mpr (Or.inl hc))⟩
      · unfold RegLink Col.south Col.north
        dsimp only [mainCol, sideCol]
        exact ⟨by omega, fun hs => by omega, fun hn => ⟨fun hn' => by omega, fun _ => by omega⟩,
          fun hn => by omega, fun hs => by omega⟩
      · unfold ColGood
        dsimp only [sideCol]
        omega
    obtain ⟨hB, hend⟩ := link_track caps (sideCol (ℓ + n + 4) r) (plN (ℓ + n + 4)) ovN
      (fun T a b a' b' α β α' β' h1 h2 h3 h4 =>
        link_north caps (ℓ + n + 4) r ⟨by omega, hr⟩ T a b a' b' α β α' β' h1 h2 h3 h4)
      τ (X + 1) ℓ (ℓ + n) (mainCol (ℓ, r, false, false)) hside
      (fun x hx => hcaps x (List.mem_append.mpr (Or.inr hx))) hcut
    refine ⟨⟨hfirst, hB⟩, ?_⟩
    have hv := hend false false
    rw [hfin] at hv
    show Inv caps (lastCol (mainCol (ℓ, r, false, false))
      ((tcolsL τ ℓ (ℓ + n)).map (sideCol (ℓ + n + 4) r))) (X + (1 + owidth τ)) (ℓ + n + 4) r
    rw [← Nat.add_assoc]
    refine ⟨?_, ?_⟩
    · exact capAt_congr (fun _ => Iff.rfl)
        (fun Y => by
          rw [sideCol_in]
          exact ⟨fun h => h.elim (fun h' => absurd h' (iv_empty _ Y)) id, Or.inr⟩) hv.1
    · intro _ _ c h1 h2 h3
      exact regLink_congr hv.2.1 h1.symm h2.symm (Nat.le_refl _) h3

/-- All operations of the list can be carried out, with the conditions of the shape. -/
def gfit : List GOp → Nat → Nat → Prop
  | [], _, _ => True
  | g :: gs, ℓ, r => g.fit ℓ r ∧ gfit gs (g.nlo ℓ) (g.nhi r)

theorem gfit_append (gs gs' : List GOp) : ∀ (ℓ r : Nat),
    gfit (gs ++ gs') ℓ r ↔ gfit gs ℓ r ∧ gfit gs' (gnlo gs ℓ) (gnhi gs r) := by
  induction gs with
  | nil => intro ℓ r; simp [gfit, gnlo, gnhi]
  | cons g gs ih =>
    intro ℓ r
    simp only [List.cons_append, gfit, gnlo, gnhi, ih, and_assoc]

theorem gfit_gok : ∀ (gs : List GOp) (ℓ r : Nat), gfit gs ℓ r → gok gs ℓ r := by
  intro gs
  induction gs with
  | nil => intro ℓ r _; trivial
  | cons g gs ih => intro ℓ r h; exact ⟨GOp.fit_ok h.1, ih _ _ h.2⟩

/-- **The columns of a list of operations are linked.** -/
theorem link_gops (caps : List (Nat × Nat × Bool)) : ∀ (gs : List GOp) (X ℓ r : Nat) (p : Col),
    gfit gs ℓ r → (∀ x ∈ gcaps gs X ℓ r, x ∈ caps) → Inv caps p X ℓ r →
    LinkFrom caps p X (gcols gs ℓ r) ∧
      Inv caps (lastCol p (gcols gs ℓ r)) (X + gwidth gs) (gnlo gs ℓ) (gnhi gs r) := by
  intro gs
  induction gs with
  | nil => intro X ℓ r p _ _ hp; exact ⟨trivial, hp⟩
  | cons g gs ih =>
    intro X ℓ r p hfit hcaps hp
    simp only [gcaps, List.mem_append] at hcaps
    obtain ⟨hA, hinv⟩ := link_gop caps g X ℓ r p hfit.1 (fun x hx => hcaps x (Or.inl hx)) hp
    obtain ⟨hB, hend⟩ := ih (X + g.width) (g.nlo ℓ) (g.nhi r) _ hfit.2
      (fun x hx => hcaps x (Or.inr hx)) hinv
    simp only [gcols, gwidth, gnlo, gnhi]
    rw [linkFrom_append, lastCol_append, GOp.cols_length, ← Nat.add_assoc]
    exact ⟨⟨hA, hB⟩, hend⟩

/-! ## Boards with linked columns -/

theorem linkFrom_good (caps : List (Nat × Nat × Bool)) : ∀ (cols : List Col) (p : Col) (T : Nat),
    LinkFrom caps p T cols → ∀ c ∈ cols, ColGood c := by
  intro cols
  induction cols with
  | nil => intro p T _ c hc; simp at hc
  | cons c₀ cs ih =>
    intro p T h c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact h.1.2.2
    · exact ih c₀ (T + 1) h.2 c hc'

theorem linkFrom_get (caps : List (Nat × Nat × Bool)) : ∀ (cols : List Col) (p : Col) (T : Nat),
    LinkFrom caps p T cols → ∀ i c c', cols[i]? = some c → cols[i + 1]? = some c' →
      Link caps (T + i + 1) c c' := by
  intro cols
  induction cols with
  | nil => intro p T _ i c c' h; simp at h
  | cons c₀ cs ih =>
    intro p T h i c c' h1 h2
    rw [List.getElem?_cons_succ] at h2
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero] at h1
      cases h1
      cases cs with
      | nil => simp at h2
      | cons c₁ cs =>
        rw [List.getElem?_cons_zero] at h2
        cases h2
        exact h.2.1
    | succ j =>
      rw [List.getElem?_cons_succ] at h1
      have := ih c₀ (T + 1) h.2 j c c' h1 h2
      rw [show T + (j + 1) + 1 = T + 1 + j + 1 by omega]
      exact this

theorem lastCol_getElem? : ∀ (cols : List Col) (p : Col), cols ≠ [] →
    cols[cols.length - 1]? = some (lastCol p cols) := by
  intro cols
  induction cols with
  | nil => intro p h; exact absurd rfl h
  | cons c cs ih =>
    intro p _
    cases cs with
    | nil => rfl
    | cons c' cs' =>
      have := ih c (by simp)
      simp only [List.length_cons, Nat.add_sub_cancel] at this ⊢
      rw [List.getElem?_cons_succ]
      exact this

/-- A bound for the wires of a list of columns. -/
def colBound (cols : List Col) : Nat := (cols.map (fun c => c.hi + c.shi)).sum

theorem le_colBound : ∀ (cols : List Col) (c : Col), c ∈ cols → c.hi + c.shi ≤ colBound cols := by
  intro cols
  induction cols with
  | nil => intro c hc; simp at hc
  | cons c₀ cs ih =>
    intro c hc
    simp only [colBound, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hc with rfl | hc'
    · omega
    · have := ih c hc'
      unfold colBound at this
      omega

/-- The column of a time, or a column without wires. -/
def colT (X₀ : Nat) (cols : List Col) (X : Nat) : Col :=
  (cols[X - X₀]?).getD ⟨1, 1, false, false, 1, 1, false, false⟩

theorem colT_eq {X₀ : Nat} {cols : List Col} {X : Nat} {c : Col} (h : cols[X - X₀]? = some c) :
    colT X₀ cols X = c := by
  simp [colT, h]

theorem Board.colAt_eq (B : Board) (X : Nat) (h1 : B.X₀ ≤ X) (h2 : X < B.X₀ + B.cols.length) :
    ∃ c, B.cols[X - B.X₀]? = some c ∧ B.colAt X = some c ∧ c ∈ B.cols := by
  have hlt : X - B.X₀ < B.cols.length := by omega
  refine ⟨B.cols[X - B.X₀], List.getElem?_eq_getElem hlt, ?_, List.getElem_mem hlt⟩
  unfold Board.colAt
  rw [ite_eq_left h1]
  exact List.getElem?_eq_getElem hlt

theorem Board.colAt_ge (B : Board) (X : Nat) (h : B.X₀ + B.cols.length ≤ X) :
    B.colAt X = none := by
  unfold Board.colAt
  rw [ite_eq_left (by omega : B.X₀ ≤ X)]
  exact List.getElem?_eq_none (by omega)

theorem Board.mem_of_colAt (B : Board) {X : Nat} {c : Col} (h : B.colAt X = some c) :
    c ∈ B.cols ∧ B.X₀ ≤ X ∧ X < B.X₀ + B.cols.length := by
  unfold Board.colAt at h
  by_cases hx : B.X₀ ≤ X
  · rw [ite_eq_left hx] at h
    have hlt := (List.getElem?_eq_some_iff.mp h).1
    exact ⟨List.mem_of_getElem? h, hx, by omega⟩
  · rw [ite_eq_right hx] at h
    simp at h

/-- **A board with linked columns is well formed.** -/
theorem Board.wf_of_links (B : Board) (hX : 1 ≤ B.X₀) (p₀ : Col)
    (hlink : LinkFrom B.caps p₀ B.X₀ B.cols)
    (hfirst : ∃ c₀ rest, B.cols = c₀ :: rest ∧ CapAt B.caps B.X₀ (fun _ => False) c₀.In)
    (hlast : CapAt B.caps (B.X₀ + B.cols.length) (lastCol p₀ B.cols).In (fun _ => False)) :
    B.WF := by
  have hgood := linkFrom_good B.caps B.cols p₀ B.X₀ hlink
  refine ⟨hX, ?_, ?_, ?_⟩
  · intro X c hc
    have g := hgood c (B.mem_of_colAt hc).1
    unfold ColGood at g
    exact ⟨g.1, fun h => (g.2.2 h).1⟩
  · intro X c hc h1 h2
    have g := hgood c (B.mem_of_colAt hc).1
    unfold ColGood at g
    exact (g.2.2 h2).2
  · intro T Y hne
    obtain ⟨c₀, rest, hcols, hcap0⟩ := hfirst
    have hn : 1 ≤ B.cols.length := by rw [hcols]; simp
    by_cases h1 : T < B.X₀
    · exact absurd ⟨fun h => absurd h (B.cell_lt _ Y (by omega)),
        fun h => absurd h (B.cell_lt T Y h1)⟩ hne
    by_cases h2 : T = B.X₀
    · subst h2
      have hc0 : B.colAt B.X₀ = some c₀ := by
        unfold Board.colAt
        rw [ite_eq_left (Nat.le_refl _), Nat.sub_self, hcols]
        rfl
      apply hcap0 Y
      intro h'
      apply hne
      rw [B.cell_iff_in hc0 Y, ← h']
      exact ⟨fun h => absurd h (B.cell_lt _ Y (by omega)), False.elim⟩
    by_cases h3 : T < B.X₀ + B.cols.length
    · obtain ⟨c, hc1, hc2, _⟩ := B.colAt_eq (T - 1) (by omega) (by omega)
      obtain ⟨c', hc1', hc2', _⟩ := B.colAt_eq T (by omega) h3
      rw [show T - B.X₀ = T - 1 - B.X₀ + 1 by omega] at hc1'
      have hl := linkFrom_get B.caps B.cols p₀ B.X₀ hlink _ c c' hc1 hc1'
      rw [show B.X₀ + (T - 1 - B.X₀) + 1 = T by omega] at hl
      apply hl.1 Y
      rw [← B.cell_iff_in hc2 Y, ← B.cell_iff_in hc2' Y]
      exact hne
    by_cases h4 : T = B.X₀ + B.cols.length
    · subst h4
      have hne' : B.cols ≠ [] := by rw [hcols]; simp
      have hl := lastCol_getElem? B.cols p₀ hne'
      have hc : B.colAt (B.X₀ + B.cols.length - 1) = some (lastCol p₀ B.cols) := by
        unfold Board.colAt
        rw [ite_eq_left (by omega : B.X₀ ≤ B.X₀ + B.cols.length - 1),
          show B.X₀ + B.cols.length - 1 - B.X₀ = B.cols.length - 1 by omega]
        exact hl
      apply hlast Y
      intro h'
      apply hne
      rw [B.cell_iff_in hc Y, h']
      have hnone := B.colAt_ge (B.X₀ + B.cols.length) (Nat.le_refl _)
      exact ⟨False.elim, fun ⟨c, hc', _⟩ => by rw [hnone] at hc'; simp at hc'⟩
    · have hnone := B.colAt_ge T (by omega)
      have hnone' := B.colAt_ge (T - 1) (by omega)
      exact absurd ⟨fun ⟨c, hc', _⟩ => by rw [hnone'] at hc'; simp at hc',
        fun ⟨c, hc', _⟩ => by rw [hnone] at hc'; simp at hc'⟩ hne

/-- **The cells of a board with linked columns form a region.** -/
theorem Board.isRegion_of_links (B : Board) (hX : 1 ≤ B.X₀) (p₀ : Col)
    (hlink : LinkFrom B.caps p₀ B.X₀ B.cols)
    (hfirst : ∃ c₀ rest, B.cols = c₀ :: rest ∧ c₀.shi ≤ c₀.slo)
    (hlast : ∃ A cl, B.cols = A ++ [cl] ∧ cl.shi ≤ cl.slo) : IsRegion B.S := by
  have hgood := linkFrom_good B.caps B.cols p₀ B.X₀ hlink
  obtain ⟨c₀, rest, hcols, hc0⟩ := hfirst
  obtain ⟨A, cl, hcols', hcl⟩ := hlast
  have hn : 1 ≤ B.cols.length := by rw [hcols]; simp
  have F : Fits B.X₀ (B.X₀ + B.cols.length) (B.X₀ + B.cols.length + colBound B.cols + 1)
      (colT B.X₀ B.cols) := by
    refine ⟨hX, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · intro X h1 h2
      obtain ⟨c, hc1, _, hmem⟩ := B.colAt_eq X h1 h2
      rw [colT_eq hc1]
      have := le_colBound B.cols c hmem
      exact ⟨hgood c hmem, by omega, by omega⟩
    · intro X h1 h2
      obtain ⟨c, hc1, _, _⟩ := B.colAt_eq X h1 (by omega)
      obtain ⟨c', hc1', _, _⟩ := B.colAt_eq (X + 1) (by omega) h2
      rw [colT_eq hc1, colT_eq hc1']
      rw [show X + 1 - B.X₀ = X - B.X₀ + 1 by omega] at hc1'
      exact (linkFrom_get B.caps B.cols p₀ B.X₀ hlink _ c c' hc1 hc1').2.1
    · have : B.cols[B.X₀ - B.X₀]? = some c₀ := by rw [Nat.sub_self, hcols]; rfl
      rw [colT_eq this]
      exact hc0
    · have : B.cols[B.X₀ + B.cols.length - 1 - B.X₀]? = some cl := by
        rw [show B.X₀ + B.cols.length - 1 - B.X₀ = B.cols.length - 1 by omega, hcols']
        simp
      rw [colT_eq this]
      exact hcl
  have hreg := isRegion_of_fits F
  have hS : B.S = fun p : Cell => 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
      SN B.X₀ (B.X₀ + B.cols.length) (colT B.X₀ B.cols) p.1.toNat p.2.toNat := by
    funext p
    apply propext
    unfold Board.S
    constructor
    · rintro ⟨h1, h2, c, hc, hin⟩
      obtain ⟨_, h3, h4⟩ := B.mem_of_colAt hc
      obtain ⟨c', hc1, hc2, _⟩ := B.colAt_eq _ h3 h4
      rw [hc] at hc2
      cases hc2
      exact ⟨h1, h2, h3, h4, by rw [colT_eq hc1]; exact hin⟩
    · rintro ⟨h1, h2, h3, h4, hin⟩
      obtain ⟨c', hc1, hc2, _⟩ := B.colAt_eq _ h3 h4
      rw [colT_eq hc1] at hin
      exact ⟨h1, h2, c', hc2, hin⟩
  rw [hS]
  exact hreg

/-! ## The board of a complete list -/

theorem GOp.cols_head (g : GOp) (ℓ r : Nat) :
    ∃ c rest, g.cols ℓ r = c :: rest ∧ c.lo = ℓ ∧ c.hi = r ∧ c.shi ≤ c.slo := by
  cases g with
  | elem o =>
    obtain ⟨α, β, rest, h⟩ := o.tcols_head ℓ r
    exact ⟨mainCol (ℓ, r, α, β), rest.map mainCol, by simp [GOp.cols, h], rfl, rfl,
      Nat.le_refl 1⟩
  | join C =>
    have : ∃ α β rest, tcolsL (ptrack C) (r + 2 + pbase C) (r + 2 + pbase C) =
        (r + 2 + pbase C, r + 2 + pbase C, α, β) :: rest := by
      cases C with
      | nil => exact ⟨_, _, _, rfl⟩
      | cons o C =>
        obtain ⟨α, β, rest, h⟩ := o.tcols_head (r + 2 + pbase (o :: C)) (r + 2 + pbase (o :: C))
        exact ⟨α, β, _, by simp only [ptrack, List.cons_append, tcolsL, h]; rfl⟩
    obtain ⟨α, β, rest, h⟩ := this
    exact ⟨sideCol ℓ r (r + 2 + pbase C, r + 2 + pbase C, α, β), rest.map (sideCol ℓ r),
      by simp [GOp.cols, h], rfl, rfl, Nat.le_refl _⟩
  | cut τ n => exact ⟨_, _, rfl, rfl, rfl, Nat.le_refl 1⟩

/-- The operations of a complete list can be carried out, with the conditions of the shape,
and no wire is left at the end. -/
def BoardFit (ops : List GOp) (ℓ₀ : Nat) : Prop :=
  gfit (closeOps ops) ℓ₀ (ℓ₀ + 1) ∧ gnlo (closeOps ops) ℓ₀ = gnhi (closeOps ops) (ℓ₀ + 1)

theorem BoardFit.ok {ops : List GOp} {ℓ₀ : Nat} (h : BoardFit ops ℓ₀) : BoardOK ops ℓ₀ :=
  ⟨gfit_gok _ _ _ h.1, h.2⟩

/-- The columns of the board of a complete list are linked. -/
theorem boardOf_links (ops : List GOp) (X₀ ℓ₀ : Nat) (hfit : BoardFit ops ℓ₀) :
    LinkFrom (boardOf ops X₀ ℓ₀).caps (mainCol (ℓ₀, ℓ₀ + 1, false, false)) X₀
        (boardOf ops X₀ ℓ₀).cols ∧
      CapAt (boardOf ops X₀ ℓ₀).caps (X₀ + (boardOf ops X₀ ℓ₀).cols.length)
        (lastCol (mainCol (ℓ₀, ℓ₀ + 1, false, false)) (boardOf ops X₀ ℓ₀).cols).In
        (fun _ => False) := by
  have hinv : Inv (boardOf ops X₀ ℓ₀).caps (mainCol (ℓ₀, ℓ₀ + 1, false, false)) X₀ ℓ₀
      (ℓ₀ + 1) := by
    refine ⟨?_, ?_⟩
    · exact capAt_congr (fun Y => (mainCol_in _ Y).symm) (fun _ => Iff.rfl)
        (capAt_refl _ X₀ (Iv ℓ₀ (ℓ₀ + 1)))
    · intro _ _ c h1 h2 h3
      unfold RegLink Col.south Col.north
      dsimp only [mainCol]
      exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega,
        fun h => by omega⟩
  obtain ⟨h1, h2⟩ := link_gops (boardOf ops X₀ ℓ₀).caps (closeOps ops) X₀ ℓ₀ (ℓ₀ + 1) _ hfit.1
    (fun x hx => List.mem_cons_of_mem _ hx) hinv
  refine ⟨h1, ?_⟩
  show CapAt _ (X₀ + (gcols (closeOps ops) ℓ₀ (ℓ₀ + 1)).length) _ _
  rw [gcols_length]
  refine capAt_congr (fun _ => Iff.rfl) (fun Y => ?_) h2.1
  rw [hfit.2]
  exact ⟨fun h => absurd h (iv_empty _ Y), False.elim⟩

theorem boardOf_first (ops : List GOp) (X₀ ℓ₀ : Nat) :
    ∃ c₀ rest, (boardOf ops X₀ ℓ₀).cols = c₀ :: rest ∧ c₀.lo = ℓ₀ ∧ c₀.hi = ℓ₀ + 1 ∧
      c₀.shi ≤ c₀.slo := by
  show ∃ c₀ rest, gcols (closeOps ops) ℓ₀ (ℓ₀ + 1) = c₀ :: rest ∧ _
  unfold closeOps
  cases ops with
  | nil =>
    obtain ⟨c, rest, h, h1, h2, h3⟩ := (GOp.elem (.endL [false])).cols_head ℓ₀ (ℓ₀ + 1)
    exact ⟨c, rest ++ _, by simp only [List.nil_append, gcols, h]; rfl, h1, h2, h3⟩
  | cons g gs =>
    obtain ⟨c, rest, h, h1, h2, h3⟩ := g.cols_head ℓ₀ (ℓ₀ + 1)
    exact ⟨c, rest ++ _, by simp only [List.cons_append, gcols, h]; rfl, h1, h2, h3⟩

theorem boardOf_last (ops : List GOp) (X₀ ℓ₀ : Nat) :
    ∃ A cl, (boardOf ops X₀ ℓ₀).cols = A ++ [cl] ∧ cl.shi ≤ cl.slo := by
  refine ⟨gcols ops ℓ₀ (ℓ₀ + 1),
    mainCol (gnlo ops ℓ₀, gnhi ops (ℓ₀ + 1), false, false), ?_, Nat.le_refl 1⟩
  show gcols (closeOps ops) ℓ₀ (ℓ₀ + 1) = _
  unfold closeOps
  rw [gcols_append]
  rfl

/-- **The board of a complete list is well formed.** -/
theorem boardOf_wf (ops : List GOp) (X₀ ℓ₀ : Nat) (hX : 1 ≤ X₀) (hfit : BoardFit ops ℓ₀) :
    (boardOf ops X₀ ℓ₀).WF := by
  obtain ⟨hlink, hlast⟩ := boardOf_links ops X₀ ℓ₀ hfit
  obtain ⟨c₀, rest, hcols, h1, h2, h3⟩ := boardOf_first ops X₀ ℓ₀
  refine Board.wf_of_links _ hX _ hlink ⟨c₀, rest, hcols, ?_⟩ hlast
  intro Y hY
  have hYℓ : Y = ℓ₀ := by
    apply Classical.byContradiction
    intro hn
    apply hY
    rw [col_in_of_main c₀ h3, h1, h2]
    unfold Iv
    exact ⟨False.elim, fun h => by omega⟩
  rw [hYℓ]
  exact ⟨false, List.mem_cons_self⟩

/-- **The cells of the board of a complete list form a region.** -/
theorem boardOf_isRegion (ops : List GOp) (X₀ ℓ₀ : Nat) (hX : 1 ≤ X₀) (hfit : BoardFit ops ℓ₀) :
    IsRegion (boardOf ops X₀ ℓ₀).S := by
  obtain ⟨hlink, _⟩ := boardOf_links ops X₀ ℓ₀ hfit
  obtain ⟨c₀, rest, hcols, _, _, h3⟩ := boardOf_first ops X₀ ℓ₀
  exact Board.isRegion_of_links _ hX _ hlink ⟨c₀, rest, hcols, h3⟩ (boardOf_last ops X₀ ℓ₀)

end Tiling
