module

public import Tiling.Wang.Board
import Lean.Elab.Tactic.Omega

/-!
# The conditions of a board, column by column

The condition that edge bits satisfy a board is restated by a recursion over the columns:
at every time the edge bits respect the caps on the wires that start or end there, and every
column satisfies its condition. In this form the conditions of consecutive parts of a board
can be separated, and edge bits for the parts can be combined.
-/

@[expose] public section

namespace Tiling

/-- The interval of the wires `a, …, b - 1`. -/
def Iv (a b : Nat) (Y : Nat) : Prop := a ≤ Y ∧ Y < b

/-- The condition at the time `T` between a column with the wires `P` and the next column with
the wires `Q`: the caps on the wires that belong to exactly one of the two are respected. -/
def EdgeOK (h : Nat → Nat → Bool) (caps : List (Nat × Nat × Bool)) (T : Nat) (P Q : Nat → Prop) :
    Prop :=
  ∀ Y b, (T, Y, b) ∈ caps → ¬ (P Y ↔ Q Y) → h T Y = b

/-- The conditions of a list of columns that starts at the time `X` after a column with the
wires `P` and is followed by a column with the wires `Q`. -/
def SatTo (h : Nat → Nat → Bool) (caps : List (Nat × Nat × Bool)) (Q : Nat → Prop) :
    (Nat → Prop) → Nat → List Col → Prop
  | P, X, [] => EdgeOK h caps X P Q
  | P, X, c :: cs => EdgeOK h caps X P c.In ∧ RowKs h X c ∧ SatTo h caps Q c.In (X + 1) cs

theorem edgeOK_congr {h : Nat → Nat → Bool} {caps : List (Nat × Nat × Bool)} {T : Nat}
    {P P' Q Q' : Nat → Prop} (hP : ∀ Y, P Y ↔ P' Y) (hQ : ∀ Y, Q Y ↔ Q' Y) :
    EdgeOK h caps T P Q ↔ EdgeOK h caps T P' Q' := by
  unfold EdgeOK
  constructor
  · intro H Y b hb hx
    exact H Y b hb (by rw [hP, hQ]; exact hx)
  · intro H Y b hb hx
    exact H Y b hb (by rw [← hP, ← hQ]; exact hx)

theorem edgeOK_refl (h : Nat → Nat → Bool) (caps : List (Nat × Nat × Bool)) (T : Nat)
    (P Q : Nat → Prop) (hPQ : ∀ Y, P Y ↔ Q Y) : EdgeOK h caps T P Q := by
  intro Y b _ hx
  exact absurd (hPQ Y) hx

theorem satTo_congr {h : Nat → Nat → Bool} {caps : List (Nat × Nat × Bool)} {Q Q' : Nat → Prop}
    (hQ : ∀ Y, Q Y ↔ Q' Y) : ∀ (cols : List Col) (P P' : Nat → Prop) (X : Nat),
    (∀ Y, P Y ↔ P' Y) → (SatTo h caps Q P X cols ↔ SatTo h caps Q' P' X cols) := by
  intro cols
  induction cols with
  | nil => intro P P' X hP; exact edgeOK_congr hP hQ
  | cons c cs ih =>
    intro P P' X hP
    simp only [SatTo]
    rw [edgeOK_congr hP (fun _ => Iff.rfl), ih c.In c.In (X + 1) (fun _ => Iff.rfl)]

/-- The wires of the first column of a list, or `Q` for the empty list. -/
def headIn (Q : Nat → Prop) : List Col → Nat → Prop
  | [] => Q
  | c :: _ => c.In

/-- The wires of the last column of a list, or `P` for the empty list. -/
def lastIn (P : Nat → Prop) : List Col → Nat → Prop
  | [] => P
  | c :: cs => lastIn c.In cs

/-- **The conditions of two consecutive lists of columns.** -/
theorem satTo_append (h : Nat → Nat → Bool) (caps : List (Nat × Nat × Bool)) (Q : Nat → Prop)
    (B : List Col) : ∀ (A : List Col) (P : Nat → Prop) (X : Nat),
    SatTo h caps Q P X (A ++ B) ↔
      SatTo h caps (headIn Q B) P X A ∧ SatTo h caps Q (headIn Q B) (X + A.length) B := by
  intro A
  induction A with
  | nil =>
    intro P X
    simp only [List.nil_append, SatTo, List.length_nil, Nat.add_zero]
    cases B with
    | nil =>
      simp only [SatTo, headIn]
      exact ⟨fun H => ⟨H, edgeOK_refl h caps X Q Q (fun _ => Iff.rfl)⟩, fun H => H.1⟩
    | cons b B =>
      simp only [SatTo, headIn]
      exact ⟨fun H => ⟨H.1, edgeOK_refl h caps X _ _ (fun _ => Iff.rfl), H.2⟩,
        fun H => ⟨H.1, H.2.2⟩⟩
  | cons c A ih =>
    intro P X
    simp only [List.cons_append, SatTo, List.length_cons]
    rw [ih c.In (X + 1), show X + 1 + A.length = X + (A.length + 1) by omega]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩

/-- The conditions of a list of columns, with the condition at its end separated. -/
theorem satTo_end (h : Nat → Nat → Bool) (caps : List (Nat × Nat × Bool)) (Q : Nat → Prop) :
    ∀ (cols : List Col) (P : Nat → Prop) (X : Nat),
    SatTo h caps Q P X cols ↔
      SatTo h caps (lastIn P cols) P X cols ∧
        EdgeOK h caps (X + cols.length) (lastIn P cols) Q := by
  intro cols
  induction cols with
  | nil =>
    intro P X
    simp only [SatTo, lastIn, List.length_nil, Nat.add_zero]
    exact ⟨fun H => ⟨edgeOK_refl h caps X P P (fun _ => Iff.rfl), H⟩, fun H => H.2⟩
  | cons c cs ih =>
    intro P X
    simp only [SatTo, lastIn, List.length_cons]
    rw [ih c.In (X + 1), show X + 1 + cs.length = X + (cs.length + 1) by omega]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩

/-- The conditions of a list of columns, with the condition at its beginning separated. -/
theorem satTo_head (h : Nat → Nat → Bool) (caps : List (Nat × Nat × Bool)) (Q : Nat → Prop)
    (cols : List Col) (P : Nat → Prop) (X : Nat) :
    SatTo h caps Q P X cols ↔
      EdgeOK h caps X P (headIn Q cols) ∧ SatTo h caps Q (headIn Q cols) X cols := by
  cases cols with
  | nil =>
    simp only [SatTo, headIn]
    exact ⟨fun H => ⟨H, edgeOK_refl h caps X Q Q (fun _ => Iff.rfl)⟩, fun H => H.1⟩
  | cons c cs =>
    simp only [SatTo, headIn]
    exact ⟨fun H => ⟨H.1, edgeOK_refl h caps X _ _ (fun _ => Iff.rfl), H.2⟩,
      fun H => ⟨H.1, H.2.2⟩⟩

/-- Further caps that the edge bits respect do not disturb the conditions. -/
theorem satTo_caps_add' (h : Nat → Nat → Bool) (caps caps' : List (Nat × Nat × Bool))
    (Q : Nat → Prop) : ∀ (cols : List Col) (P : Nat → Prop) (X : Nat),
    (∀ T Y b, (T, Y, b) ∈ caps → X ≤ T → T ≤ X + cols.length → (T, Y, b) ∈ caps' ∨ h T Y = b) →
    SatTo h caps' Q P X cols → SatTo h caps Q P X cols := by
  intro cols
  induction cols with
  | nil =>
    intro P X hc H Y b hb hx
    rcases hc X Y b hb (Nat.le_refl _) (by simp) with h1 | h1
    · exact H Y b h1 hx
    · exact h1
  | cons c cs ih =>
    intro P X hc H
    obtain ⟨H1, H2, H3⟩ := H
    refine ⟨fun Y b hb hx => ?_, H2,
      ih c.In (X + 1) (fun T Y b hb h1 h2 => hc T Y b hb (by omega)
        (by simp only [List.length_cons]; omega)) H3⟩
    rcases hc X Y b hb (Nat.le_refl _) (by omega) with h1 | h1
    · exact H1 Y b h1 hx
    · exact h1

theorem satTo_caps_add (h : Nat → Nat → Bool) (caps caps' : List (Nat × Nat × Bool))
    (Q : Nat → Prop) (cols : List Col) (P : Nat → Prop) (X : Nat)
    (hP : ∀ Y, P Y ↔ headIn Q cols Y)
    (hc : ∀ T Y b, (T, Y, b) ∈ caps → X < T → T ≤ X + cols.length →
      (T, Y, b) ∈ caps' ∨ h T Y = b)
    (H : SatTo h caps' Q P X cols) : SatTo h caps Q P X cols := by
  cases cols with
  | nil => exact edgeOK_refl h caps X P Q hP
  | cons c cs =>
    obtain ⟨_, H2, H3⟩ := H
    exact ⟨edgeOK_refl h caps X P c.In hP, H2,
      satTo_caps_add' h caps caps' Q cs c.In (X + 1)
        (fun T Y b hb h1 h2 => hc T Y b hb (by omega) (by simp only [List.length_cons]; omega)) H3⟩

/-! ## Caps and edge bits that matter -/

/-- The conditions depend only on the caps at the times of the list. -/
theorem satTo_caps_congr (h : Nat → Nat → Bool) (caps caps' : List (Nat × Nat × Bool))
    (Q : Nat → Prop) : ∀ (cols : List Col) (P : Nat → Prop) (X : Nat),
    (∀ T Y b, X ≤ T → T ≤ X + cols.length → ((T, Y, b) ∈ caps ↔ (T, Y, b) ∈ caps')) →
    (SatTo h caps Q P X cols ↔ SatTo h caps' Q P X cols) := by
  intro cols
  induction cols with
  | nil =>
    intro P X hc
    simp only [SatTo, EdgeOK]
    constructor
    · intro H Y b hb hx
      exact H Y b ((hc X Y b (Nat.le_refl _) (by simp)).mpr hb) hx
    · intro H Y b hb hx
      exact H Y b ((hc X Y b (Nat.le_refl _) (by simp)).mp hb) hx
  | cons c cs ih =>
    intro P X hc
    simp only [SatTo]
    rw [ih c.In (X + 1) (fun T Y b h1 h2 => hc T Y b (by omega) (by simp only [List.length_cons]; omega))]
    have he : EdgeOK h caps X P c.In ↔ EdgeOK h caps' X P c.In := by
      unfold EdgeOK
      constructor
      · intro H Y b hb hx
        exact H Y b ((hc X Y b (Nat.le_refl _) (by omega)).mpr hb) hx
      · intro H Y b hb hx
        exact H Y b ((hc X Y b (Nat.le_refl _) (by omega)).mp hb) hx
    rw [he]

/-- The edge bits that the conditions of a list of columns read. -/
def Reads (Q : Nat → Prop) : (Nat → Prop) → Nat → List Col → Nat → Nat → Prop
  | P, X, [], T, Y => T = X ∧ ¬ (P Y ↔ Q Y)
  | P, X, c :: cs, T, Y =>
      (T = X ∧ (¬ (P Y ↔ c.In Y) ∨ c.In Y)) ∨ (T = X + 1 ∧ c.In Y) ∨ Reads Q c.In (X + 1) cs T Y

theorem rowKs_congr (h h' : Nat → Nat → Bool) (X : Nat) (c : Col)
    (h1 : ∀ Y, c.In Y → h X Y = h' X Y) (h2 : ∀ Y, c.In Y → h (X + 1) Y = h' (X + 1) Y) :
    RowKs h X c ↔ RowKs h' X c := by
  unfold RowKs
  have e1 : c.lo < c.hi → (RowK h X c.lo c.hi c.α c.β ↔ RowK h' X c.lo c.hi c.α c.β) := fun hlt =>
    rowK_congr h h' X c.lo c.hi c.α c.β (fun Y ha hb => h1 Y (Or.inl ⟨ha, hb⟩))
      (fun Y ha hb => h2 Y (Or.inl ⟨ha, hb⟩)) hlt
  have e2 : c.slo < c.shi →
      (RowK h X c.slo c.shi c.sα c.sβ ↔ RowK h' X c.slo c.shi c.sα c.sβ) := fun hlt =>
    rowK_congr h h' X c.slo c.shi c.sα c.sβ (fun Y ha hb => h1 Y (Or.inr ⟨ha, hb⟩))
      (fun Y ha hb => h2 Y (Or.inr ⟨ha, hb⟩)) hlt
  constructor
  · rintro ⟨H1, H2⟩
    exact ⟨fun hlt => (e1 hlt).mp (H1 hlt), fun hlt => (e2 hlt).mp (H2 hlt)⟩
  · rintro ⟨H1, H2⟩
    exact ⟨fun hlt => (e1 hlt).mpr (H1 hlt), fun hlt => (e2 hlt).mpr (H2 hlt)⟩

/-- **Locality.** The conditions of a list of columns depend only on the edge bits that they
read. -/
theorem satTo_congr_h (h h' : Nat → Nat → Bool) (caps : List (Nat × Nat × Bool)) (Q : Nat → Prop) :
    ∀ (cols : List Col) (P : Nat → Prop) (X : Nat),
    (∀ T Y, Reads Q P X cols T Y → h T Y = h' T Y) →
    (SatTo h caps Q P X cols ↔ SatTo h' caps Q P X cols) := by
  intro cols
  induction cols with
  | nil =>
    intro P X hh
    simp only [SatTo, EdgeOK]
    constructor
    · intro H Y b hb hx
      rw [← hh X Y ⟨rfl, hx⟩]; exact H Y b hb hx
    · intro H Y b hb hx
      rw [hh X Y ⟨rfl, hx⟩]; exact H Y b hb hx
  | cons c cs ih =>
    intro P X hh
    simp only [SatTo]
    rw [ih c.In (X + 1) (fun T Y hr => hh T Y (Or.inr (Or.inr hr))),
      rowKs_congr h h' X c (fun Y hY => hh X Y (Or.inl ⟨rfl, Or.inr hY⟩))
        (fun Y hY => hh (X + 1) Y (Or.inr (Or.inl ⟨rfl, hY⟩)))]
    have he : EdgeOK h caps X P c.In ↔ EdgeOK h' caps X P c.In := by
      unfold EdgeOK
      constructor
      · intro H Y b hb hx
        rw [← hh X Y (Or.inl ⟨rfl, Or.inl hx⟩)]; exact H Y b hb hx
      · intro H Y b hb hx
        rw [hh X Y (Or.inl ⟨rfl, Or.inl hx⟩)]; exact H Y b hb hx
    rw [he]

/-- The conditions read edge bits only at the times of the list. -/
theorem reads_time (Q : Nat → Prop) : ∀ (cols : List Col) (P : Nat → Prop) (X T Y : Nat),
    Reads Q P X cols T Y → X ≤ T ∧ T ≤ X + cols.length := by
  intro cols
  induction cols with
  | nil => rintro P X T Y ⟨rfl, _⟩; simp
  | cons c cs ih =>
    intro P X T Y hr
    simp only [List.length_cons]
    rcases hr with ⟨rfl, _⟩ | ⟨rfl, _⟩ | hr
    · omega
    · omega
    · have := ih _ _ _ _ hr; omega

/-- At its first time, the conditions of a list that continues the wires `P` read only the
edge bits of these wires. -/
theorem reads_first (Q : Nat → Prop) (cols : List Col) (P : Nat → Prop) (X Y : Nat)
    (hP : ∀ Y, P Y ↔ headIn Q cols Y) (hr : Reads Q P X cols X Y) : P Y := by
  cases cols with
  | nil => exact absurd (hP Y) hr.2
  | cons c cs =>
    rcases hr with ⟨_, hx | hx⟩ | ⟨hx, _⟩ | hr
    · exact absurd (hP Y) hx
    · exact (hP Y).mpr hx
    · omega
    · have := reads_time Q cs c.In (X + 1) X Y hr; omega

/-- At its last time, the conditions of a nonempty list read only the edge bits of the wires
of its last column and of the wires that start or end there. -/
theorem reads_last (Q : Nat → Prop) : ∀ (cols : List Col) (P : Nat → Prop) (X Y : Nat),
    cols ≠ [] → Reads Q P X cols (X + cols.length) Y → lastIn P cols Y ∨ Q Y := by
  intro cols
  induction cols with
  | nil => intro P X Y hne; exact absurd rfl hne
  | cons c cs ih =>
    intro P X Y _ hr
    simp only [List.length_cons] at hr
    cases cs with
    | nil =>
      simp only [lastIn]
      rcases hr with ⟨hx, _⟩ | ⟨_, hx⟩ | ⟨_, hx⟩
      · simp at hx
      · exact Or.inl hx
      · apply Classical.byContradiction
        intro hn
        exact hx ⟨fun h' => absurd (Or.inl h') hn, fun h' => absurd (Or.inr h') hn⟩
    | cons c' cs' =>
      rcases hr with ⟨hx, _⟩ | ⟨hx, _⟩ | hr
      · simp at hx
      · simp at hx
      · have := ih c.In (X + 1) Y (by simp)
          (by rw [show X + 1 + (c' :: cs').length = X + ((c' :: cs').length + 1) by omega]; exact hr)
        exact this

/-! ## A board and its columns -/

theorem Board.colAt_cons_self (X : Nat) (c : Col) (cs : List Col) (caps : List (Nat × Nat × Bool)) :
    (⟨X, c :: cs, caps⟩ : Board).colAt X = some c := by
  simp [Board.colAt]

theorem Board.colAt_cons_succ (X T : Nat) (c : Col) (cs : List Col)
    (caps : List (Nat × Nat × Bool)) (hT : X < T) :
    (⟨X, c :: cs, caps⟩ : Board).colAt T = (⟨X + 1, cs, caps⟩ : Board).colAt T := by
  simp only [Board.colAt]
  rw [ite_eq_left (by omega : X ≤ T), ite_eq_left (by omega : X + 1 ≤ T),
    show T - X = (T - (X + 1)) + 1 by omega, List.getElem?_cons_succ]

theorem Board.colAt_lt (B : Board) (T : Nat) (hT : T < B.X₀) : B.colAt T = none := by
  simp only [Board.colAt]
  rw [ite_eq_right (by omega : ¬ B.X₀ ≤ T)]

theorem Board.colAt_nil (X T : Nat) (caps : List (Nat × Nat × Bool)) :
    (⟨X, [], caps⟩ : Board).colAt T = none := by
  simp [Board.colAt]

theorem Board.cell_cons_self (X Y : Nat) (c : Col) (cs : List Col)
    (caps : List (Nat × Nat × Bool)) : (⟨X, c :: cs, caps⟩ : Board).cell X Y ↔ c.In Y :=
  Board.cell_iff_in _ (Board.colAt_cons_self X c cs caps) Y

theorem Board.cell_cons_succ (X T Y : Nat) (c : Col) (cs : List Col)
    (caps : List (Nat × Nat × Bool)) (hT : X < T) :
    (⟨X, c :: cs, caps⟩ : Board).cell T Y ↔ (⟨X + 1, cs, caps⟩ : Board).cell T Y := by
  unfold Board.cell
  rw [Board.colAt_cons_succ X T c cs caps hT]

theorem Board.cell_lt (B : Board) (T Y : Nat) (hT : T < B.X₀) : ¬ B.cell T Y := by
  rintro ⟨c, hc, _⟩
  rw [B.colAt_lt T hT] at hc
  simp at hc

theorem satTo_iff (h : Nat → Nat → Bool) (caps : List (Nat × Nat × Bool)) :
    ∀ (cols : List Col) (P : Nat → Prop) (X : Nat),
    SatTo h caps (fun _ => False) P X cols ↔
      (∀ T c, (⟨X, cols, caps⟩ : Board).colAt T = some c → RowKs h T c) ∧
      (∀ Y b, (X, Y, b) ∈ caps → ¬ (P Y ↔ (⟨X, cols, caps⟩ : Board).cell X Y) → h X Y = b) ∧
      (∀ T Y b, (T, Y, b) ∈ caps → X < T →
        ¬ ((⟨X, cols, caps⟩ : Board).cell (T - 1) Y ↔ (⟨X, cols, caps⟩ : Board).cell T Y) →
        h T Y = b) := by
  intro cols
  induction cols with
  | nil =>
    intro P X
    have hcell : ∀ T Y, ¬ (⟨X, [], caps⟩ : Board).cell T Y := by
      rintro T Y ⟨c, hc, _⟩
      rw [Board.colAt_nil] at hc
      simp at hc
    simp only [SatTo, EdgeOK]
    constructor
    · intro H
      refine ⟨fun T c hc => by rw [Board.colAt_nil] at hc; simp at hc, fun Y b hb hx => ?_,
        fun T Y b _ _ hx => ?_⟩
      · exact H Y b hb (fun h' => hx ⟨fun hp => (h'.mp hp).elim, fun hc => absurd hc (hcell X Y)⟩)
      · exact absurd ⟨fun hc => absurd hc (hcell _ Y), fun hc => absurd hc (hcell _ Y)⟩ hx
    · rintro ⟨_, H, _⟩ Y b hb hx
      exact H Y b hb (fun h' => hx ⟨fun hp => absurd (h'.mp hp) (hcell X Y), fun hf => hf.elim⟩)
  | cons c cs ih =>
    intro P X
    simp only [SatTo]
    rw [ih c.In (X + 1)]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨fun T c' hc' => ?_, fun Y b hb hx => ?_, fun T Y b hb hT hx => ?_⟩
      · rcases Nat.lt_trichotomy T X with hlt | rfl | hgt
        · rw [Board.colAt_lt _ T hlt] at hc'; simp at hc'
        · rw [Board.colAt_cons_self] at hc'
          cases hc'
          exact h2
        · rw [Board.colAt_cons_succ X T c cs caps hgt] at hc'
          exact h3 T c' hc'
      · rw [Board.cell_cons_self] at hx
        exact h1 Y b hb hx
      · rcases Nat.lt_or_ge (X + 1) T with hlt | hge
        · rw [Board.cell_cons_succ X (T - 1) Y c cs caps (by omega),
            Board.cell_cons_succ X T Y c cs caps (by omega)] at hx
          exact h5 T Y b hb hlt hx
        · have hT' : T = X + 1 := by omega
          subst hT'
          rw [Nat.add_sub_cancel, Board.cell_cons_self,
            Board.cell_cons_succ X (X + 1) Y c cs caps (by omega)] at hx
          exact h4 Y b hb hx
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun Y b hb hx => ?_, h1 X c (Board.colAt_cons_self X c cs caps), fun T c' hc' => ?_,
        fun Y b hb hx => ?_, fun T Y b hb hT hx => ?_⟩
      · exact h2 Y b hb (by rw [Board.cell_cons_self]; exact hx)
      · by_cases hT : X < T
        · exact h1 T c' (by rw [Board.colAt_cons_succ X T c cs caps hT]; exact hc')
        · rw [Board.colAt_lt _ T (by show T < X + 1; omega)] at hc'; simp at hc'
      · refine h3 (X + 1) Y b hb (by omega) ?_
        rw [Nat.add_sub_cancel, Board.cell_cons_self,
          Board.cell_cons_succ X (X + 1) Y c cs caps (by omega)]
        exact hx
      · refine h3 T Y b hb (by omega) ?_
        rw [Board.cell_cons_succ X (T - 1) Y c cs caps (by omega),
          Board.cell_cons_succ X T Y c cs caps (by omega)]
        exact hx

/-- **The conditions of a board, column by column.** -/
theorem Board.sat_iff_satTo (B : Board) (hX : 1 ≤ B.X₀) (h : Nat → Nat → Bool) :
    B.Sat h ↔ SatTo h B.caps (fun _ => False) (fun _ => False) B.X₀ B.cols := by
  rw [satTo_iff]
  unfold Board.Sat
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun Y b hb hx => h2 _ Y b hb ?_, fun T Y b hb _ hx => h2 T Y b hb hx⟩
    intro h'
    exact hx ⟨fun hf => hf.elim, fun hc => absurd (h'.mpr hc) (B.cell_lt _ Y (by omega))⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun T Y b hb hx => ?_⟩
    rcases Nat.lt_trichotomy T B.X₀ with hlt | rfl | hgt
    · exact absurd ⟨fun hc => absurd hc (B.cell_lt _ Y (by omega)),
        fun hc => absurd hc (B.cell_lt _ Y hlt)⟩ hx
    · refine h2 Y b hb (fun h' => hx ⟨fun hc => absurd hc (B.cell_lt _ Y (by omega)), fun hc => ?_⟩)
      exact (h'.mpr hc).elim
    · exact h3 T Y b hb hgt hx

end Tiling
