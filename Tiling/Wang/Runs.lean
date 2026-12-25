module

public import Tiling.Wang.Layout
import Lean.Elab.Tactic.Omega

/-!
# The board of a list of operations

The columns and caps of a list of operations of a board, one operation after the other, and
the board of a complete list: it starts with a single wire that carries the bit `0`, and the
single wire that is left at the end ends with the color `0`.

The main theorem of this file says that some edge bits satisfy the board of a list exactly if
the list has a word run from the single wire `0` to the single wire `0`.
-/

@[expose] public section

namespace Tiling

/-- The columns of a list of operations on the main bundle with the wires `ℓ, …, r - 1`. -/
def gcols : List GOp → Nat → Nat → List Col
  | [], _, _ => []
  | g :: gs, ℓ, r => g.cols ℓ r ++ gcols gs (g.nlo ℓ) (g.nhi r)

/-- The caps of a list of operations that starts at the time `X`. -/
def gcaps : List GOp → Nat → Nat → Nat → List (Nat × Nat × Bool)
  | [], _, _, _ => []
  | g :: gs, X, ℓ, r => g.caps X ℓ r ++ gcaps gs (X + g.width) (g.nlo ℓ) (g.nhi r)

/-- The number of columns of a list of operations. -/
def gwidth : List GOp → Nat
  | [] => 0
  | g :: gs => g.width + gwidth gs

/-- The first wire of the main bundle behind a list of operations. -/
def gnlo : List GOp → Nat → Nat
  | [], ℓ => ℓ
  | g :: gs, ℓ => gnlo gs (g.nlo ℓ)

/-- The end of the main bundle behind a list of operations. -/
def gnhi : List GOp → Nat → Nat
  | [], r => r
  | g :: gs, r => gnhi gs (g.nhi r)

/-- All operations of the list can be carried out, as far as the numbers of wires are
concerned. -/
def gok : List GOp → Nat → Nat → Prop
  | [], _, _ => True
  | g :: gs, ℓ, r => g.ok ℓ r ∧ gok gs (g.nlo ℓ) (g.nhi r)

theorem gcols_length (gs : List GOp) : ∀ (ℓ r : Nat), (gcols gs ℓ r).length = gwidth gs := by
  induction gs with
  | nil => intro ℓ r; rfl
  | cons g gs ih =>
    intro ℓ r
    simp only [gcols, List.length_append, gwidth, GOp.cols_length, ih]

theorem gwidth_eq_zero {gs : List GOp} (h : gwidth gs = 0) : gs = [] := by
  cases gs with
  | nil => rfl
  | cons g gs =>
    have := g.width_pos
    simp only [gwidth] at h
    omega

/-- The caps of a list lie at times behind its first time, up to its last time. -/
theorem gcaps_time (gs : List GOp) : ∀ (X ℓ r T Y : Nat) (c : Bool),
    (T, Y, c) ∈ gcaps gs X ℓ r → X < T ∧ T ≤ X + gwidth gs := by
  induction gs with
  | nil => intro X ℓ r T Y c h; simp [gcaps] at h
  | cons g gs ih =>
    intro X ℓ r T Y c h
    simp only [gcaps, List.mem_append] at h
    have hw := g.width_pos
    simp only [gwidth]
    rcases h with h | h
    · have := g.caps_time _ _ _ _ _ _ h; omega
    · have := ih _ _ _ _ _ _ h; omega

theorem headIn_append (Q : Nat → Prop) (A B : List Col) :
    headIn Q (A ++ B) = headIn (headIn Q B) A := by
  cases A <;> rfl

/-- The first column of a list of operations has the wires of the main bundle. -/
theorem headIn_gcols (Q : Nat → Prop) (gs : List GOp) (ℓ r : Nat)
    (hQ : ∀ Y, Q Y ↔ Iv (gnlo gs ℓ) (gnhi gs r) Y) (Y : Nat) :
    headIn Q (gcols gs ℓ r) Y ↔ Iv ℓ r Y := by
  cases gs with
  | nil => exact hQ Y
  | cons g gs =>
    simp only [gcols]
    rw [headIn_append]
    exact g.headIn_cols ℓ r _ Y

theorem gcols_append (gs gs' : List GOp) : ∀ (ℓ r : Nat),
    gcols (gs ++ gs') ℓ r = gcols gs ℓ r ++ gcols gs' (gnlo gs ℓ) (gnhi gs r) := by
  induction gs with
  | nil => intro ℓ r; rfl
  | cons g gs ih =>
    intro ℓ r
    simp only [List.cons_append, gcols, gnlo, gnhi, ih, List.append_assoc]

theorem gcaps_append (gs gs' : List GOp) : ∀ (X ℓ r : Nat),
    gcaps (gs ++ gs') X ℓ r =
      gcaps gs X ℓ r ++ gcaps gs' (X + gwidth gs) (gnlo gs ℓ) (gnhi gs r) := by
  induction gs with
  | nil => intro X ℓ r; rfl
  | cons g gs ih =>
    intro X ℓ r
    simp only [List.cons_append, gcaps, gnlo, gnhi, gwidth, ih, List.append_assoc, Nat.add_assoc]

theorem gwidth_append (gs gs' : List GOp) : gwidth (gs ++ gs') = gwidth gs + gwidth gs' := by
  induction gs with
  | nil => simp [gwidth]
  | cons g gs ih => simp only [List.cons_append, gwidth, ih]; omega

theorem gnlo_append (gs gs' : List GOp) : ∀ ℓ, gnlo (gs ++ gs') ℓ = gnlo gs' (gnlo gs ℓ) := by
  induction gs with
  | nil => intro ℓ; rfl
  | cons g gs ih => intro ℓ; simp only [List.cons_append, gnlo, ih]

theorem gnhi_append (gs gs' : List GOp) : ∀ r, gnhi (gs ++ gs') r = gnhi gs' (gnhi gs r) := by
  induction gs with
  | nil => intro r; rfl
  | cons g gs ih => intro r; simp only [List.cons_append, gnhi, ih]

theorem gok_append (gs gs' : List GOp) : ∀ (ℓ r : Nat),
    gok (gs ++ gs') ℓ r ↔ gok gs ℓ r ∧ gok gs' (gnlo gs ℓ) (gnhi gs r) := by
  induction gs with
  | nil => intro ℓ r; simp [gok, gnlo, gnhi]
  | cons g gs ih =>
    intro ℓ r
    simp only [List.cons_append, gok, gnlo, gnhi, ih, and_assoc]

/-! ## From edge bits to a run -/

/-- **The columns of a list of operations, read from edge bits.** -/
theorem gops_fwd (h : Nat → Nat → Bool) (caps : List (Nat × Nat × Bool)) :
    ∀ (gs : List GOp) (X ℓ r : Nat), gok gs ℓ r → (∀ c, c ∈ gcaps gs X ℓ r → c ∈ caps) →
    ∀ (P Q : Nat → Prop), (∀ Y, Q Y ↔ Iv (gnlo gs ℓ) (gnhi gs r) Y) →
    SatTo h caps Q P X (gcols gs ℓ r) →
    GRun gs (rd h X ℓ r) (rd h (X + gwidth gs) (gnlo gs ℓ) (gnhi gs r)) := by
  intro gs
  induction gs with
  | nil =>
    intro X ℓ r _ _ P Q _ _
    exact .nil _
  | cons g gs ih =>
    intro X ℓ r hok hcaps P Q hQ hsat
    simp only [gcols] at hsat
    rw [satTo_append, GOp.cols_length] at hsat
    obtain ⟨h1, h2⟩ := hsat
    have hhead := headIn_gcols Q gs (g.nlo ℓ) (g.nhi r) hQ
    have hrel := gop_fwd h caps g X ℓ r hok.1
      (fun c hc => hcaps c (by simp only [gcaps, List.mem_append]; exact Or.inl hc)) P _ hhead h1
    have hrun := ih (X + g.width) _ _ hok.2
      (fun c hc => hcaps c (by simp only [gcaps, List.mem_append]; exact Or.inr hc)) _ Q hQ h2
    simp only [gwidth, gnlo, gnhi]
    rw [← Nat.add_assoc]
    exact .cons hrel hrun

/-! ## From a run to edge bits -/

/-- **Edge bits for the columns of a list of operations.** -/
theorem gops_bwd (caps : List (Nat × Nat × Bool)) : ∀ (gs : List GOp) (X ℓ r : Nat),
    gok gs ℓ r →
    (∀ T Y c, (T, Y, c) ∈ caps → X < T → T ≤ X + gwidth gs → (T, Y, c) ∈ gcaps gs X ℓ r) →
    ∀ (P Q : Nat → Prop), (∀ Y, P Y ↔ Iv ℓ r Y) →
    (∀ Y, Q Y ↔ Iv (gnlo gs ℓ) (gnhi gs r) Y) →
    ∀ (x x' : List Bool), x.length = r - ℓ → GRun gs x x' →
    ∃ h, SatTo h caps Q P X (gcols gs ℓ r) ∧ rd h X ℓ r = x ∧
      rd h (X + gwidth gs) (gnlo gs ℓ) (gnhi gs r) = x' := by
  intro gs
  induction gs with
  | nil =>
    intro X ℓ r _ _ P Q hP hQ x x' hx hrun
    cases hrun
    let g : Nat → Nat → Bool := fun _ Y => x.getD (Y - ℓ) false
    have hg : rd g X ℓ r = x := by
      by_cases hab : ℓ ≤ r
      · apply rd_eq_of_get' g X ℓ r x (by omega)
        intro i _
        simp [g]
      · rw [rd_nil g X ℓ r (by omega)]
        exact (List.eq_nil_of_length_eq_zero (by omega)).symm
    exact ⟨g, edgeOK_refl _ _ _ _ _ (fun Y => by rw [hP, hQ]; rfl), hg, hg⟩
  | cons g gs ih =>
    intro X ℓ r hok hcapsT P Q hP hQ x x' hx hrun
    cases hrun with
    | @cons _ _ _ z _ first rest =>
      have hw := g.width_pos
      have hz := grel_length hok.1 hx first
      have hhead := headIn_gcols Q gs (g.nlo ℓ) (g.nhi r) hQ
      obtain ⟨h₁, hs1, hx1, hz1⟩ := gop_bwd caps g X ℓ r hok.1
        (fun T Y c hc h1 h2 => by
          have := hcapsT T Y c hc h1 (by simp only [gwidth]; omega)
          simp only [gcaps, List.mem_append] at this
          rcases this with h' | h'
          · exact h'
          · have := (gcaps_time gs _ _ _ _ _ _ h').1; omega)
        P _ hP hhead x z hx first
      obtain ⟨h₂, hs2, hz2, hx2⟩ := ih (X + g.width) (g.nlo ℓ) (g.nhi r) hok.2
        (fun T Y c hc h1 h2 => by
          have := hcapsT T Y c hc (by omega) (by simp only [gwidth]; omega)
          simp only [gcaps, List.mem_append] at this
          rcases this with h' | h'
          · have := (g.caps_time _ _ _ _ _ _ h').2; omega
          · exact h')
        _ Q hhead hQ z x' hz rest
      let h : Nat → Nat → Bool := fun T Y => if T ≤ X + g.width then h₁ T Y else h₂ T Y
      have hle : ∀ T Y, T ≤ X + g.width → h T Y = h₁ T Y := by
        intro T Y hT
        show (if T ≤ X + g.width then h₁ T Y else h₂ T Y) = h₁ T Y
        rw [ite_eq_left hT]
      have hgt : ∀ T Y, X + g.width < T → h T Y = h₂ T Y := by
        intro T Y hT
        show (if T ≤ X + g.width then h₁ T Y else h₂ T Y) = h₂ T Y
        rw [ite_eq_right (by omega : ¬ T ≤ X + g.width)]
      have hmid : ∀ Y, Iv (g.nlo ℓ) (g.nhi r) Y → h₁ (X + g.width) Y = h₂ (X + g.width) Y := by
        rintro Y ⟨hY1, hY2⟩
        have e1 := get_of_rd h₁ _ _ _ _ hz1 (Y - g.nlo ℓ) (by omega)
        have e2 := get_of_rd h₂ _ _ _ _ hz2 (Y - g.nlo ℓ) (by omega)
        rw [show g.nlo ℓ + (Y - g.nlo ℓ) = Y by omega] at e1 e2
        rw [e1, e2]
      have hall : ∀ T Y, X + g.width ≤ T → (T = X + g.width → Iv (g.nlo ℓ) (g.nhi r) Y) →
          h T Y = h₂ T Y := by
        intro T Y hT hY
        rcases Nat.lt_or_ge (X + g.width) T with hlt | hge
        · exact hgt T Y hlt
        · have hT' : T = X + g.width := by omega
          subst hT'
          rw [hle _ Y (Nat.le_refl _)]
          exact hmid Y (hY rfl)
      refine ⟨h, ?_, ?_, ?_⟩
      · simp only [gcols]
        rw [satTo_append, GOp.cols_length]
        constructor
        · refine (satTo_congr_h h h₁ caps _ _ P X ?_).mpr hs1
          intro T Y hr
          have := reads_time _ _ _ _ _ _ hr
          rw [GOp.cols_length] at this
          exact hle T Y this.2
        · refine (satTo_congr_h h h₂ caps Q _ _ (X + g.width) ?_).mpr hs2
          intro T Y hr
          have ht := reads_time _ _ _ _ _ _ hr
          refine hall T Y ht.1 (fun hT => ?_)
          subst hT
          exact (hhead Y).mp (reads_first Q _ _ _ Y (fun _ => Iff.rfl) hr)
      · rw [rd_congr h h₁ X ℓ r (fun Y _ _ => hle X Y (by omega))]
        exact hx1
      · simp only [gwidth, gnlo, gnhi]
        rw [← Nat.add_assoc, rd_congr h h₂ _ _ _ (fun Y hY1 hY2 => hall _ Y (by omega) (fun hT => ?_))]
        · exact hx2
        · have hw0 : gwidth gs = 0 := by omega
          have hnil := gwidth_eq_zero hw0
          subst hnil
          exact ⟨hY1, hY2⟩

/-! ## The board of a complete list -/

/-- A complete list of operations: at the end, the single wire that is left ends with the
color `0`. -/
def closeOps (ops : List GOp) : List GOp := ops ++ [.elem (.endL [false])]

/-- The board of a list of operations that starts at the time `X₀` with the single wire
`ℓ₀`. -/
def boardOf (ops : List GOp) (X₀ ℓ₀ : Nat) : Board :=
  ⟨X₀, gcols (closeOps ops) ℓ₀ (ℓ₀ + 1), (X₀, ℓ₀, false) :: gcaps (closeOps ops) X₀ ℓ₀ (ℓ₀ + 1)⟩

/-- The operations of a complete list can be carried out, as far as the numbers of wires are
concerned, and no wire is left at the end. -/
def BoardOK (ops : List GOp) (ℓ₀ : Nat) : Prop :=
  gok (closeOps ops) ℓ₀ (ℓ₀ + 1) ∧ gnlo (closeOps ops) ℓ₀ = gnhi (closeOps ops) (ℓ₀ + 1)

/-- **Edge bits and word runs.** Some edge bits satisfy the board of a list of operations
exactly if the list has a word run from the single wire `0` to the single wire `0`. -/
theorem boardOf_sat_iff (ops : List GOp) (X₀ ℓ₀ : Nat) (hX : 1 ≤ X₀) (hok : BoardOK ops ℓ₀) :
    (∃ h, (boardOf ops X₀ ℓ₀).Sat h) ↔ GRun ops [false] [false] := by
  obtain ⟨hok1, hfin⟩ := hok
  have hQ : ∀ Y, (fun _ : Nat => False) Y ↔
      Iv (gnlo (closeOps ops) ℓ₀) (gnhi (closeOps ops) (ℓ₀ + 1)) Y := by
    intro Y
    rw [hfin]
    exact ⟨False.elim, fun h => iv_empty _ Y h⟩
  have hhead := headIn_gcols (fun _ => False) (closeOps ops) ℓ₀ (ℓ₀ + 1) hQ
  constructor
  · rintro ⟨h, hsat⟩
    rw [Board.sat_iff_satTo _ hX] at hsat
    have hsat' : SatTo h ((X₀, ℓ₀, false) :: gcaps (closeOps ops) X₀ ℓ₀ (ℓ₀ + 1))
        (fun _ => False) (fun _ => False) X₀ (gcols (closeOps ops) ℓ₀ (ℓ₀ + 1)) := hsat
    rw [satTo_head] at hsat'
    obtain ⟨hedge, hbody⟩ := hsat'
    have h0 : h X₀ ℓ₀ = false := by
      refine hedge ℓ₀ false List.mem_cons_self ?_
      rw [hhead]
      exact fun h' => h'.mpr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
    have hrun := gops_fwd h _ (closeOps ops) X₀ ℓ₀ (ℓ₀ + 1) hok1
      (fun c hc => List.mem_cons_of_mem _ hc) _ (fun _ => False) hQ hbody
    rw [rd_cons h X₀ ℓ₀ (ℓ₀ + 1) (by omega), rd_nil h X₀ (ℓ₀ + 1) (ℓ₀ + 1) (Nat.le_refl _), h0,
      rd_nil h (X₀ + gwidth (closeOps ops)) (gnlo (closeOps ops) ℓ₀)
        (gnhi (closeOps ops) (ℓ₀ + 1)) (by omega)] at hrun
    unfold closeOps at hrun
    rw [grun_append_iff] at hrun
    obtain ⟨y, h1, h2⟩ := hrun
    cases h2 with
    | cons first rest =>
      cases rest
      have : y = [false] ++ [] := first
      rw [this] at h1
      exact h1
  · intro hrun
    have hrun' : GRun (closeOps ops) [false] [] :=
      hrun.append (.cons (show [false] = [false] ++ [] from rfl) (.nil []))
    obtain ⟨h, hs, hx, _⟩ := gops_bwd ((X₀, ℓ₀, false) :: gcaps (closeOps ops) X₀ ℓ₀ (ℓ₀ + 1))
      (closeOps ops) X₀ ℓ₀ (ℓ₀ + 1) hok1
      (fun T Y c hc h1 _ => by
        rcases List.mem_cons.mp hc with h' | h'
        · simp only [Prod.mk.injEq] at h'
          omega
        · exact h')
      (Iv ℓ₀ (ℓ₀ + 1)) (fun _ => False) (fun _ => Iff.rfl) hQ [false] [] (by simp) hrun'
    refine ⟨h, ?_⟩
    rw [Board.sat_iff_satTo _ hX]
    show SatTo h ((X₀, ℓ₀, false) :: gcaps (closeOps ops) X₀ ℓ₀ (ℓ₀ + 1))
      (fun _ => False) (fun _ => False) X₀ (gcols (closeOps ops) ℓ₀ (ℓ₀ + 1))
    rw [satTo_head]
    refine ⟨?_, (satTo_congr (fun _ => Iff.rfl) _ _ _ X₀ (fun Y => (hhead Y).symm)).mp hs⟩
    intro Y b hb hx'
    rcases List.mem_cons.mp hb with h' | h'
    · simp only [Prod.mk.injEq] at h'
      obtain ⟨_, hY, hb'⟩ := h'
      rw [hY, hb']
      have := get_of_rd h X₀ ℓ₀ (ℓ₀ + 1) [false] hx 0 (by omega)
      simpa using this
    · have := (gcaps_time _ _ _ _ _ _ _ h').1
      omega

end Tiling
