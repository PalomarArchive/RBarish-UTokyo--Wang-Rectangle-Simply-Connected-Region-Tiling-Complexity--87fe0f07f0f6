module

public import Tiling.Wang.Track
import Lean.Elab.Tactic.Omega

/-!
# The columns of a list of elementary operations

A list of elementary operations acts on a bundle column after column. This file defines the
columns and the caps of a list, and shows that edge bits satisfy them exactly if the words of
the bundle before and behind the columns are related by a run of the list.
-/

@[expose] public section

namespace Tiling

/-- The columns of a list of elementary operations on a bundle. -/
def tcolsL : List Op → Nat → Nat → List TCol
  | [], _, _ => []
  | o :: os, a, b => o.tcols a b ++ tcolsL os (o.nlo a) (o.nhi b)

/-- The caps of a list of elementary operations that starts at the time `X`. -/
def tcapsL : List Op → Nat → Nat → Nat → List (Nat × Nat × Bool)
  | [], _, _, _ => []
  | o :: os, X, a, b => o.caps (X + o.width) a b ++ tcapsL os (X + o.width) (o.nlo a) (o.nhi b)

/-- The number of columns of a list of elementary operations. -/
def owidth : List Op → Nat
  | [] => 0
  | o :: os => o.width + owidth os

/-- The first wire of the bundle behind a list of operations. -/
def onlo : List Op → Nat → Nat
  | [], a => a
  | o :: os, a => onlo os (o.nlo a)

/-- The end of the bundle behind a list of operations. -/
def onhi : List Op → Nat → Nat
  | [], b => b
  | o :: os, b => onhi os (o.nhi b)

/-- All operations of the list can be carried out, as far as the numbers of wires are
concerned. -/
def trackOK : List Op → Nat → Nat → Prop
  | [], _, _ => True
  | o :: os, a, b => o.ok a b ∧ trackOK os (o.nlo a) (o.nhi b)

/-- The bundle never meets the idle part with the wires `m₁, …, m₂ - 1`. -/
def trackClear (m₁ m₂ : Nat) : List Op → Nat → Nat → Prop
  | [], a, b => ∀ Y, Iv m₁ m₂ Y → ¬ Iv a b Y
  | o :: os, a, b => (∀ Y, Iv m₁ m₂ Y → ¬ Iv a b Y) ∧ trackClear m₁ m₂ os (o.nlo a) (o.nhi b)

theorem trackClear_head {m₁ m₂ : Nat} {os : List Op} {a b : Nat}
    (h : trackClear m₁ m₂ os a b) : ∀ Y, Iv m₁ m₂ Y → ¬ Iv a b Y := by
  cases os with
  | nil => exact h
  | cons o os => exact h.1

theorem tcolsL_length (os : List Op) : ∀ (a b : Nat), (tcolsL os a b).length = owidth os := by
  induction os with
  | nil => intro a b; rfl
  | cons o os ih =>
    intro a b
    simp only [tcolsL, List.length_append, owidth, Op.tcols_length, ih]

theorem owidth_eq_zero {os : List Op} (h : owidth os = 0) : os = [] := by
  cases os with
  | nil => rfl
  | cons o os =>
    have := o.width_pos
    simp only [owidth] at h
    omega

theorem tcolsL_append (os os' : List Op) : ∀ (a b : Nat),
    tcolsL (os ++ os') a b = tcolsL os a b ++ tcolsL os' (onlo os a) (onhi os b) := by
  induction os with
  | nil => intro a b; rfl
  | cons o os ih =>
    intro a b
    simp only [List.cons_append, tcolsL, onlo, onhi, ih, List.append_assoc]

theorem owidth_append (os os' : List Op) : owidth (os ++ os') = owidth os + owidth os' := by
  induction os with
  | nil => simp [owidth]
  | cons o os ih => simp only [List.cons_append, owidth, ih]; omega

theorem onlo_append (os os' : List Op) : ∀ a, onlo (os ++ os') a = onlo os' (onlo os a) := by
  induction os with
  | nil => intro a; rfl
  | cons o os ih => intro a; simp only [List.cons_append, onlo, ih]

theorem onhi_append (os os' : List Op) : ∀ b, onhi (os ++ os') b = onhi os' (onhi os b) := by
  induction os with
  | nil => intro b; rfl
  | cons o os ih => intro b; simp only [List.cons_append, onhi, ih]

theorem tcapsL_append (os os' : List Op) : ∀ (X a b : Nat),
    tcapsL (os ++ os') X a b =
      tcapsL os X a b ++ tcapsL os' (X + owidth os) (onlo os a) (onhi os b) := by
  induction os with
  | nil => intro X a b; rfl
  | cons o os ih =>
    intro X a b
    simp only [List.cons_append, tcapsL, onlo, onhi, owidth, ih, List.append_assoc, Nat.add_assoc]

/-- The caps of a list lie at times behind its first time, up to its last time. -/
theorem tcapsL_time (os : List Op) : ∀ (X a b T Y : Nat) (c : Bool),
    (T, Y, c) ∈ tcapsL os X a b → X < T ∧ T ≤ X + owidth os := by
  induction os with
  | nil => intro X a b T Y c h; simp [tcapsL] at h
  | cons o os ih =>
    intro X a b T Y c h
    simp only [tcapsL, List.mem_append] at h
    have hw := o.width_pos
    simp only [owidth]
    rcases h with h | h
    · have := o.caps_time _ _ _ _ _ _ h; omega
    · have := ih _ _ _ _ _ _ h; omega

/-- The wires of the first column of a list of operations beside the idle part. -/
theorem headIn_tcolsL {emb : TCol → Col} {m₁ m₂ : Nat} (he : Emb emb m₁ m₂) (Q : Nat → Prop)
    (os : List Op) (a b : Nat)
    (hQ : ∀ Y, Q Y ↔ Iv (onlo os a) (onhi os b) Y ∨ Iv m₁ m₂ Y) (Y : Nat) :
    headIn Q ((tcolsL os a b).map emb) Y ↔ Iv a b Y ∨ Iv m₁ m₂ Y := by
  cases os with
  | nil => exact hQ Y
  | cons o os =>
    have : ∃ α β rest, tcolsL (o :: os) a b = (a, b, α, β) :: rest := by
      cases o with
      | sw c => cases c <;> exact ⟨_, _, _, rfl⟩
      | endL p => exact ⟨_, _, _, rfl⟩
      | endR q => exact ⟨_, _, _, rfl⟩
      | newR p => exact ⟨_, _, _, rfl⟩
      | newL p => exact ⟨_, _, _, rfl⟩
    obtain ⟨α, β, rest, hrest⟩ := this
    rw [hrest]
    exact he.mem _ Y

theorem orun_append_iff (os os' : List Op) (x z : List Bool) :
    ORun (os ++ os') x z ↔ ∃ y, ORun os x y ∧ ORun os' y z := by
  induction os generalizing x with
  | nil =>
    constructor
    · intro h; exact ⟨x, .nil x, h⟩
    · rintro ⟨y, h1, h2⟩; cases h1; exact h2
  | cons o os ih =>
    constructor
    · intro h
      cases h with
      | cons first rest =>
        obtain ⟨y, h1, h2⟩ := (ih _).mp rest
        exact ⟨y, .cons first h1, h2⟩
    · rintro ⟨y, h1, h2⟩
      cases h1 with
      | cons first rest => exact .cons first ((ih _).mpr ⟨y, rest, h2⟩)

/-- The length of the word behind an operation. -/
theorem rel_length {o : Op} {x x' : List Bool} {a b : Nat} (hok : o.ok a b)
    (hx : x.length = b - a) (hrel : o.Rel x x') : x'.length = o.nhi b - o.nlo a := by
  cases o with
  | sw c => rw [sw_length hrel]; exact hx
  | endL p =>
    have h1 : x = p ++ x' := hrel
    have h2 : a + p.length ≤ b := hok
    rw [h1, List.length_append] at hx
    simp only [Op.nlo, Op.nhi]
    omega
  | endR q =>
    have h1 : x = x' ++ [q] := hrel
    have h2 : a < b := hok
    rw [h1, List.length_append] at hx
    simp only [Op.nlo, Op.nhi, List.length_singleton] at hx ⊢
    omega
  | newR p =>
    have h1 : x' = x ++ p := hrel
    have h2 : a ≤ b := hok
    rw [h1, List.length_append]
    simp only [Op.nlo, Op.nhi]
    omega
  | newL p =>
    have h1 : x' = p ++ x := hrel
    have h2 : p.length ≤ a ∧ a ≤ b := hok
    rw [h1, List.length_append]
    simp only [Op.nlo, Op.nhi]
    omega

/-! ## From edge bits to a run -/

/-- **The columns of a list of operations, read from edge bits.** -/
theorem ops_fwd {emb : TCol → Col} {m₁ m₂ : Nat} (he : Emb emb m₁ m₂) (h : Nat → Nat → Bool)
    (caps : List (Nat × Nat × Bool)) : ∀ (os : List Op) (X a b : Nat), trackOK os a b →
    trackClear m₁ m₂ os a b → (∀ c, c ∈ tcapsL os X a b → c ∈ caps) →
    ∀ (P Q : Nat → Prop), (∀ Y, Q Y ↔ Iv (onlo os a) (onhi os b) Y ∨ Iv m₁ m₂ Y) →
    SatTo h caps Q P X ((tcolsL os a b).map emb) →
    ORun os (rd h X a b) (rd h (X + owidth os) (onlo os a) (onhi os b)) ∧
      rd h (X + owidth os) m₁ m₂ = rd h X m₁ m₂ := by
  intro os
  induction os with
  | nil =>
    intro X a b _ _ _ P Q _ _
    exact ⟨.nil _, rfl⟩
  | cons o os ih =>
    intro X a b hok hclear hcaps P Q hQ hsat
    simp only [tcolsL, List.map_append] at hsat
    rw [satTo_append] at hsat
    obtain ⟨h1, h2⟩ := hsat
    have hhead := headIn_tcolsL he Q os (o.nlo a) (o.nhi b) hQ
    rw [List.length_map, Op.tcols_length] at h2
    obtain ⟨hrel, hidle⟩ := op_fwd he h caps o X a b hok.1
      (fun Y hm => ⟨hclear.1 Y hm, trackClear_head hclear.2 Y hm⟩)
      (fun c hc => hcaps c (by simp only [tcapsL, List.mem_append]; exact Or.inl hc))
      P _ hhead h1
    obtain ⟨hrun, hidle'⟩ := ih (X + o.width) (o.nlo a) (o.nhi b) hok.2 hclear.2
      (fun c hc => hcaps c (by simp only [tcapsL, List.mem_append]; exact Or.inr hc))
      _ Q hQ h2
    simp only [owidth, onlo, onhi]
    rw [← Nat.add_assoc]
    exact ⟨.cons hrel hrun, by rw [hidle', hidle]⟩

/-! ## From a run to edge bits -/

/-- **Edge bits for the columns of a list of operations.** -/
theorem ops_bwd {emb : TCol → Col} {m₁ m₂ : Nat} (he : Emb emb m₁ m₂)
    (caps : List (Nat × Nat × Bool)) : ∀ (os : List Op) (X a b : Nat), trackOK os a b →
    trackClear m₁ m₂ os a b →
    (∀ T Y c, (T, Y, c) ∈ caps → X < T → T ≤ X + owidth os → (T, Y, c) ∈ tcapsL os X a b) →
    ∀ (P Q : Nat → Prop), (∀ Y, P Y ↔ Iv a b Y ∨ Iv m₁ m₂ Y) →
    (∀ Y, Q Y ↔ Iv (onlo os a) (onhi os b) Y ∨ Iv m₁ m₂ Y) →
    ∀ (x x' y : List Bool), x.length = b - a → y.length = m₂ - m₁ → ORun os x x' →
    ∃ h, SatTo h caps Q P X ((tcolsL os a b).map emb) ∧ rd h X a b = x ∧
      rd h (X + owidth os) (onlo os a) (onhi os b) = x' ∧ ∀ T, rd h T m₁ m₂ = y := by
  intro os
  induction os with
  | nil =>
    intro X a b _ hclear _ P Q hP hQ x x' y hx hy hrun
    cases hrun
    let g : Nat → Nat → Bool := fun _ Y => x.getD (Y - a) false
    have hg : rd (mix m₁ m₂ y g) X a b = x := by
      rw [rd_mix m₁ m₂ y g X a b (fun Y h1 h2 hm => hclear Y hm ⟨h1, h2⟩)]
      by_cases hab : a ≤ b
      · apply rd_eq_of_get' g X a b x (by omega)
        intro i _
        simp [g]
      · rw [rd_nil g X a b (by omega)]
        exact (List.eq_nil_of_length_eq_zero (by omega)).symm
    refine ⟨mix m₁ m₂ y g, ?_, hg, hg, fun T => mix_idle m₁ m₂ y g T hy⟩
    exact edgeOK_refl _ _ _ _ _ (fun Y => by rw [hP, hQ]; rfl)
  | cons o os ih =>
    intro X a b hok hclear hcapsT P Q hP hQ x x' y hx hy hrun
    cases hrun with
    | @cons _ _ _ z _ first rest =>
      have hw := o.width_pos
      have hz := rel_length hok.1 hx first
      have hhead := headIn_tcolsL he Q os (o.nlo a) (o.nhi b) hQ
      -- the first operation
      obtain ⟨h₁, hs1, hx1, hz1, hy1⟩ := op_bwd he caps o X a b hok.1
        (fun Y hm => ⟨hclear.1 Y hm, trackClear_head hclear.2 Y hm⟩)
        (fun T Y c hc h1 h2 => by
          have := hcapsT T Y c hc h1 (by simp only [owidth]; omega)
          simp only [tcapsL, List.mem_append] at this
          rcases this with h' | h'
          · exact h'
          · have := (tcapsL_time os _ _ _ _ _ _ h').1; omega)
        P _ hP hhead x z y hx hy first
      -- the other operations
      obtain ⟨h₂, hs2, hz2, hx2, hy2⟩ := ih (X + o.width) (o.nlo a) (o.nhi b) hok.2 hclear.2
        (fun T Y c hc h1 h2 => by
          have := hcapsT T Y c hc (by omega) (by simp only [owidth]; omega)
          simp only [tcapsL, List.mem_append] at this
          rcases this with h' | h'
          · have := o.caps_time _ _ _ _ _ _ h'; omega
          · exact h')
        _ Q hhead hQ z x' y hz hy rest
      -- the edge bits of both
      let h : Nat → Nat → Bool := fun T Y => if T ≤ X + o.width then h₁ T Y else h₂ T Y
      have hle : ∀ T Y, T ≤ X + o.width → h T Y = h₁ T Y := by
        intro T Y hT
        show (if T ≤ X + o.width then h₁ T Y else h₂ T Y) = h₁ T Y
        rw [ite_eq_left hT]
      have hgt : ∀ T Y, X + o.width < T → h T Y = h₂ T Y := by
        intro T Y hT
        show (if T ≤ X + o.width then h₁ T Y else h₂ T Y) = h₂ T Y
        rw [ite_eq_right (by omega : ¬ T ≤ X + o.width)]
      -- at the common time the two agree on the wires of the bundle and of the idle part
      have hmid : ∀ Y, Iv (o.nlo a) (o.nhi b) Y ∨ Iv m₁ m₂ Y →
          h₁ (X + o.width) Y = h₂ (X + o.width) Y := by
        rintro Y (⟨hY1, hY2⟩ | ⟨hY1, hY2⟩)
        · have e1 := get_of_rd h₁ _ _ _ _ hz1 (Y - o.nlo a) (by omega)
          have e2 := get_of_rd h₂ _ _ _ _ hz2 (Y - o.nlo a) (by omega)
          rw [show o.nlo a + (Y - o.nlo a) = Y by omega] at e1 e2
          rw [e1, e2]
        · have e1 := get_of_rd h₁ _ _ _ _ (hy1 (X + o.width)) (Y - m₁) (by omega)
          have e2 := get_of_rd h₂ _ _ _ _ (hy2 (X + o.width)) (Y - m₁) (by omega)
          rw [show m₁ + (Y - m₁) = Y by omega] at e1 e2
          rw [e1, e2]
      have hall : ∀ T Y, X + o.width ≤ T →
          (T = X + o.width → Iv (o.nlo a) (o.nhi b) Y ∨ Iv m₁ m₂ Y) → h T Y = h₂ T Y := by
        intro T Y hT hY
        rcases Nat.lt_or_ge (X + o.width) T with hlt | hge
        · exact hgt T Y hlt
        · have hT' : T = X + o.width := by omega
          subst hT'
          rw [hle _ Y (Nat.le_refl _)]
          exact hmid Y (hY rfl)
      refine ⟨h, ?_, ?_, ?_, ?_⟩
      · simp only [tcolsL, List.map_append]
        rw [satTo_append, List.length_map, Op.tcols_length]
        constructor
        · refine (satTo_congr_h h h₁ caps _ _ P X ?_).mpr hs1
          intro T Y hr
          have := reads_time _ _ _ _ _ _ hr
          rw [List.length_map, Op.tcols_length] at this
          exact hle T Y this.2
        · refine (satTo_congr_h h h₂ caps Q _ _ (X + o.width) ?_).mpr hs2
          intro T Y hr
          have ht := reads_time _ _ _ _ _ _ hr
          refine hall T Y ht.1 (fun hT => ?_)
          subst hT
          exact (hhead Y).mp (reads_first Q _ _ _ Y (fun _ => Iff.rfl) hr)
      · rw [rd_congr h h₁ X a b (fun Y _ _ => hle X Y (by omega))]
        exact hx1
      · simp only [owidth, onlo, onhi]
        rw [← Nat.add_assoc, rd_congr h h₂ _ _ _ (fun Y hY1 hY2 => hall _ Y (by omega) (fun hT => ?_))]
        · exact hx2
        · have hw0 : owidth os = 0 := by omega
          have hnil := owidth_eq_zero hw0
          subst hnil
          exact Or.inl ⟨hY1, hY2⟩
      · intro T
        rcases Nat.lt_or_ge (X + o.width) T with hlt | hge
        · rw [rd_congr h h₂ T m₁ m₂ (fun Y _ _ => hgt T Y hlt)]
          exact hy2 T
        · rw [rd_congr h h₁ T m₁ m₂ (fun Y _ _ => hle T Y hge)]
          exact hy1 T

end Tiling
