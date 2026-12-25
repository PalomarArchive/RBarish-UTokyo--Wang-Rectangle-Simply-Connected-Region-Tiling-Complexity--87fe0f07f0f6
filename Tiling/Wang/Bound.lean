module

public import Tiling.Wang.Hits
public import Tiling.Grid.Cert
import Lean.Elab.Tactic.Omega

/-!
# Bounds for the wires of a board

The wires of the board of a list of operations lie below the right end of the first main
bundle plus the number of wires that the operations start to the south. Together with the
number of columns, this bounds the codes of all cells and marks of the board, so that the
word of the board for a sufficiently large bound describes the board.
-/

@[expose] public section

namespace Tiling

/-- The number of wires that an elementary operation starts at the right end. -/
def Op.grow : Op → Nat
  | .newR p => p.length
  | _ => 0

/-- The number of wires that a list of elementary operations starts at the right end. -/
def tgrow : List Op → Nat
  | [] => 0
  | o :: os => o.grow + tgrow os

theorem tgrow_append (os os' : List Op) : tgrow (os ++ os') = tgrow os + tgrow os' := by
  induction os with
  | nil => simp [tgrow]
  | cons o os ih => simp only [List.cons_append, tgrow, ih]; omega

theorem Op.nhi_le (o : Op) (b : Nat) : o.nhi b ≤ b + o.grow := by
  cases o <;> simp only [Op.nhi, Op.grow] <;> omega

theorem Op.mem_tcols (o : Op) (a b : Nat) (t : TCol) (h : t ∈ o.tcols a b) :
    t.1 = a ∧ t.2.1 = b := by
  cases o with
  | sw c =>
    cases c <;> simp only [Op.tcols, List.mem_cons, List.not_mem_nil, or_false] at h
    · rw [h]; exact ⟨rfl, rfl⟩
    · rcases h with h | h | h <;> (rw [h]; exact ⟨rfl, rfl⟩)
  | endL p => simp only [Op.tcols, List.mem_singleton] at h; rw [h]; exact ⟨rfl, rfl⟩
  | endR q => simp only [Op.tcols, List.mem_singleton] at h; rw [h]; exact ⟨rfl, rfl⟩
  | newR p => simp only [Op.tcols, List.mem_singleton] at h; rw [h]; exact ⟨rfl, rfl⟩
  | newL p => simp only [Op.tcols, List.mem_singleton] at h; rw [h]; exact ⟨rfl, rfl⟩

/-- The caps of an elementary operation lie below the right end of the bundle behind it. -/
theorem Op.caps_lt (o : Op) (T a b : Nat) (hok : o.ok a b) (T' Y : Nat) (c : Bool)
    (h : (T', Y, c) ∈ o.caps T a b) : Y < b + o.grow := by
  cases o with
  | sw d => simp [Op.caps] at h
  | endL p =>
    obtain ⟨_, i, hi, rfl, _⟩ := (mem_capList _ _ _ _ _ _).mp h
    simp only [Op.ok] at hok
    omega
  | endR q =>
    simp only [Op.caps, List.mem_singleton, Prod.mk.injEq] at h
    simp only [Op.ok] at hok
    omega
  | newR p =>
    obtain ⟨_, i, hi, rfl, _⟩ := (mem_capList _ _ _ _ _ _).mp h
    simp only [Op.grow]
    omega
  | newL p =>
    obtain ⟨_, i, hi, rfl, _⟩ := (mem_capList _ _ _ _ _ _).mp h
    simp only [Op.ok] at hok
    omega

/-- The wires of the columns and caps of a list of elementary operations. -/
theorem track_top : ∀ (os : List Op) (X a b : Nat), trackOK os a b →
    (∀ t ∈ tcolsL os a b, t.2.1 ≤ b + tgrow os) ∧
    (∀ T Y c, (T, Y, c) ∈ tcapsL os X a b → Y < b + tgrow os) ∧ onhi os b ≤ b + tgrow os := by
  intro os
  induction os with
  | nil => intro X a b _; exact ⟨by simp [tcolsL], by simp [tcapsL], Nat.le_add_right _ _⟩
  | cons o os ih =>
    intro X a b hok
    obtain ⟨h1, h2, h3⟩ := ih (X + o.width) (o.nlo a) (o.nhi b) hok.2
    have hn := o.nhi_le b
    simp only [tcolsL, tcapsL, tgrow, onhi, List.mem_append]
    refine ⟨?_, ?_, by omega⟩
    · rintro t (ht | ht)
      · have := (o.mem_tcols a b t ht).2
        omega
      · have := h1 t ht
        omega
    · rintro T Y c (h | h)
      · have := o.caps_lt _ a b hok.1 T Y c h
        omega
      · have := h2 T Y c h
        omega

/-- The number of wires that an operation of a board starts to the south. -/
def GOp.grow : GOp → Nat
  | .elem o => o.grow
  | .join C => 6 + pbase C + tgrow C + patchLen C
  | .cut τ _ => tgrow τ

/-- The number of wires that a list of operations starts to the south. -/
def ggrow : List GOp → Nat
  | [] => 0
  | g :: gs => g.grow + ggrow gs

theorem ggrow_append (gs gs' : List GOp) : ggrow (gs ++ gs') = ggrow gs + ggrow gs' := by
  induction gs with
  | nil => simp [ggrow]
  | cons g gs ih => simp only [List.cons_append, ggrow, ih]; omega

/-- The wires of the columns and caps of an operation. -/
theorem GOp.top (g : GOp) (X ℓ r : Nat) (hok : g.ok ℓ r) :
    (∀ c ∈ g.cols ℓ r, c.hi ≤ r + g.grow ∧ c.shi ≤ r + g.grow + 1) ∧
    (∀ T Y b, (T, Y, b) ∈ g.caps X ℓ r → Y < r + g.grow) ∧ g.nhi r ≤ r + g.grow := by
  cases g with
  | elem o =>
    refine ⟨?_, ?_, o.nhi_le r⟩
    · intro c hc
      simp only [GOp.cols, List.mem_map] at hc
      obtain ⟨t, ht, rfl⟩ := hc
      have := (o.mem_tcols ℓ r t ht).2
      simp only [mainCol, GOp.grow]
      omega
    · intro T Y b h
      exact o.caps_lt _ ℓ r hok T Y b h
  | join C =>
    obtain ⟨hℓ, htr, _, hlo, hhi⟩ := hok
    obtain ⟨h1, h2, _⟩ := track_top (ptrack C) X _ _ htr
    have hg : tgrow (ptrack C) = tgrow C := by
      unfold ptrack
      rw [tgrow_append]
      rfl
    rw [hg] at h1 h2
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      simp only [GOp.cols, List.mem_map] at hc
      obtain ⟨t, ht, rfl⟩ := hc
      have := h1 t ht
      simp only [sideCol, GOp.grow]
      omega
    · intro T Y b h
      simp only [GOp.caps, List.mem_append] at h
      simp only [GOp.grow]
      rcases h with h | h
      · have := h2 T Y b h
        omega
      · obtain ⟨_, i, hi, rfl, _⟩ := (mem_capList _ _ _ _ _ _).mp h
        have : i < 4 := hi
        omega
    · simp only [GOp.nhi, GOp.grow]
      omega
  | cut τ n =>
    obtain ⟨hℓ, htr, _, _⟩ := hok
    obtain ⟨h1, h2, _⟩ := track_top τ (X + 1) _ _ htr
    refine ⟨?_, ?_, Nat.le_add_right _ _⟩
    · intro c hc
      simp only [GOp.cols, List.mem_cons, List.mem_map] at hc
      simp only [GOp.grow]
      rcases hc with rfl | ⟨t, ht, rfl⟩
      · simp only [mainCol]
        omega
      · have := h1 t ht
        simp only [sideCol]
        omega
    · intro T Y b h
      simp only [GOp.caps, List.mem_append] at h
      simp only [GOp.grow]
      rcases h with h | h
      · obtain ⟨_, i, hi, rfl, _⟩ := (mem_capList _ _ _ _ _ _).mp h
        have : i < 4 := hi
        omega
      · have := h2 T Y b h
        omega

/-- The wires of the columns and caps of a list of operations. -/
theorem gops_top : ∀ (gs : List GOp) (X ℓ r : Nat), gok gs ℓ r →
    (∀ c ∈ gcols gs ℓ r, c.hi ≤ r + ggrow gs ∧ c.shi ≤ r + ggrow gs + 1) ∧
    (∀ T Y b, (T, Y, b) ∈ gcaps gs X ℓ r → Y < r + ggrow gs) := by
  intro gs
  induction gs with
  | nil => intro X ℓ r _; exact ⟨by simp [gcols], by simp [gcaps]⟩
  | cons g gs ih =>
    intro X ℓ r hok
    obtain ⟨h1, h2, h3⟩ := g.top X ℓ r hok.1
    obtain ⟨h4, h5⟩ := ih (X + g.width) (g.nlo ℓ) (g.nhi r) hok.2
    simp only [gcols, gcaps, ggrow, List.mem_append]
    refine ⟨?_, ?_⟩
    · rintro c (hc | hc)
      · have := h1 c hc
        omega
      · have := h4 c hc
        omega
    · rintro T Y b (h | h)
      · have := h2 T Y b h
        omega
      · have := h5 T Y b h
        omega

theorem pair_three_one : pair 3 1 = 19 := rfl

/-- **The codes of the cells and marks of the board of a complete list are bounded.** -/
theorem boardOf_bound (ops : List GOp) (X₀ ℓ₀ : Nat) (hok : BoardOK ops ℓ₀) (Z : Nat)
    (hZ : X₀ + gwidth (closeOps ops) + ℓ₀ + 2 + ggrow (closeOps ops) ≤ Z) :
    (∀ X Y, (boardOf ops X₀ ℓ₀).cell X Y → pair X Y < pair (pair Z Z) 19 + 1) ∧
    (∀ X Y d k, (boardOf ops X₀ ℓ₀).Mark X Y d k →
      pair (pair X Y) (pair d.index k) < pair (pair Z Z) 19 + 1) := by
  obtain ⟨hcols, hcaps⟩ := gops_top (closeOps ops) X₀ ℓ₀ (ℓ₀ + 1) hok.1
  have hlen : (boardOf ops X₀ ℓ₀).cols.length = gwidth (closeOps ops) := gcols_length _ _ _
  -- the bounds of a column and of a cap
  have hcol : ∀ X c, (boardOf ops X₀ ℓ₀).colAt X = some c → X ≤ Z ∧ c.hi ≤ Z ∧ c.shi ≤ Z := by
    intro X c hc
    obtain ⟨hmem, _, hX⟩ := (boardOf ops X₀ ℓ₀).mem_of_colAt hc
    have := hcols c hmem
    rw [hlen] at hX
    have hX' : X < X₀ + gwidth (closeOps ops) := hX
    omega
  have hcap : ∀ T Y b, (T, Y, b) ∈ (boardOf ops X₀ ℓ₀).caps → T ≤ Z ∧ Y ≤ Z := by
    intro T Y b h
    rcases List.mem_cons.mp h with h' | h'
    · simp only [Prod.mk.injEq] at h'
      omega
    · have h1 := gcaps_time _ _ _ _ _ _ _ h'
      have h2 := hcaps T Y b h'
      omega
  have hcode : ∀ X Y e, X ≤ Z → Y ≤ Z → e ≤ 19 → pair (pair X Y) e < pair (pair Z Z) 19 + 1 := by
    intro X Y e hX hY he
    have := pair_mono (pair_mono hX hY) he
    omega
  have hside : ∀ (d : Side) (b : Bool), pair d.index b.toNat ≤ 19 := by
    intro d b
    rw [← pair_three_one]
    apply pair_mono
    · cases d <;> simp [Side.index]
    · cases b <;> simp
  refine ⟨?_, ?_⟩
  · rintro X Y ⟨c, hc, hin⟩
    obtain ⟨hX, h1, h2⟩ := hcol X c hc
    have hY : Y ≤ Z := by
      unfold Col.In at hin
      omega
    have h3 := pair_mono hX hY
    have h4 := pair_ge (pair Z Z) 19
    omega
  · intro X Y d k hm
    cases d with
    | north =>
      obtain ⟨c, hc, h⟩ := hm
      obtain ⟨hX, h1, h2⟩ := hcol X c hc
      rcases h with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
      · rw [h5]; exact hcode X Y _ hX (by omega) (hside .north _)
      · rw [h5]; exact hcode X Y _ hX (by omega) (hside .north _)
    | south =>
      obtain ⟨c, hc, h⟩ := hm
      obtain ⟨hX, h1, h2⟩ := hcol X c hc
      rcases h with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
      · rw [h5]; exact hcode X Y _ hX (by omega) (hside .south _)
      · rw [h5]; exact hcode X Y _ hX (by omega) (hside .south _)
    | west =>
      obtain ⟨b, hb, hk⟩ := hm
      obtain ⟨h1, h2⟩ := hcap X Y b hb
      rw [hk]; exact hcode X Y _ h1 h2 (hside .west _)
    | east =>
      obtain ⟨b, hb, hk⟩ := hm
      obtain ⟨h1, h2⟩ := hcap (X + 1) Y b hb
      rw [hk]; exact hcode X Y _ (by omega) h2 (hside .east _)

end Tiling
