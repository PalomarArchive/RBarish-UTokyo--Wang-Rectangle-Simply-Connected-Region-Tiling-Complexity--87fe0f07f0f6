module

public import Tiling.Rect2.Basic
import Lean.Elab.Tactic.Omega

/-!
# Tilings by one rectangle

A finite set of cells has at most one tiling by translates of one rectangle `a × b` with
positive sides, and the greedy rule finds it. The lowest cell of the set, and among the lowest
cells the leftmost one, must be the lower left cell of its tile, because the lower left cell of
that tile belongs to the set and does not come before it. The procedure `greedy a b D` removes
this tile, if all its cells belong to the set, and repeats; it returns the tiling, or `none` if
there is none.

* `greedy_sound`: a result of the procedure is a tiling.
* `greedy_complete`: if the set has a tiling, the procedure returns a list with the same tiles.
* `tileable_one_iff`: the set has a tiling exactly if the procedure succeeds (for all sizes,
  including sizes with a side of length zero).
* `tiling_one_unique`: two tilings of a finite set by one rectangle have the same tiles.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-- All cells of the rectangle `a × b` with lower left cell `p` belong to the list `D`. -/
def rectIn (a b : Nat) (p : Cell) (D : List Cell) : Bool :=
  (List.range a).all (fun i => (List.range b).all (fun j => decide ((p.1 + i, p.2 + j) ∈ D)))

theorem rectIn_iff (a b : Nat) (p : Cell) (D : List Cell) :
    rectIn a b p D = true ↔ ∀ c, InRect a b p c → c ∈ D := by
  unfold rectIn
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h c hc
    unfold InRect at hc
    have h2 := h (c.1 - p.1).toNat (by omega) (c.2 - p.2).toNat (by omega)
    have e1 : p.1 + ((c.1 - p.1).toNat : Int) = c.1 := by omega
    have e2 : p.2 + ((c.2 - p.2).toNat : Int) = c.2 := by omega
    rw [e1, e2] at h2
    exact h2
  · intro h i hi j hj
    apply h
    unfold InRect
    dsimp only
    omega

/-- **The greedy procedure for one rectangle** `a × b`: it returns a tiling of the finite set
`D` (given as a list of cells) or `none`. It places the tile whose lower left cell is the lowest
and, among the lowest, leftmost cell of the set, if all its cells belong to the set, removes it,
and repeats. -/
def greedy (a b : Nat) (D : List Cell) : Option (List (Nat × Nat × Cell)) :=
  match D with
  | [] => some []
  | c :: l =>
    if _h : 0 < a ∧ 0 < b then
      if rectIn a b (lowest c l) (c :: l) then
        (greedy a b ((c :: l).filter (fun d => !decide (InRect a b (lowest c l) d)))).map
          ((a, b, lowest c l) :: ·)
      else none
    else none
termination_by D.length
decreasing_by
  apply List.length_filter_lt_length_iff_exists.mpr
  refine ⟨lowest c l, lowest_mem c l, ?_⟩
  have : InRect a b (lowest c l) (lowest c l) := by unfold InRect; omega
  simp [this]

theorem greedy_nil (a b : Nat) : greedy a b [] = some [] := by
  rw [greedy]

theorem greedy_cons (a b : Nat) (c : Cell) (l : List Cell) :
    greedy a b (c :: l) =
      if 0 < a ∧ 0 < b then
        if rectIn a b (lowest c l) (c :: l) then
          (greedy a b ((c :: l).filter (fun d => !decide (InRect a b (lowest c l) d)))).map
            ((a, b, lowest c l) :: ·)
        else none
      else none := by
  rw [greedy]
  by_cases h : 0 < a ∧ 0 < b
  · rw [dite_eq_left h, ite_eq_left h]
  · rw [dite_eq_right h, ite_eq_right h]

theorem mem_filter_not_inRect (a b : Nat) (p : Cell) (D : List Cell) (d : Cell) :
    d ∈ D.filter (fun d => !decide (InRect a b p d)) ↔ d ∈ D ∧ ¬ InRect a b p d := by
  simp [List.mem_filter]

/-- **Soundness of the greedy procedure.** A list returned by `greedy` is a tiling. -/
theorem greedy_sound (a b : Nat) (D : List Cell) (placed : List (Nat × Nat × Cell))
    (h : greedy a b D = some placed) : IsRectTiling [(a, b)] (fun c => c ∈ D) placed := by
  have key : ∀ n (D : List Cell), D.length ≤ n → ∀ placed, greedy a b D = some placed →
      IsRectTiling [(a, b)] (fun c => c ∈ D) placed := by
    intro n
    induction n with
    | zero =>
      intro D hD placed h
      match D with
      | [] =>
        rw [greedy_nil] at h
        cases h
        exact isRectTiling_nil _ _ (fun c hc => by simp at hc)
      | _ :: _ => simp at hD
    | succ n ih =>
      intro D hD placed h
      match D with
      | [] =>
        rw [greedy_nil] at h
        cases h
        exact isRectTiling_nil _ _ (fun c hc => by simp at hc)
      | c :: l =>
        rw [greedy_cons] at h
        by_cases hab : 0 < a ∧ 0 < b
        · rw [ite_eq_left hab] at h
          by_cases hr : rectIn a b (lowest c l) (c :: l) = true
          · rw [ite_eq_left hr] at h
            obtain ⟨placed', h', rfl⟩ := Option.map_eq_some_iff.mp h
            have hlen : ((c :: l).filter
                (fun d => !decide (InRect a b (lowest c l) d))).length ≤ n := by
              have := (List.length_filter_lt_length_iff_exists
                (p := fun d => !decide (InRect a b (lowest c l) d)) (l := c :: l)).mpr
                ⟨lowest c l, lowest_mem c l, by
                  have : InRect a b (lowest c l) (lowest c l) := by unfold InRect; omega
                  simp [this]⟩
              simp only [List.length_cons] at hD this
              omega
            have ht := ih _ hlen placed' h'
            refine tiling_cons ht (List.mem_singleton.mpr rfl) ?_ ?_
            · intro d hd hd'
              exact ((mem_filter_not_inRect a b _ _ d).mp hd').2 hd
            · intro d
              rw [mem_filter_not_inRect]
              constructor
              · intro hd
                by_cases hin : InRect a b (lowest c l) d
                · exact Or.inl hin
                · exact Or.inr ⟨hd, hin⟩
              · rintro (hd | hd)
                · exact (rectIn_iff a b _ _).mp hr d hd
                · exact hd.1
          · rw [ite_eq_right hr] at h
            cases h
        · rw [ite_eq_right hab] at h
          cases h
  exact key _ D (Nat.le_refl _) placed h

/-- The lower left cell of a tile with positive sides belongs to the tile. -/
theorem inRect_self (a b : Nat) (ha : 0 < a) (hb : 0 < b) (p : Cell) : InRect a b p p := by
  unfold InRect; omega

/-- **Completeness of the greedy procedure.** If the finite set `D` has a tiling by the
rectangle `a × b` with positive sides, the procedure returns a list with the same tiles. -/
theorem greedy_complete (a b : Nat) (ha : 0 < a) (hb : 0 < b) (D : List Cell)
    (placed : List (Nat × Nat × Cell)) (h : IsRectTiling [(a, b)] (fun c => c ∈ D) placed) :
    ∃ placed', greedy a b D = some placed' ∧ ∀ t, t ∈ placed' ↔ t ∈ placed := by
  have key : ∀ n (D : List Cell), D.length ≤ n → ∀ placed,
      IsRectTiling [(a, b)] (fun c => c ∈ D) placed →
      ∃ placed', greedy a b D = some placed' ∧ ∀ t, t ∈ placed' ↔ t ∈ placed := by
    have hnil : ∀ placed, IsRectTiling [(a, b)] (fun c => c ∈ ([] : List Cell)) placed →
        ∃ placed', greedy a b [] = some placed' ∧ ∀ t, t ∈ placed' ↔ t ∈ placed := by
      intro placed h
      refine ⟨[], greedy_nil a b, fun t => ?_⟩
      simp only [List.not_mem_nil, false_iff]
      intro ht
      have hsz := List.mem_singleton.mp (tiling_size h ht)
      have hc := tiling_mem h ht (c := t.2.2) (by
        show InRect t.1 t.2.1 t.2.2 t.2.2
        rw [show t.1 = a from congrArg Prod.fst hsz, show t.2.1 = b from congrArg Prod.snd hsz]
        exact inRect_self a b ha hb _)
      simp at hc
    intro n
    induction n with
    | zero =>
      intro D hD placed h
      match D with
      | [] => exact hnil placed h
      | _ :: _ => simp at hD
    | succ n ih =>
      intro D hD placed h
      match D with
      | [] => exact hnil placed h
      | c :: l =>
        -- the tile at the lowest cell
        have hp := lowest_mem c l
        obtain ⟨t, ht, hct⟩ := tiling_cover h hp
        have hsz := List.mem_singleton.mp (tiling_size h ht)
        have e1 : t.1 = a := congrArg Prod.fst hsz
        have e2 : t.2.1 = b := congrArg Prod.snd hsz
        have hq : t.2.2 ∈ c :: l := tiling_mem h ht (c := t.2.2) (by
          show InRect t.1 t.2.1 t.2.2 t.2.2
          rw [e1, e2]; exact inRect_self a b ha hb _)
        have hnb := not_before_lowest c l t.2.2 hq
        have eq : t.2.2 = lowest c l := by
          unfold Covers InRect at hct
          unfold Before at hnb
          rw [e1, e2] at hct
          apply Prod.ext <;> omega
        have ht_eq : t = (a, b, lowest c l) := by
          obtain ⟨t1, t2, t3⟩ := t
          dsimp only at e1 e2 eq
          rw [e1, e2, eq]
        subst ht_eq
        have hr : rectIn a b (lowest c l) (c :: l) = true :=
          (rectIn_iff a b _ _).mpr (fun d hd => tiling_mem h ht hd)
        -- the rest of the set
        have hrest := tiling_diff h (fun t' => decide (t' = (a, b, lowest c l)))
          (T := fun d => InRect a b (lowest c l) d) (fun d => by
            simp only [decide_eq_true_eq]
            constructor
            · intro hd; exact ⟨_, ht, rfl, hd⟩
            · rintro ⟨t', _, rfl, hd⟩; exact hd)
        have hrest' := tiling_congr hrest (S' := fun d =>
          d ∈ (c :: l).filter (fun d => !decide (InRect a b (lowest c l) d)))
          (fun d => (mem_filter_not_inRect a b _ _ d).symm)
        have hlen : ((c :: l).filter
            (fun d => !decide (InRect a b (lowest c l) d))).length ≤ n := by
          have := (List.length_filter_lt_length_iff_exists
            (p := fun d => !decide (InRect a b (lowest c l) d)) (l := c :: l)).mpr
            ⟨lowest c l, hp, by simp [inRect_self a b ha hb]⟩
          simp only [List.length_cons] at hD this
          omega
        obtain ⟨placed'', hg, hmem⟩ := ih _ hlen _ hrest'
        refine ⟨(a, b, lowest c l) :: placed'', ?_, fun t' => ?_⟩
        · rw [greedy_cons, ite_eq_left ⟨ha, hb⟩, ite_eq_left hr, hg]
          rfl
        · rw [List.mem_cons, hmem t']
          simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
          constructor
          · rintro (rfl | ⟨h1, _⟩)
            · exact ht
            · exact h1
          · intro h1
            by_cases e : t' = (a, b, lowest c l)
            · exact Or.inl e
            · exact Or.inr ⟨h1, e⟩
  exact key _ D (Nat.le_refl _) placed h

/-- A tiling by a rectangle with a side of length zero covers no cell. -/
theorem not_mem_of_zero (a b : Nat) (hab : ¬ (0 < a ∧ 0 < b)) {S : Cell → Prop}
    {placed : List (Nat × Nat × Cell)} (h : IsRectTiling [(a, b)] S placed) (c : Cell) :
    ¬ S c := by
  intro hc
  obtain ⟨t, ht, hct⟩ := tiling_cover h hc
  have hsz := List.mem_singleton.mp (tiling_size h ht)
  have e1 : t.1 = a := congrArg Prod.fst hsz
  have e2 : t.2.1 = b := congrArg Prod.snd hsz
  unfold Covers InRect at hct
  rw [e1, e2] at hct
  omega

/-- **Tilings by one rectangle are decided by the greedy procedure**, for all sizes. -/
theorem tileable_one_iff (a b : Nat) (D : List Cell) :
    Tileable [(a, b)] (fun c => c ∈ D) ↔ (greedy a b D).isSome = true := by
  constructor
  · rintro ⟨placed, h⟩
    by_cases hab : 0 < a ∧ 0 < b
    · obtain ⟨placed', hg, _⟩ := greedy_complete a b hab.1 hab.2 D placed h
      rw [hg]; rfl
    · match D with
      | [] => rw [greedy_nil]; rfl
      | c :: l => exact absurd List.mem_cons_self (not_mem_of_zero a b hab h c)
  · intro h
    obtain ⟨placed, hp⟩ := Option.isSome_iff_exists.mp h
    exact ⟨placed, greedy_sound a b D placed hp⟩

/-- **Uniqueness.** Two tilings of a finite set by one rectangle with positive sides have the
same tiles. -/
theorem tiling_one_unique (a b : Nat) (ha : 0 < a) (hb : 0 < b) (S : Cell → Prop)
    (cells : List Cell) (hfin : ∀ c, S c → c ∈ cells) {p₁ p₂ : List (Nat × Nat × Cell)}
    (h₁ : IsRectTiling [(a, b)] S p₁) (h₂ : IsRectTiling [(a, b)] S p₂) :
    ∀ t, t ∈ p₁ ↔ t ∈ p₂ := by
  classical
  have hD : ∀ c, S c ↔ c ∈ cells.filter (fun c => decide (S c)) := by
    intro c
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => ⟨hfin c h, h⟩, fun h => h.2⟩
  obtain ⟨q₁, hg₁, hm₁⟩ := greedy_complete a b ha hb _ p₁ (tiling_congr h₁ hD)
  obtain ⟨q₂, hg₂, hm₂⟩ := greedy_complete a b ha hb _ p₂ (tiling_congr h₂ hD)
  rw [hg₁] at hg₂
  cases hg₂
  intro t
  rw [← hm₁, ← hm₂]

end Tiling.Rect2
