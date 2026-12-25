module

public import Tiling.Rect2.BrickRegions
import Lean.Elab.Tactic.Omega

/-!
# Pairs with a unit side: the unit square and two rectangles of height one

* `tileable_unit`: every finite set has a tiling by unit squares.
* `tileable_rows_iff`: for two rectangles `m × 1` and `r × 1` with positive widths, the rows of
  a finite set are tiled independently, and a set has a tiling exactly if every row has a length
  of the form `α m + β r` with `α, β ≥ 0`. A *row* of `S` is a maximal set of horizontally
  consecutive cells of `S`: `IsRow S x y ℓ` says that the cells `(x + k, y)` with `k < ℓ` belong
  to `S` and the cells `(x - 1, y)` and `(x + ℓ, y)` do not.
* `isComb_iff`: a decision procedure for lengths of the form `α m + β r`.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-- **The unit square.** Every finite set has a tiling by unit squares. -/
theorem tileable_unit (S : Cell → Prop) (hfin : IsFinite S) : Tileable [(1, 1)] S := by
  classical
  obtain ⟨cells, hcells⟩ := hfin
  let L := dedup (cells.filter (fun c => decide (S c)))
  have hL : ∀ c, c ∈ L ↔ S c := by
    intro c
    rw [mem_dedup, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hcells c h, h⟩⟩
  have hunit : ∀ c d : Cell, InRect 1 1 c d ↔ d = c := by
    intro c d
    unfold InRect
    constructor
    · intro h; ext <;> omega
    · rintro rfl; omega
  refine ⟨L.map (fun c => (1, 1, c)), fun t ht => ?_, ?_, fun d => ?_⟩
  · obtain ⟨c, _, rfl⟩ := List.mem_map.mp ht
    exact List.mem_singleton.mpr rfl
  · refine List.pairwise_map.mpr ((nodup_dedup _).imp (fun {c c'} hne d hd => ?_))
    exact hne (((hunit c d).mp hd.1).symm.trans ((hunit c' d).mp hd.2))
  · constructor
    · intro hd
      exact ⟨(1, 1, d), List.mem_map.mpr ⟨d, (hL d).mpr hd, rfl⟩, (hunit d d).mpr rfl⟩
    · rintro ⟨t, ht, hdt⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
      rw [(hunit c d).mp hdt]
      exact (hL c).mp hc

/-- A set has a tiling by a list of sizes that contains the unit square, if it is finite. -/
theorem tileable_of_unit_mem {sizes : List (Nat × Nat)} (h : (1, 1) ∈ sizes) (S : Cell → Prop)
    (hfin : IsFinite S) : Tileable sizes S :=
  (tileable_unit S hfin).mono_sizes (fun z hz => by rw [List.mem_singleton.mp hz]; exact h)

/-! ### Rows -/

/-- `(x, y)` is the left end of a row of `S` with `ℓ` cells. -/
def IsRow (S : Cell → Prop) (x y : Int) (ℓ : Nat) : Prop :=
  (∀ k : Nat, k < ℓ → S (x + k, y)) ∧ ¬ S (x - 1, y) ∧ ¬ S (x + ℓ, y)

/-- The length `ℓ` is a sum of copies of `m` and `r`. -/
def IsComb (m r ℓ : Nat) : Prop := ∃ α β : Nat, ℓ = α * m + β * r

/-- A decision procedure for `IsComb`. -/
def isCombB (m r ℓ : Nat) : Bool :=
  (List.range (ℓ + 1)).any (fun α => (List.range (ℓ + 1)).any (fun β => α * m + β * r == ℓ))

theorem isComb_iff (m r ℓ : Nat) (hm : 0 < m) (hr : 0 < r) :
    IsComb m r ℓ ↔ isCombB m r ℓ = true := by
  unfold IsComb isCombB
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨α, β, h⟩
    have h1 : α ≤ α * m := Nat.le_mul_of_pos_right α hm
    have h2 : β ≤ β * r := Nat.le_mul_of_pos_right β hr
    exact ⟨α, by omega, β, by omega, h.symm⟩
  · rintro ⟨α, _, β, _, h⟩
    exact ⟨α, β, h.symm⟩

/-- The bars of widths `ws`, placed one after the other in the row `y` from `x` on. -/
def rowTiles (y : Int) : Int → List Nat → List (Nat × Nat × Cell)
  | _, [] => []
  | x, w :: ws => (w, 1, (x, y)) :: rowTiles y (x + w) ws

theorem rowTiles_tiling (sizes : List (Nat × Nat)) (y : Int) (ws : List Nat)
    (hws : ∀ w, w ∈ ws → (w, 1) ∈ sizes) (x : Int) :
    IsRectTiling sizes (fun c => c.2 = y ∧ x ≤ c.1 ∧ c.1 < x + ws.sum) (rowTiles y x ws) := by
  induction ws generalizing x with
  | nil =>
    exact isRectTiling_nil _ _ (fun c hc => by simp only [List.sum_nil] at hc; omega)
  | cons w ws ih =>
    refine tiling_cons (ih (fun w' hw' => hws w' (List.mem_cons_of_mem _ hw')) (x + w))
      (hws w List.mem_cons_self) ?_ ?_
    · intro c hc hc'
      unfold Covers InRect at hc
      dsimp only at hc hc'
      omega
    · intro c
      unfold Covers InRect
      simp only [List.sum_cons]
      omega

theorem sum_replicate_nat (n w : Nat) : (List.replicate n w).sum = n * w := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul]; omega

/-- **Rows are tiled independently.** For two rectangles `m × 1` and `r × 1` with positive
widths, a finite set has a tiling exactly if every row has a length `α m + β r`. -/
theorem tileable_rows_iff (m r : Nat) (hm : 0 < m) (hr : 0 < r) (S : Cell → Prop)
    (hfin : IsFinite S) :
    Tileable [(m, 1), (r, 1)] S ↔ ∀ x y ℓ, IsRow S x y ℓ → IsComb m r ℓ := by
  constructor
  · -- a tiling covers each row by bars that lie in the row
    rintro ⟨placed, hp⟩ x y ℓ ⟨hin, hl, hr'⟩
    have walk : ∀ n : Nat, ∀ x' : Int, x ≤ x' → x' + n = x + ℓ →
        (∀ t, t ∈ placed → ¬ (Covers t (x' - 1, y) ∧ Covers t (x', y))) →
        IsComb m r n := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro x' hx' hn hsep
        by_cases hn0 : n = 0
        · exact ⟨0, 0, by simp [hn0]⟩
        · have hS : S (x', y) := by
            have := hin (x' - x).toNat (by omega)
            have e : x + (((x' - x).toNat : Nat) : Int) = x' := by omega
            rw [e] at this
            exact this
          obtain ⟨t, ht, hct⟩ := tiling_cover hp hS
          have hsz := tiling_size hp ht
          have hw : t.2.1 = 1 ∧ (t.1 = m ∨ t.1 = r) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hsz
            rcases hsz with e | e
            · exact ⟨congrArg Prod.snd e, Or.inl (congrArg Prod.fst e)⟩
            · exact ⟨congrArg Prod.snd e, Or.inr (congrArg Prod.fst e)⟩
          have hpos : 0 < t.1 := by rcases hw.2 with e | e <;> omega
          unfold Covers InRect at hct
          rw [hw.1] at hct
          -- the tile starts at `x'`
          have hstart : t.2.2.1 = x' := by
            apply Classical.byContradiction
            intro hne
            apply hsep t ht
            unfold Covers InRect
            rw [hw.1]
            dsimp only at hct ⊢
            omega
          -- the tile ends inside the row
          have hle : t.1 ≤ n := by
            apply Classical.byContradiction
            intro hgt
            apply hr'
            have := tiling_mem hp ht (c := (x + ℓ, y)) (by
              unfold Covers InRect
              rw [hw.1]
              dsimp only at hct ⊢
              omega)
            exact this
          have hrest := ih (n - t.1) (by omega) (x' + t.1) (by omega) (by omega) (by
            intro t' ht' ⟨h1, h2⟩
            have e := tiling_eq_of_covers hp ht ht' (c := (x' + t.1 - 1, y)) (by
              unfold Covers InRect
              rw [hw.1]
              dsimp only at hct ⊢
              omega) h1
            subst e
            unfold Covers InRect at h2
            rw [hw.1] at h2
            dsimp only at h2
            omega)
          obtain ⟨α, β, hab⟩ := hrest
          rcases hw.2 with e | e
          · exact ⟨α + 1, β, by rw [Nat.succ_mul]; omega⟩
          · exact ⟨α, β + 1, by rw [Nat.succ_mul]; omega⟩
    exact walk ℓ x (Int.le_refl _) rfl (fun t ht h => hl (tiling_mem hp ht h.1))
  · -- remove the row of the lowest cell and repeat
    intro hrows
    classical
    obtain ⟨cells, hcells⟩ := hfin
    have key : ∀ n (L : List Cell) (S : Cell → Prop), (∀ c, S c ↔ c ∈ L) → L.length ≤ n →
        (∀ x y ℓ, IsRow S x y ℓ → IsComb m r ℓ) → Tileable [(m, 1), (r, 1)] S := by
      intro n
      induction n with
      | zero =>
        intro L S hS hL _
        have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst this
        exact tileable_of_empty _ _ (fun c hc => by simpa using (hS c).mp hc)
      | succ n ih =>
        intro L S hS hL hrows
        match L, hS, hL with
        | [], hS, _ => exact tileable_of_empty _ _ (fun c hc => by simpa using (hS c).mp hc)
        | c₀ :: L₀, hS, hL =>
          have hmem := lowest_mem c₀ L₀
          have hnb := not_before_lowest c₀ L₀
          generalize lowest c₀ L₀ = c at hmem hnb
          have hc : S c := (hS c).mpr hmem
          -- the row of `c`
          have hex : ∃ k : Nat, ¬ S (c.1 + k, c.2) := by
            obtain ⟨k, hk, _⟩ := exists_exit_north (S := fun d => S (d.2, d.1))
              ⟨(c₀ :: L₀).map (fun d => (d.2, d.1)), fun d hd =>
                List.mem_map.mpr ⟨(d.2, d.1), (hS _).mp hd, rfl⟩⟩ (c.2, c.1)
            exact ⟨k, hk⟩
          obtain ⟨k, hk, hlt⟩ := exists_first (fun k : Nat => S (c.1 + k, c.2)) hex
          have hleft : ¬ S (c.1 - 1, c.2) := by
            intro h
            have := hnb _ ((hS _).mp h)
            unfold Before at this
            dsimp only at this
            omega
          have hrow : IsRow S c.1 c.2 k := ⟨hlt, hleft, hk⟩
          obtain ⟨α, β, hab⟩ := hrows _ _ _ hrow
          let row : Cell → Prop := fun d => d.2 = c.2 ∧ c.1 ≤ d.1 ∧ d.1 < c.1 + k
          have hrowT : Tileable [(m, 1), (r, 1)] row := by
            refine ⟨rowTiles c.2 c.1 (List.replicate α m ++ List.replicate β r), ?_⟩
            refine tiling_congr (rowTiles_tiling _ c.2 _ (fun w hw => ?_) c.1) (fun d => ?_)
            · rcases List.mem_append.mp hw with hw | hw
              · rw [List.eq_of_mem_replicate hw]; exact List.mem_cons_self
              · rw [List.eq_of_mem_replicate hw]
                exact List.mem_cons_of_mem _ List.mem_cons_self
            · rw [List.sum_append, sum_replicate_nat, sum_replicate_nat]
              show _ ↔ d.2 = c.2 ∧ c.1 ≤ d.1 ∧ d.1 < c.1 + k
              rw [hab]
          have hrowS : ∀ d, row d → S d := by
            rintro d ⟨h1, h2, h3⟩
            have := hlt (d.1 - c.1).toNat (by omega)
            have e : (c.1 + (((d.1 - c.1).toNat : Nat) : Int), c.2) = d := by
              ext <;> dsimp only <;> omega
            rw [e] at this
            exact this
          -- the rest
          let S' : Cell → Prop := fun d => S d ∧ ¬ row d
          let L' := (c₀ :: L₀).filter (fun d => !decide (row d))
          have hS' : ∀ d, S' d ↔ d ∈ L' := by
            intro d
            simp only [S', L', List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
            rw [hS d]
          have hL' : L'.length ≤ n := by
            have hk0 : 0 < k := by
              apply Classical.byContradiction
              intro h0
              apply hk
              have e : c.1 + ((k : Nat) : Int) = c.1 := by omega
              rw [e]
              exact hc
            have := (List.length_filter_lt_length_iff_exists (p := fun d => !decide (row d))
              (l := c₀ :: L₀)).mpr ⟨c, hmem, by
                intro h
                simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
                exact h ⟨rfl, Int.le_refl _, by omega⟩⟩
            simp only [List.length_cons] at hL this
            show ((c₀ :: L₀).filter (fun d => !decide (row d))).length ≤ n
            omega
          have hrows' : ∀ x y ℓ, IsRow S' x y ℓ → IsComb m r ℓ := by
            rintro x y ℓ ⟨hin, hl, hr'⟩
            by_cases hℓ : ℓ = 0
            · exact ⟨0, 0, by simp [hℓ]⟩
            apply hrows x y ℓ
            refine ⟨fun k' hk' => (hin k' hk').1, ?_, ?_⟩
            · intro h
              apply hl
              refine ⟨h, ?_⟩
              rintro ⟨e1, e2, e3⟩
              have h0 := hin 0 (by omega)
              dsimp only at e1 e2 e3
              apply h0.2
              refine ⟨e1, by dsimp only; omega, ?_⟩
              dsimp only
              apply Classical.byContradiction
              intro hge
              apply hk
              have e : (c.1 + ((k : Nat) : Int), c.2) = (x + ((0 : Nat) : Int), y) := by
                ext <;> dsimp only <;> omega
              rw [e]
              exact h0.1
            · intro h
              apply hr'
              refine ⟨h, ?_⟩
              rintro ⟨e1, e2, e3⟩
              have h0 := hin (ℓ - 1) (by omega)
              dsimp only at e1 e2 e3
              apply h0.2
              refine ⟨e1, ?_, by dsimp only; omega⟩
              dsimp only
              apply Classical.byContradiction
              intro hlt'
              apply hleft
              have e : (c.1 - 1, c.2) = (x + (((ℓ - 1 : Nat) : Nat) : Int), y) := by
                ext <;> dsimp only <;> omega
              rw [e]
              exact h0.1
          have hT' := ih L' S' hS' hL' hrows'
          refine Tileable.union hrowT hT' (fun d hd hd' => hd'.2 hd) (fun d => ?_)
          constructor
          · intro hd
            by_cases hr : row d
            · exact Or.inl hr
            · exact Or.inr ⟨hd, hr⟩
          · rintro (hd | hd)
            · exact hrowS d hd
            · exact hd.1
    have hS : ∀ c, S c ↔ c ∈ cells.filter (fun c => decide (S c)) := by
      intro c
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => ⟨hcells c h, h⟩, fun h => h.2⟩
    exact key _ _ S hS (Nat.le_refl _) hrows

end Tiling.Rect2
