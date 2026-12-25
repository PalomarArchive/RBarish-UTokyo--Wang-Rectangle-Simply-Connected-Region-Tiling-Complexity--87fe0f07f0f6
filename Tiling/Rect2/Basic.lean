module

public import Tiling.Rect.Defs
public import Tiling.Grid.Joined
import Lean.Elab.Tactic.Omega

/-!
# Basic facts on tilings by rectangles

Elementary facts about tilings by rectangles (`IsRectTiling`) that are used throughout the
proof that tiling by at most two rectangles is decidable in polynomial time: tilings of unions
and of parts, the order of cells by the second and then the first coordinate, and finite sums.

**Reading of the coordinates.** The definitions of the library (`InRect`, `IsRectTiling`,
`IsRegion`) are combinatorial and do not depend on how the grid is drawn. In the files of
`Tiling/Rect2/` the second coordinate is read as increasing to the north, the usual reading for
arguments with tiling groups: the anchor `p` of the rectangle `InRect w h p`, its cell with the
smallest coordinates, is then its lower left cell, and the *lowest* cell of a set is a cell with
the smallest second coordinate. No change of coordinates is involved.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

instance instDecidableInRect (w h : Nat) (p c : Cell) : Decidable (InRect w h p c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- A set of cells has a tiling by rectangles with sizes in `sizes`. -/
def Tileable (sizes : List (Nat × Nat)) (S : Cell → Prop) : Prop :=
  ∃ placed, IsRectTiling sizes S placed

/-- The cells of a placed rectangle `(w, h, p)`. -/
abbrev Covers (t : Nat × Nat × Cell) (c : Cell) : Prop := InRect t.1 t.2.1 t.2.2 c

theorem tiling_mem {sizes : List (Nat × Nat)} {S : Cell → Prop}
    {placed : List (Nat × Nat × Cell)} (h : IsRectTiling sizes S placed) {t : Nat × Nat × Cell}
    (ht : t ∈ placed) {c : Cell} (hc : Covers t c) : S c :=
  (h.2.2 c).mpr ⟨t, ht, hc⟩

theorem tiling_size {sizes : List (Nat × Nat)} {S : Cell → Prop}
    {placed : List (Nat × Nat × Cell)} (h : IsRectTiling sizes S placed) {t : Nat × Nat × Cell}
    (ht : t ∈ placed) : (t.1, t.2.1) ∈ sizes :=
  h.1 t ht

theorem tiling_cover {sizes : List (Nat × Nat)} {S : Cell → Prop}
    {placed : List (Nat × Nat × Cell)} (h : IsRectTiling sizes S placed) {c : Cell} (hc : S c) :
    ∃ t, t ∈ placed ∧ Covers t c :=
  (h.2.2 c).mp hc

/-- Two tiles of a tiling that share a cell are equal. -/
theorem tiling_eq_of_covers {sizes : List (Nat × Nat)} {S : Cell → Prop}
    {placed : List (Nat × Nat × Cell)} (h : IsRectTiling sizes S placed)
    {t t' : Nat × Nat × Cell} (ht : t ∈ placed) (ht' : t' ∈ placed) {c : Cell}
    (hc : Covers t c) (hc' : Covers t' c) : t = t' := by
  have hpw := h.2.1
  clear h
  induction placed with
  | nil => simp at ht
  | cons a l ih =>
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp ht with rfl | h1
    · rcases List.mem_cons.mp ht' with rfl | h2
      · rfl
      · exact absurd ⟨hc, hc'⟩ (hpw.1 t' h2 c)
    · rcases List.mem_cons.mp ht' with rfl | h2
      · exact absurd ⟨hc', hc⟩ (hpw.1 t h1 c)
      · exact ih h1 h2 hpw.2

theorem tiling_congr {sizes : List (Nat × Nat)} {S S' : Cell → Prop}
    {placed : List (Nat × Nat × Cell)} (h : IsRectTiling sizes S placed)
    (hS : ∀ c, S c ↔ S' c) : IsRectTiling sizes S' placed :=
  ⟨h.1, h.2.1, fun c => (hS c).symm.trans (h.2.2 c)⟩

theorem Tileable.congr {sizes : List (Nat × Nat)} {S S' : Cell → Prop} (h : Tileable sizes S)
    (hS : ∀ c, S c ↔ S' c) : Tileable sizes S' := by
  obtain ⟨placed, hp⟩ := h
  exact ⟨placed, (tiling_congr hp) hS⟩

theorem tiling_mono_sizes {sizes sizes' : List (Nat × Nat)} {S : Cell → Prop}
    {placed : List (Nat × Nat × Cell)} (h : IsRectTiling sizes S placed)
    (hs : ∀ z, z ∈ sizes → z ∈ sizes') : IsRectTiling sizes' S placed :=
  ⟨fun t ht => hs _ (h.1 t ht), h.2.1, h.2.2⟩

theorem Tileable.mono_sizes {sizes sizes' : List (Nat × Nat)} {S : Cell → Prop}
    (h : Tileable sizes S) (hs : ∀ z, z ∈ sizes → z ∈ sizes') : Tileable sizes' S := by
  obtain ⟨placed, hp⟩ := h
  exact ⟨placed, (tiling_mono_sizes hp) hs⟩

/-- The empty list tiles the empty set. -/
theorem isRectTiling_nil (sizes : List (Nat × Nat)) (S : Cell → Prop) (hS : ∀ c, ¬ S c) :
    IsRectTiling sizes S [] := by
  refine ⟨fun t ht => by simp at ht, List.Pairwise.nil, fun c => ?_⟩
  simp only [List.not_mem_nil, false_and, exists_false, iff_false]
  exact hS c

theorem tileable_of_empty (sizes : List (Nat × Nat)) (S : Cell → Prop) (hS : ∀ c, ¬ S c) :
    Tileable sizes S :=
  ⟨[], isRectTiling_nil sizes S hS⟩

/-- Adding a tile to a tiling of the rest of the set. -/
theorem tiling_cons {sizes : List (Nat × Nat)} {S S' : Cell → Prop}
    {placed : List (Nat × Nat × Cell)} {t : Nat × Nat × Cell} (h : IsRectTiling sizes S' placed)
    (hsz : (t.1, t.2.1) ∈ sizes) (hdis : ∀ c, Covers t c → ¬ S' c)
    (hS : ∀ c, S c ↔ Covers t c ∨ S' c) : IsRectTiling sizes S (t :: placed) := by
  refine ⟨fun t' ht' => ?_, ?_, fun c => ?_⟩
  · rcases List.mem_cons.mp ht' with rfl | ht'
    · exact hsz
    · exact h.1 t' ht'
  · refine List.pairwise_cons.mpr ⟨fun t' ht' c hc => ?_, h.2.1⟩
    exact hdis c hc.1 ((tiling_mem h) ht' hc.2)
  · rw [hS c]
    constructor
    · rintro (hc | hc)
      · exact ⟨t, List.mem_cons_self, hc⟩
      · obtain ⟨t', ht', hc'⟩ := (tiling_cover h) hc
        exact ⟨t', List.mem_cons_of_mem _ ht', hc'⟩
    · rintro ⟨t', ht', hc'⟩
      rcases List.mem_cons.mp ht' with rfl | ht'
      · exact Or.inl hc'
      · exact Or.inr ((tiling_mem h) ht' hc')

/-- Tilings of two disjoint sets combine to a tiling of their union. -/
theorem tiling_append {sizes : List (Nat × Nat)} {S₁ S₂ S : Cell → Prop}
    {p₁ p₂ : List (Nat × Nat × Cell)} (h₁ : IsRectTiling sizes S₁ p₁)
    (h₂ : IsRectTiling sizes S₂ p₂) (hdis : ∀ c, S₁ c → ¬ S₂ c)
    (hS : ∀ c, S c ↔ S₁ c ∨ S₂ c) : IsRectTiling sizes S (p₁ ++ p₂) := by
  refine ⟨fun t ht => ?_, ?_, fun c => ?_⟩
  · rcases List.mem_append.mp ht with ht | ht
    · exact h₁.1 t ht
    · exact h₂.1 t ht
  · refine List.pairwise_append.mpr ⟨h₁.2.1, h₂.2.1, fun t ht t' ht' c hc => ?_⟩
    exact hdis c ((tiling_mem h₁) ht hc.1) ((tiling_mem h₂) ht' hc.2)
  · rw [hS c]
    constructor
    · rintro (hc | hc)
      · obtain ⟨t, ht, hc'⟩ := (tiling_cover h₁) hc
        exact ⟨t, List.mem_append_left _ ht, hc'⟩
      · obtain ⟨t, ht, hc'⟩ := (tiling_cover h₂) hc
        exact ⟨t, List.mem_append_right _ ht, hc'⟩
    · rintro ⟨t, ht, hc'⟩
      rcases List.mem_append.mp ht with ht | ht
      · exact Or.inl ((tiling_mem h₁) ht hc')
      · exact Or.inr ((tiling_mem h₂) ht hc')

theorem Tileable.union {sizes : List (Nat × Nat)} {S₁ S₂ S : Cell → Prop}
    (h₁ : Tileable sizes S₁) (h₂ : Tileable sizes S₂) (hdis : ∀ c, S₁ c → ¬ S₂ c)
    (hS : ∀ c, S c ↔ S₁ c ∨ S₂ c) : Tileable sizes S := by
  obtain ⟨p₁, hp₁⟩ := h₁
  obtain ⟨p₂, hp₂⟩ := h₂
  exact ⟨p₁ ++ p₂, (tiling_append hp₁) hp₂ hdis hS⟩

/-- The tiles of a tiling that satisfy a condition tile the union of their cells. -/
theorem tiling_filter {sizes : List (Nat × Nat)} {S : Cell → Prop}
    {placed : List (Nat × Nat × Cell)} (h : IsRectTiling sizes S placed)
    (P : Nat × Nat × Cell → Bool) :
    IsRectTiling sizes (fun c => ∃ t, t ∈ placed ∧ P t = true ∧ Covers t c)
      (placed.filter P) := by
  refine ⟨fun t ht => h.1 t (List.mem_filter.mp ht).1, h.2.1.filter P, fun c => ?_⟩
  constructor
  · rintro ⟨t, ht, hP, hc⟩
    exact ⟨t, List.mem_filter.mpr ⟨ht, hP⟩, hc⟩
  · rintro ⟨t, ht, hc⟩
    exact ⟨t, (List.mem_filter.mp ht).1, (List.mem_filter.mp ht).2, hc⟩

/-- Removing the tiles of a tiling that satisfy a condition. If `T` is the union of the cells
of the tiles that satisfy the condition, the other tiles tile `S` minus `T`. -/
theorem tiling_diff {sizes : List (Nat × Nat)} {S T : Cell → Prop}
    {placed : List (Nat × Nat × Cell)} (h : IsRectTiling sizes S placed)
    (P : Nat × Nat × Cell → Bool)
    (hT : ∀ c, T c ↔ ∃ t, t ∈ placed ∧ P t = true ∧ Covers t c) :
    IsRectTiling sizes (fun c => S c ∧ ¬ T c) (placed.filter (fun t => !P t)) := by
  refine tiling_congr (tiling_filter h (fun t => !P t)) (fun c => ?_)
  constructor
  · rintro ⟨t, ht, hP, hc⟩
    refine ⟨(tiling_mem h) ht hc, fun hTc => ?_⟩
    obtain ⟨t', ht', hP', hc'⟩ := (hT c).mp hTc
    have := (tiling_eq_of_covers h) ht ht' hc hc'
    subst this
    simp [hP'] at hP
  · rintro ⟨hS, hTc⟩
    obtain ⟨t, ht, hc⟩ := (tiling_cover h) hS
    refine ⟨t, ht, ?_, hc⟩
    cases hPt : P t
    · rfl
    · exact absurd ((hT c).mpr ⟨t, ht, hPt, hc⟩) hTc

/-! ### The order of cells: lowest, then leftmost -/

/-- The cell `c` comes before the cell `d`: it is lower, or as low and further to the west. -/
def Before (c d : Cell) : Prop := c.2 < d.2 ∨ (c.2 = d.2 ∧ c.1 < d.1)

instance (c d : Cell) : Decidable (Before c d) := inferInstanceAs (Decidable (_ ∨ _))

/-- The first cell of the list `c :: l` in the order `Before`: the lowest cell, and among the
lowest cells the leftmost one. -/
def lowest (c : Cell) : List Cell → Cell
  | [] => c
  | d :: l => lowest (if Before d c then d else c) l

theorem lowest_mem (c : Cell) (l : List Cell) : lowest c l ∈ c :: l := by
  induction l generalizing c with
  | nil => exact List.mem_cons_self
  | cons d l ih =>
    unfold lowest
    by_cases h : Before d c
    · rw [ite_eq_left h]
      rcases List.mem_cons.mp (ih d) with e | e
      · rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)
    · rw [ite_eq_right h]
      rcases List.mem_cons.mp (ih c) with e | e
      · rw [e]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)

theorem not_before_lowest (c : Cell) (l : List Cell) :
    ∀ d, d ∈ c :: l → ¬ Before d (lowest c l) := by
  induction l generalizing c with
  | nil =>
    intro d hd
    rw [List.mem_singleton.mp hd]
    unfold lowest Before
    omega
  | cons e l ih =>
    intro d hd
    unfold lowest
    by_cases h : Before e c
    · rw [ite_eq_left h]
      rcases List.mem_cons.mp hd with rfl | hd
      · intro hb
        apply ih e e List.mem_cons_self
        unfold Before at hb h ⊢
        omega
      · exact ih e d hd
    · rw [ite_eq_right h]
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ih d d List.mem_cons_self
      · rcases List.mem_cons.mp hd with rfl | hd
        · intro hb
          apply ih c c List.mem_cons_self
          unfold Before at hb h ⊢
          omega
        · exact ih c d (List.mem_cons_of_mem _ hd)

/-! ### Finite sums -/

/-- The sum of `f` over a list. -/
def lsum {α : Type} (f : α → Nat) (l : List α) : Nat := (l.map f).sum

@[simp] theorem lsum_nil {α : Type} (f : α → Nat) : lsum f [] = 0 := rfl

@[simp] theorem lsum_cons {α : Type} (f : α → Nat) (a : α) (l : List α) :
    lsum f (a :: l) = f a + lsum f l := by
  unfold lsum
  simp

theorem lsum_append {α : Type} (f : α → Nat) (l₁ l₂ : List α) :
    lsum f (l₁ ++ l₂) = lsum f l₁ + lsum f l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp only [List.cons_append, lsum_cons, ih, Nat.add_assoc]

theorem lsum_congr {α : Type} {f g : α → Nat} (l : List α) (h : ∀ a, a ∈ l → f a = g a) :
    lsum f l = lsum g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [lsum_cons]
    rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem lsum_le {α : Type} {f g : α → Nat} (l : List α) (h : ∀ a, a ∈ l → f a ≤ g a) :
    lsum f l ≤ lsum g l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [lsum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    omega

/-- A sum decreases strictly if every term decreases and one term decreases strictly. -/
theorem lsum_lt {α : Type} {f g : α → Nat} (l : List α) (h : ∀ a, a ∈ l → f a ≤ g a)
    (a₀ : α) (ha₀ : a₀ ∈ l) (hlt : f a₀ < g a₀) : lsum f l < lsum g l := by
  induction l with
  | nil => simp at ha₀
  | cons a l ih =>
    simp only [lsum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := lsum_le l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rcases List.mem_cons.mp ha₀ with rfl | ha
    · omega
    · have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) ha
      omega

theorem lsum_perm {α : Type} (f : α → Nat) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    lsum f l₁ = lsum f l₂ :=
  (h.map f).sum_nat

/-- **Sums under a local change.** If `f` and `g` agree on the elements of `pts` that are not
in `as`, and `as` is a duplicate-free list of elements of the duplicate-free list `pts`, then
the sums over `pts` differ by the difference of the sums over `as`. -/
theorem lsum_local {α : Type} [DecidableEq α] (f g : α → Nat) {pts as : List α}
    (hpts : pts.Nodup) (has : as.Nodup) (hsub : ∀ a, a ∈ as → a ∈ pts)
    (hfg : ∀ a, a ∈ pts → a ∉ as → f a = g a) :
    lsum f pts + lsum g as = lsum g pts + lsum f as := by
  have hperm : pts.Perm (as ++ pts.filter (fun a => decide (a ∉ as))) := by
    apply (List.perm_ext_iff_of_nodup hpts ?_).mpr
    · intro a
      simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
      constructor
      · intro ha
        by_cases h : a ∈ as
        · exact Or.inl h
        · exact Or.inr ⟨ha, h⟩
      · rintro (h | ⟨h, _⟩)
        · exact hsub a h
        · exact h
    · refine List.nodup_append.mpr ⟨has, List.Pairwise.filter _ hpts, fun a ha b hb => ?_⟩
      intro e
      subst e
      simp only [List.mem_filter, decide_eq_true_eq] at hb
      exact hb.2 ha
  rw [lsum_perm f hperm, lsum_perm g hperm, lsum_append, lsum_append]
  have : lsum f (pts.filter (fun a => decide (a ∉ as))) =
      lsum g (pts.filter (fun a => decide (a ∉ as))) := by
    apply lsum_congr
    intro a ha
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    exact hfg a ha.1 ha.2
  omega

/-! ### Duplicate-free lists -/

/-- A duplicate-free list with the same elements. -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => if a ∈ l then dedup l else a :: dedup l

theorem mem_dedup {α : Type} [DecidableEq α] (l : List α) (a : α) : a ∈ dedup l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons b l ih =>
    unfold dedup
    by_cases h : b ∈ l
    · rw [ite_eq_left h, ih]
      constructor
      · exact List.mem_cons_of_mem _
      · intro ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact h
        · exact ha
    · rw [ite_eq_right h, List.mem_cons, ih, List.mem_cons]

theorem nodup_dedup {α : Type} [DecidableEq α] (l : List α) : (dedup l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons b l ih =>
    unfold dedup
    by_cases h : b ∈ l
    · rw [ite_eq_left h]; exact ih
    · rw [ite_eq_right h]
      refine List.nodup_cons.mpr ⟨fun hb => h ((mem_dedup l b).mp hb), ih⟩

end Tiling.Rect2
