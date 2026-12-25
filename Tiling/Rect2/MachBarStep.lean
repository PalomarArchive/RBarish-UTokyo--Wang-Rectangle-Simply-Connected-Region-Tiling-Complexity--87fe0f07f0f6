module

public import Tiling.Rect2.MachBarW4b
import Lean.Elab.Tactic.Omega

/-!
# A bar and a second rectangle: one round and the tilings

A round of the machine for the bar `m × 1` and the slab `r × s` removes from the set `D` the
cells `(x, y)` whose quadruple `(0, x, y, 0)` lies in the window `4` (`T4`), and it rejects if
`D` has no short row, has a cell, and has no selected tile inside the component of its least
cell (`RejectS`). The cells that the round keeps form the set `RestS`.

* With a short row, the round removes the row of the least short cell (`restS_short`); without
  one, it removes the selected tile (`restS_sel`).
* `tileable_of_restS`: if the round does not reject, a tiling of the rest gives a tiling of `D`.
* `restS_facts`: if the complement of `D` is connected, `D` has a tiling, and `L` bounds the
  length of every list of distinct points of `D`, then the round does not reject, the rest has
  a tiling, and the complement of the rest is connected.
* `exists_removed`: a round that does not reject removes a cell of a nonempty set.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-- The round rejects: no short row, a cell, and no selected tile inside the component of the
least cell. -/
def RejectS (m r s : Nat) (D : Cell → Prop) (L : Nat) : Prop :=
  ¬ HasShortS m r D ∧ (∃ c, D c) ∧ ¬ SelS m r s D L false 0 0

/-- The cells of `D` that a round keeps. -/
def RestS (m r s : Nat) (D : Cell → Prop) (L : Nat) (c : Cell) : Prop :=
  D c ∧ ¬ T4 m r s D L 0 c.1.toNat c.2.toNat 0

/-! ## Least short cells and rows -/

/-- A finite set with a short cell has a least short cell. -/
theorem exists_isLeastShort {m r : Nat} {D : Cell → Prop} (hfin : IsFinite D)
    (h : HasShortS m r D) : ∃ c, IsLeastShort m r D c := by
  obtain ⟨e, he, hse⟩ := h
  obtain ⟨cells, hcells⟩ := hfin
  obtain ⟨c, ⟨hc, hsc⟩, hmin⟩ := exists_isLeastCell (D := fun c => D c ∧ ShortCell m r D c)
    ⟨cells, fun c hc => hcells c hc.1⟩ (c := e) ⟨he, hse⟩
  exact ⟨c, hc, hsc, fun d hd hsd => hmin d ⟨hd, hsd⟩⟩

theorem IsLeastShort.unique {m r : Nat} {D : Cell → Prop} {c c' : Cell}
    (h : IsLeastShort m r D c) (h' : IsLeastShort m r D c') : c = c' := by
  have h1 := h.2.2 c' h'.1 h'.2.1
  have h2 := h'.2.2 c h.1 h.2.1
  unfold Before at h1 h2
  exact Prod.ext (by omega) (by omega)

/-- A row that starts at a given cell has one length. -/
theorem IsRow.length_eq {D : Cell → Prop} {x y : Int} {ℓ ℓ' : Nat} (h : IsRow D x y ℓ)
    (h' : IsRow D x y ℓ') : ℓ = ℓ' := by
  rcases Nat.lt_trichotomy ℓ ℓ' with hlt | heq | hgt
  · exact absurd (h'.1 ℓ hlt) h.2.2
  · exact heq
  · exact absurd (h.1 ℓ' hgt) h'.2.2

/-- The cells of a row, at natural coordinates. -/
theorem rowSet_natCast {x₀ y₀ : Int} {ℓ : Nat} {c : Cell} (hc : 1 ≤ c.1 ∧ 1 ≤ c.2) :
    rowSet x₀ y₀ ℓ (((c.1.toNat : Nat) : Int), ((c.2.toNat : Nat) : Int)) ↔ rowSet x₀ y₀ ℓ c := by
  unfold rowSet
  dsimp only
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]

/-- The cells of a placed rectangle, at natural coordinates. -/
theorem covers_natCast {Q : Nat × Nat × Cell} {c : Cell} (hc : 1 ≤ c.1 ∧ 1 ≤ c.2) :
    Covers Q (((c.1.toNat : Nat) : Int), ((c.2.toNat : Nat) : Int)) ↔ Covers Q c := by
  unfold Covers InRect
  dsimp only
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]

/-! ## The removed cells -/

/-- **With a short row, the round removes the row of the least short cell.** -/
theorem restS_short {m r s : Nat} {D : Cell → Prop} (hpos : PosCells D) {L : Nat} {c' : Cell}
    (hc' : IsLeastShort m r D c') {w : Nat} (hrow : IsRow D c'.1 c'.2 (w * m)) (c : Cell) :
    RestS m r s D L c ↔ D c ∧ ¬ rowSet c'.1 c'.2 (w * m) c := by
  have hsh : HasShortS m r D := ⟨c', hc'.1, hc'.2.1⟩
  have key : ∀ x y : Nat,
      RemShortS m r D x y ↔ rowSet c'.1 c'.2 (w * m) ((x : Int), (y : Int)) := by
    intro x y
    constructor
    · rintro ⟨_, c'', hc'', v, _, _, hrow', hset⟩
      obtain rfl := hc''.unique hc'
      rwa [hrow.length_eq hrow']
    · intro hset
      obtain ⟨w', hw1, hw, hrow'⟩ := hc'.row
      exact ⟨hsh, c', hc', w', hw, hw1, hrow', by rwa [← hrow.length_eq hrow']⟩
  unfold RestS T4
  constructor
  · rintro ⟨hD, hn⟩
    refine ⟨hD, fun hset => hn (Or.inl ⟨rfl, rfl, Or.inl ((key _ _).mpr ?_)⟩)⟩
    exact (rowSet_natCast (hpos c hD)).mpr hset
  · rintro ⟨hD, hn⟩
    refine ⟨hD, ?_⟩
    rintro (⟨_, _, h | ⟨h, _⟩⟩ | ⟨h, _⟩)
    · exact hn ((rowSet_natCast (hpos c hD)).mp ((key _ _).mp h))
    · exact h hsh
    · exact absurd h (by decide)

/-- The selected tile has positive sides. -/
theorem selQ_pos {m r s : Nat} (hm : 1 ≤ m) (hs : 1 ≤ s) (hr : 1 ≤ r) {D : Cell → Prop}
    {c₀ : Cell} {i : Nat} {Q : Nat × Nat × Cell} (hQ : selQ m r s D c₀ i = some Q) :
    1 ≤ Q.1 ∧ 1 ≤ Q.2.1 := by
  have hsz := selTile_size (m := m) (s := s) hQ
  simp only [barSizes, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hsz
  omega

/-- **Without a short row, the round removes the selected tile.** -/
theorem restS_sel {m r s : Nat} (hm : 1 ≤ m) (hs : 1 ≤ s) (hr : 1 ≤ r) {D : Cell → Prop}
    (hpos : PosCells D) {L : Nat} (hsh : ¬ HasShortS m r D) {c₀ : Cell}
    (hc₀ : IsLeastCell D c₀) {i : Nat} (hi : IsTop (blab m s (comp D c₀) c₀) L i)
    {Q : Nat × Nat × Cell} (hQ : selQ m r s D c₀ i = some Q)
    (hQC : ∀ c, Covers Q c → comp D c₀ c) (c : Cell) :
    RestS m r s D L c ↔ D c ∧ ¬ Covers Q c := by
  have hQ1 := selQ_pos hm hs hr hQ
  have hanc : 1 ≤ Q.2.2.1 ∧ 1 ≤ Q.2.2.2 :=
    hpos _ (comp_mem (hQC Q.2.2 (by unfold Covers InRect; omega)))
  have key : ∀ x y : Nat, SelS m r s D L true x y ↔ Covers Q ((x : Int), (y : Int)) := by
    intro x y
    constructor
    · rintro ⟨c₁, hc₁, i₁, hi₁, Q₁, hQ₁, _, hX⟩
      obtain rfl := hc₀.unique hc₁
      obtain rfl := hi.unique hi₁
      rw [hQ] at hQ₁
      obtain rfl := Option.some.inj hQ₁
      have := hX rfl
      unfold Covers InRect
      dsimp only
      omega
    · intro hcov
      refine ⟨c₀, hc₀, i, hi, Q, hQ, hQC, fun _ => ?_⟩
      unfold Covers InRect at hcov
      dsimp only at hcov
      omega
  unfold RestS T4
  constructor
  · rintro ⟨hD, hn⟩
    refine ⟨hD, fun hcov => hn (Or.inl ⟨rfl, rfl, Or.inr ⟨hsh, (key _ _).mpr ?_⟩⟩)⟩
    exact (covers_natCast (hpos c hD)).mpr hcov
  · rintro ⟨hD, hn⟩
    refine ⟨hD, ?_⟩
    rintro (⟨_, _, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨h, _⟩)
    · exact hsh h
    · exact hn ((covers_natCast (hpos c hD)).mp ((key _ _).mp h))
    · exact absurd h (by decide)

/-! ## The round and the tilings -/

/-- **Soundness of a round.** If the round does not reject, a tiling of the rest gives a tiling
of `D`. -/
theorem tileable_of_restS {m r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r)
    (hmr : Nat.Coprime m r) {D : Cell → Prop} (hfin : IsFinite D) (hpos : PosCells D) {L : Nat}
    (hrej : ¬ RejectS m r s D L) (h : Tileable (barSizes m r s) (RestS m r s D L)) :
    Tileable (barSizes m r s) D := by
  by_cases hsh : HasShortS m r D
  · obtain ⟨c', hc'⟩ := exists_isLeastShort hfin hsh
    obtain ⟨w, _, hw, hrow⟩ := hc'.row
    exact (tileable_short_row (by omega) hs hmr hw hrow).mpr
      (h.congr (restS_short hpos hc' hrow))
  · by_cases hne : ∃ c, D c
    · have hsel : SelS m r s D L false 0 0 :=
        Classical.byContradiction (fun hn => hrej ⟨hsh, hne, hn⟩)
      obtain ⟨c₀, hc₀, i, hi, Q, hQ, hQC, _⟩ := hsel
      have hR := restS_sel (L := L) (by omega) (by omega) hr hpos hsh hc₀ hi hQ hQC
      obtain ⟨placed, hp⟩ := h
      refine ⟨Q :: placed, tiling_cons hp (selTile_size (m := m) (s := s) hQ)
        (fun c hc hc' => ((hR c).mp hc').2 hc) (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)⟩
      · by_cases hq : Covers Q c
        · exact Or.inl hq
        · exact Or.inr ((hR c).mpr ⟨hc, hq⟩)
      · rcases hc with hc | hc
        · exact comp_mem (hQC c hc)
        · exact hc.1
    · exact tileable_of_empty _ _ (fun c hc => hne ⟨c, hc⟩)

/-- **Completeness of a round.** If the complement of `D` is connected, `D` has a tiling, and
`L` bounds the length of every list of distinct points of `D`, then the round does not reject,
the rest has a tiling, and the complement of the rest is connected. -/
theorem restS_facts {m r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r)
    (hmr : Nat.Coprime m r) {D : Cell → Prop} (hfin : IsFinite D) (hpos : PosCells D)
    (hcc : Connected (fun c => ¬ D c)) {L : Nat}
    (hN : ∀ γ : List Cell, γ.Nodup → (∀ p ∈ γ, IsPoint D p.1 p.2) → γ.length ≤ L)
    (htile : Tileable (barSizes m r s) D) :
    ¬ RejectS m r s D L ∧ Tileable (barSizes m r s) (RestS m r s D L) ∧
      Connected (fun c => ¬ RestS m r s D L c) := by
  by_cases hsh : HasShortS m r D
  · obtain ⟨c', hc'⟩ := exists_isLeastShort hfin hsh
    obtain ⟨w, hw1, hw, hrow⟩ := hc'.row
    have hR := restS_short (s := s) (L := L) hpos hc' hrow
    obtain ⟨ht, hconn⟩ := short_facts (by omega) hs hmr hcc hw1 hw hrow
    exact ⟨fun h => h.1 hsh, (ht.mp htile).congr (fun c => (hR c).symm),
      Topo.connected_congr (fun c => not_congr (hR c).symm) hconn⟩
  · by_cases hne : ∃ c, D c
    · obtain ⟨c, hc⟩ := hne
      obtain ⟨c₀, hc₀⟩ := exists_isLeastCell hfin hc
      obtain ⟨i, hi⟩ := exists_isTop (blab m s (comp D c₀) c₀) L
      have hno : ∀ c, D c → ¬ ShortCell m r D c := fun c hc hsc => hsh ⟨c, hc, hsc⟩
      obtain ⟨Q, hQ, hQC, ht, hconn⟩ := sel_facts hm hs hr hmr hfin hcc hc₀ hno hN hi
        (inNEB (comp D c₀) (bwalk (comp D c₀) c₀ i)) (inNEB_iff _ _) htile
      have hQ' : selQ m r s D c₀ i = some Q := hQ
      have hR := restS_sel (L := L) (by omega) (by omega) hr hpos hsh hc₀ hi hQ' hQC
      exact ⟨fun h => h.2.2 ⟨c₀, hc₀, i, hi, Q, hQ', hQC, fun h' => by cases h'⟩,
        ht.congr (fun c => (hR c).symm),
        Topo.connected_congr (fun c => not_congr (hR c).symm) hconn⟩
    · have hR : ∀ c, RestS m r s D L c ↔ D c :=
        fun c => ⟨fun h => h.1, fun h => absurd ⟨c, h⟩ hne⟩
      exact ⟨fun h => hne h.2.1, tileable_of_empty _ _ (fun c h => hne ⟨c, h.1⟩),
        Topo.connected_congr (fun c => not_congr (hR c).symm) hcc⟩

/-- **Progress of a round.** A round that does not reject removes a cell of a nonempty set. -/
theorem exists_removed {m r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r)
    {D : Cell → Prop} (hfin : IsFinite D) (hpos : PosCells D) {L : Nat}
    (hrej : ¬ RejectS m r s D L) (hne : ∃ c, D c) : ∃ c, D c ∧ ¬ RestS m r s D L c := by
  by_cases hsh : HasShortS m r D
  · obtain ⟨c', hc'⟩ := exists_isLeastShort hfin hsh
    obtain ⟨w, hw1, _, hrow⟩ := hc'.row
    refine ⟨c', hc'.1, fun h => ((restS_short hpos hc' hrow c').mp h).2 ?_⟩
    have : 1 ≤ w * m := Nat.mul_pos (by omega) (by omega)
    unfold rowSet
    omega
  · have hsel : SelS m r s D L false 0 0 :=
      Classical.byContradiction (fun hn => hrej ⟨hsh, hne, hn⟩)
    obtain ⟨c₀, hc₀, i, hi, Q, hQ, hQC, _⟩ := hsel
    have hR := restS_sel (L := L) (by omega) (by omega) hr hpos hsh hc₀ hi hQ hQC
    have hQ1 := selQ_pos (by omega) (by omega) hr hQ
    have hcov : Covers Q Q.2.2 := by unfold Covers InRect; omega
    exact ⟨Q.2.2, comp_mem (hQC _ hcov), fun h => ((hR _).mp h).2 hcov⟩

end Tiling.Rect2
