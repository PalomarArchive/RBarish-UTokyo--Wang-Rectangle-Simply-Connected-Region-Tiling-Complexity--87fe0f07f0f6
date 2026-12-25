module

public import Tiling.Wang4.MsgInv
import Lean.Elab.Tactic.Omega

/-!
# Messages of special-column words: scans and the words on the common edges

The common edges of a row with the rows on its side `v` (north or south) form maximal
intervals of columns (`IsIface`): the columns `[s, e]` of the row whose neighbors on the side
`v` belong to the set. Every such interval is the set of common edges with one neighboring
row.

* **The steps of a scan determine the word** on an interval of common edges: it is a
  special-column word `gw γ k`, and the flag at a column `x` of the interval tells whether
  `k < x` (`shape_of_steps`). If the requirements of the steps hold, the neighboring row sends
  this word: the fact `key` of the special column or the fact `zero` of the last column holds
  (`acc_of_steps`, the predicate `Acc`).
* Consequently a scan of a row is a row of tiles (`rowOK_of_rowScan`), every interval of common
  edges without the unchecked requirement is accepted (`acc_of_rowScan`), and on the interval
  of the unchecked requirement the word is the word of the message (`keyWord_of_rowScan`,
  `zeroWord_of_rowScan`).
* **Conversely**, a row of tiles whose words on all intervals of common edges are
  special-column words, sent by the neighboring rows except possibly at the unchecked column,
  has a scan, with the horizontal colors of the tiles and canonical flags (`rowScan_of_rowOK`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo

/-- **An interval of common edges**: the columns `[s, e]` of the line `y` form a maximal
interval of cells of the set whose neighbors on the side `v` belong to the set. -/
def IsIface (S : Cell → Prop) (v : Side) (y s e : Int) : Prop :=
  s ≤ e ∧ (∀ x, s ≤ x → x ≤ e → S (x, y) ∧ S (neighbor (x, y) v)) ∧ IStart S v (s, y) ∧
    IEnd S v (e, y)

/-- **An accepted word**: the row of tiles `ρ` shows on the side `v` of the columns `[s, e]` of
the line `y` a special-column word whose message the neighboring row sends, or the word of
zeros, whose message the neighboring row sends. -/
def Acc (T : List WangTile) (γ : Nat) (S : Cell → Prop) (frame : Cell → Side → Nat) (v : Side)
    (y s e : Int) (ρ : Int → WangTile) : Prop :=
  (∃ k, s ≤ k ∧ k ≤ e ∧ (∀ x, s ≤ x → x ≤ e → (ρ x).color v = gw γ k x) ∧
    Holds T γ S frame (.key v.opposite (neighbor (k, y) v))) ∨
  ((∀ x, s ≤ x → x ≤ e → (ρ x).color v = 0) ∧
    Holds T γ S frame (.zero v.opposite (neighbor (e, y) v)))

section Shape

variable {T : List WangTile} {γ : Nat} {S : Cell → Prop} {frame : Cell → Side → Nat}

theorem iface_not_end {v : Side} {y s e x : Int} (hI : IsIface S v y s e) (hx0 : s ≤ x)
    (hx : x < e) : ¬ IEnd S v (x, y) := by
  rintro (h | h)
  · exact h (hI.2.1 (x + 1) (by omega) (by omega)).1
  · exact h (hI.2.1 (x + 1) (by omega) (by omega)).2

theorem iface_not_start {v : Side} {y s e x : Int} (hI : IsIface S v y s e) (hx : s < x)
    (hx1 : x ≤ e) : ¬ IStart S v (x, y) := by
  rintro (h | h)
  · exact h (hI.2.1 (x - 1) (by omega) (by omega)).1
  · exact h (hI.2.1 (x - 1) (by omega) (by omega)).2

/-- **The steps of a scan on an interval of common edges determine a special-column word**,
and the flags tell whether the special column has been passed. -/
theorem shape_of_steps {v : Side} {y s e : Int} {ρ : Int → WangTile} {fl : Side → Int → Bool}
    (hI : IsIface S v y s e)
    (hst : ∀ x, s ≤ x → x ≤ e → ∃ req, StepCore γ S frame v (x, y) (fl v x) ((ρ x).color v)
      (fl v (x + 1)) req) :
    ∃ k, s ≤ k ∧ k ≤ e + 1 ∧ ∀ x, s ≤ x → x ≤ e →
      (ρ x).color v = gw γ k x ∧ (fl v x = true ↔ k < x) := by
  have hse := hI.1
  have key : ∀ n : Nat, s + n ≤ e →
      (∀ z, s ≤ z → z ≤ s + n → fl v z = false ∧ (z < s + n → (ρ z).color v = 0)) ∨
      (∃ k, s ≤ k ∧ k < s + n ∧ ∀ z, s ≤ z → z ≤ s + n →
        (z < s + n → (ρ z).color v = gw γ k z) ∧ (fl v z = true ↔ k < z)) := by
    intro n
    induction n with
    | zero =>
      intro _
      left
      intro z hz1 hz2
      have hz : z = s := by omega
      subst hz
      refine ⟨?_, fun h => by omega⟩
      obtain ⟨req, hstep⟩ := hst z (Int.le_refl _) hse
      rcases hstep with ⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, -, h3, -⟩
      · exact absurd (hI.2.1 z (Int.le_refl _) hse).2 h1
      · exact h2
      · exact h2
      · exact h2
      · exact absurd hI.2.2.1 h3
    | succ n ih =>
      intro hn
      have hne : ¬ IEnd S v (s + n, y) := iface_not_end hI (by omega) (by omega)
      have hnb : S (neighbor (s + n, y) v) := (hI.2.1 _ (by omega) (by omega)).2
      obtain ⟨req, hstep⟩ := hst (s + n) (by omega) (by omega)
      rcases ih (by omega) with hA | ⟨k, hk1, hk2, hB⟩
      · have hf := (hA (s + n) (by omega) (Int.le_refl _)).1
        rcases hstep with ⟨h1, -⟩ | ⟨-, -, hb, -, hf', -⟩ | ⟨-, -, -, h3, -⟩ |
          ⟨-, -, hb, hf', -⟩ | ⟨-, h2, -⟩
        · exact absurd hnb h1
        · left
          intro z hz1 hz2
          by_cases hz : z ≤ s + n
          · obtain ⟨a1, a2⟩ := hA z hz1 hz
            refine ⟨a1, fun _ => ?_⟩
            rcases Int.lt_or_eq_of_le hz with h | h
            · exact a2 h
            · rw [h]; exact hb
          · have : z = s + n + 1 := by omega
            subst this
            exact ⟨hf', fun h => by omega⟩
        · exact absurd h3 hne
        · right
          refine ⟨s + n, by omega, by omega, fun z hz1 hz2 => ?_⟩
          by_cases hz : z ≤ s + n
          · obtain ⟨a1, a2⟩ := hA z hz1 hz
            refine ⟨fun _ => ?_, ?_⟩
            · rcases Int.lt_or_eq_of_le hz with h | h
              · rw [gw_lt h]; exact a2 h
              · rw [h, gw_self]; exact hb
            · rw [a1]
              constructor
              · intro h; cases h
              · intro h; omega
          · have : z = s + n + 1 := by omega
            subst this
            exact ⟨fun h => by omega, ⟨fun _ => by omega, fun _ => hf'.mpr hne⟩⟩
        · rw [hf] at h2; cases h2
      · have hf : fl v (s + n) = true := ((hB (s + n) (by omega) (Int.le_refl _)).2).mpr hk2
        rcases hstep with ⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, -, -, hb, hf', -⟩
        · exact absurd hnb h1
        · rw [hf] at h2; cases h2
        · rw [hf] at h2; cases h2
        · rw [hf] at h2; cases h2
        · right
          refine ⟨k, hk1, by omega, fun z hz1 hz2 => ?_⟩
          by_cases hz : z ≤ s + n
          · obtain ⟨a1, a2⟩ := hB z hz1 hz
            refine ⟨fun _ => ?_, a2⟩
            rcases Int.lt_or_eq_of_le hz with h | h
            · exact a1 h
            · rw [h, gw_gt hk2]; exact hb
          · have : z = s + n + 1 := by omega
            subst this
            exact ⟨fun h => by omega, ⟨fun _ => by omega, fun _ => hf'.mpr hne⟩⟩
  have hfin := key (e - s).toNat (by omega)
  have he' : s + (((e - s).toNat : Nat) : Int) = e := by omega
  rw [he'] at hfin
  have hnb : S (neighbor (e, y) v) := (hI.2.1 e hse (Int.le_refl _)).2
  obtain ⟨req, hstep⟩ := hst e hse (Int.le_refl _)
  rcases hfin with hA | ⟨k, hk1, hk2, hB⟩
  · have hf := (hA e hse (Int.le_refl _)).1
    rcases hstep with ⟨h1, -⟩ | ⟨-, -, -, h2, -⟩ | ⟨-, -, hb, -⟩ | ⟨-, -, hb, -⟩ | ⟨-, h2, -⟩
    · exact absurd hnb h1
    · exact absurd hI.2.2.2 h2
    · refine ⟨e + 1, by omega, Int.le_refl _, fun z hz1 hz2 => ⟨?_, ?_⟩⟩
      · rw [gw_lt (by omega)]
        rcases Int.lt_or_eq_of_le hz2 with h | h
        · exact (hA z hz1 hz2).2 h
        · rw [h]; exact hb
      · rw [(hA z hz1 hz2).1]
        constructor
        · intro h; cases h
        · intro h; omega
    · refine ⟨e, hse, by omega, fun z hz1 hz2 => ⟨?_, ?_⟩⟩
      · rcases Int.lt_or_eq_of_le hz2 with h | h
        · rw [gw_lt h]; exact (hA z hz1 hz2).2 h
        · rw [h, gw_self]; exact hb
      · rw [(hA z hz1 hz2).1]
        constructor
        · intro h; cases h
        · intro h; omega
    · rw [hf] at h2; cases h2
  · have hf : fl v e = true := ((hB e hse (Int.le_refl _)).2).mpr hk2
    rcases hstep with ⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, -, -, hb, -⟩
    · exact absurd hnb h1
    · rw [hf] at h2; cases h2
    · rw [hf] at h2; cases h2
    · rw [hf] at h2; cases h2
    · refine ⟨k, hk1, by omega, fun z hz1 hz2 => ⟨?_, (hB z hz1 hz2).2⟩⟩
      rcases Int.lt_or_eq_of_le hz2 with h | h
      · exact (hB z hz1 hz2).1 h
      · rw [h, gw_gt hk2]; exact hb

/-- **Steps whose requirements hold give an accepted word.** -/
theorem acc_of_steps {v : Side} {y s e : Int} {ρ : Int → WangTile} {fl : Side → Int → Bool}
    (hI : IsIface S v y s e)
    (hst : ∀ x, s ≤ x → x ≤ e → ∃ req, StepCore γ S frame v (x, y) (fl v x) ((ρ x).color v)
      (fl v (x + 1)) req ∧ ∀ d, req = some d → Holds T γ S frame d) :
    Acc T γ S frame v y s e ρ := by
  obtain ⟨k, hk1, hk2, hk⟩ := shape_of_steps hI (fun x h1 h2 =>
    let ⟨req, h, _⟩ := hst x h1 h2; ⟨req, h⟩)
  rcases Int.lt_or_eq_of_le hk2 with hlt | heq
  · left
    refine ⟨k, hk1, by omega, fun x h1 h2 => (hk x h1 h2).1, ?_⟩
    obtain ⟨req, hstep, hq⟩ := hst k hk1 (by omega)
    have hf : fl v k = false := by
      cases h : fl v k
      · rfl
      · have := ((hk k hk1 (by omega)).2).mp h; omega
    rw [hf, (hk k hk1 (by omega)).1, gw_self] at hstep
    exact hq _ (stepCore_special hstep (hI.2.1 k hk1 (by omega)).2).2
  · right
    subst heq
    refine ⟨fun x h1 h2 => by rw [(hk x h1 h2).1, gw_lt (by omega)], ?_⟩
    obtain ⟨req, hstep, hq⟩ := hst e hI.1 (Int.le_refl _)
    have hf : fl v e = false := by
      cases h : fl v e
      · rfl
      · have := ((hk e hI.1 (Int.le_refl _)).2).mp h; omega
    rw [hf, (hk e hI.1 (Int.le_refl _)).1, gw_lt (by omega)] at hstep
    exact hq _ (stepCore_zero_end hstep (hI.2.1 e hI.1 (Int.le_refl _)).2 hI.2.2.2).2

/-! ## What a scan of a row shows -/

variable {r : Row} {ex : Option (Side × Int)} {ρ : Int → WangTile} {hc : Int → Nat}
  {fl : Side → Int → Bool}

/-- **A scan is a row of tiles.** -/
theorem rowOK_of_rowScan (h : RowScan T γ S frame r ex ρ hc fl) : RowOK T S frame r ρ := by
  obtain ⟨hw, he, -, -, hcol⟩ := h
  intro x h1 h2
  obtain ⟨ht, hwest, heast, hsides⟩ := hcol x h1 h2
  refine ⟨ht, fun hx => ?_, fun hx => ?_, fun hx => ?_, fun v hv hn => ?_⟩
  · rw [heast, (hcol (x + 1) (by omega) (by omega)).2.1]
  · subst hx; rw [hwest, hw]
  · subst hx; rw [heast, he]
  · obtain ⟨req, hstep, -⟩ := hsides v hv
    rcases hstep with ⟨-, -, hb, -⟩ | ⟨h3, -⟩ | ⟨h3, -⟩ | ⟨h3, -⟩ | ⟨h3, -⟩
    · exact hb
    · exact absurd h3 hn
    · exact absurd h3 hn
    · exact absurd h3 hn
    · exact absurd h3 hn

/-- **The words of a scan are accepted** on every interval of common edges that does not
contain the unchecked requirement. -/
theorem acc_of_rowScan (h : RowScan T γ S frame r ex ρ hc fl) {v : Side} (hv : IsVert v)
    {s e : Int} (hI : IsIface S v r.y s e) (hs : r.x0 ≤ s) (he : e ≤ r.x1)
    (hex : ∀ x, s ≤ x → x ≤ e → ex ≠ some (v, x)) : Acc T γ S frame v r.y s e ρ :=
  acc_of_steps hI fun x h1 h2 => by
    obtain ⟨req, hstep, hq⟩ := (h.2.2.2.2 x (by omega) (by omega)).2.2.2 v hv
    exact ⟨req, hstep, hq.resolve_left (hex x h1 h2)⟩

/-- On the interval of the unchecked requirement of a message with a special column, the scan
shows the word with this special column. -/
theorem keyWord_of_rowScan {v : Side} {k : Int} (h : RowScan T γ S frame r (some (v, k)) ρ hc fl)
    (hv : IsVert v) {s e : Int} (hI : IsIface S v r.y s e) (hs : r.x0 ≤ s) (he : e ≤ r.x1)
    (hk1 : s ≤ k) (hk2 : k ≤ e) (hf : fl v k = false) (h1 : (ρ k).color v = 1) :
    ∀ x, s ≤ x → x ≤ e → (ρ x).color v = gw γ k x := by
  obtain ⟨k', hk1', hk2', hk'⟩ := shape_of_steps hI fun x h1 h2 => by
    obtain ⟨req, hstep, -⟩ := (h.2.2.2.2 x (by omega) (by omega)).2.2.2 v hv
    exact ⟨req, hstep⟩
  have hle : k ≤ k' := by
    apply Classical.byContradiction
    intro hlt
    rw [((hk' k hk1 hk2).2).mpr (by omega)] at hf
    cases hf
  have hge : k' ≤ k := by
    apply Classical.byContradiction
    intro hlt
    rw [(hk' k hk1 hk2).1, gw_lt (by omega)] at h1
    cases h1
  have e : k' = k := by omega
  subst e
  exact fun x h1 h2 => (hk' x h1 h2).1

/-- On the interval of the unchecked requirement of a message of zeros, the scan shows the
word of zeros. -/
theorem zeroWord_of_rowScan {v : Side} {e : Int} (h : RowScan T γ S frame r (some (v, e)) ρ hc fl)
    (hv : IsVert v) {s : Int} (hI : IsIface S v r.y s e) (hs : r.x0 ≤ s) (he : e ≤ r.x1)
    (hf : fl v e = false) (h0 : (ρ e).color v = 0) :
    ∀ x, s ≤ x → x ≤ e → (ρ x).color v = 0 := by
  obtain ⟨k', hk1', hk2', hk'⟩ := shape_of_steps hI fun x h1 h2 => by
    obtain ⟨req, hstep, -⟩ := (h.2.2.2.2 x (by omega) (by omega)).2.2.2 v hv
    exact ⟨req, hstep⟩
  have hle : e ≤ k' := by
    apply Classical.byContradiction
    intro hlt
    rw [((hk' e hI.1 (Int.le_refl _)).2).mpr (by omega)] at hf
    cases hf
  have hne : k' ≠ e := by
    intro heq
    rw [(hk' e hI.1 (Int.le_refl _)).1, heq, gw_self] at h0
    cases h0
  intro x h1 h2
  rw [(hk' x h1 h2).1, gw_lt (by omega)]

end Shape

/-! ## Canonical scans of rows of tiles -/

/-- The canonical flag of a row of tiles: some earlier column of the same interval of common
edges on the side `w` shows the color `1`. -/
noncomputable def canonFlag (S : Cell → Prop) (ρ : Int → WangTile) (y : Int) (w : Side) (x : Int) : Bool :=
  @decide (∃ z, z < x ∧ (∀ u, z ≤ u → u ≤ x → S (u, y) ∧ S (neighbor (u, y) w)) ∧
    (ρ z).color w = 1) (Classical.propDecidable _)

/-- The canonical horizontal colors of a row of tiles: the color of the frame at the west end
of the row, and the east color of the previous tile elsewhere. -/
def canonHc (frame : Cell → Side → Nat) (r : Row) (ρ : Int → WangTile) (x : Int) : Nat :=
  if x = r.x0 then frame (r.x0, r.y) .west else (ρ (x - 1)).east

section Canon

variable {T : List WangTile} {γ : Nat} {S : Cell → Prop} {frame : Cell → Side → Nat}

theorem canonFlag_iff {ρ : Int → WangTile} {y : Int} {w : Side} {x : Int} :
    canonFlag S ρ y w x = true ↔ ∃ z, z < x ∧
      (∀ u, z ≤ u → u ≤ x → S (u, y) ∧ S (neighbor (u, y) w)) ∧ (ρ z).color w = 1 := by
  unfold canonFlag
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- A canonical flag `true` lies inside an interval of common edges, after its first column. -/
theorem canonFlag_cells {ρ : Int → WangTile} {y : Int} {w : Side} {x : Int}
    (h : canonFlag S ρ y w x = true) :
    S (x, y) ∧ S (neighbor (x, y) w) ∧ S (x - 1, y) ∧ S (neighbor (x - 1, y) w) := by
  obtain ⟨z, hz, hall, -⟩ := canonFlag_iff.mp h
  exact ⟨(hall x (by omega) (Int.le_refl _)).1, (hall x (by omega) (Int.le_refl _)).2,
    (hall (x - 1) (by omega) (by omega)).1, (hall (x - 1) (by omega) (by omega)).2⟩

theorem canonFlag_false_of {ρ : Int → WangTile} {y : Int} {w : Side} {x : Int}
    (h : ¬ (S (x, y) ∧ S (neighbor (x, y) w) ∧ S (x - 1, y) ∧ S (neighbor (x - 1, y) w))) :
    canonFlag S ρ y w x = false := by
  cases hc : canonFlag S ρ y w x
  · rfl
  · exact absurd (canonFlag_cells hc) h

/-- **The canonical flags on an interval of common edges** with a special-column word. -/
theorem canonFlag_iface {ρ : Int → WangTile} {w : Side} {y s e k : Int}
    (hI : IsIface S w y s e) (hk1 : s ≤ k) (hk2 : k ≤ e + 1)
    (hword : ∀ x, s ≤ x → x ≤ e → (ρ x).color w = gw γ k x) {x : Int} (hx1 : s ≤ x)
    (hx2 : x ≤ e) : canonFlag S ρ y w x = true ↔ k < x := by
  rw [canonFlag_iff]
  constructor
  · rintro ⟨z, hz, hall, h1⟩
    have hzs : s ≤ z := by
      apply Classical.byContradiction
      intro hlt
      have := hall (s - 1) (by omega) (by omega)
      rcases hI.2.2.1 with h | h
      · exact h this.1
      · exact h this.2
    rw [hword z hzs (by omega)] at h1
    have : k ≤ z := by
      apply Classical.byContradiction
      intro hlt
      rw [gw_lt (by omega)] at h1
      cases h1
    omega
  · intro hkx
    refine ⟨k, hkx, fun u h1 h2 => hI.2.1 u (by omega) (by omega), ?_⟩
    rw [hword k hk1 (by omega), gw_self]

/-- **One step of the canonical scan on an interval of common edges** with a special-column
word: the requirement of the step is the fact `key` of the special column, the fact `zero` of
the last column, or nothing. -/
theorem steps_of_word {ρ : Int → WangTile} {w : Side} {y s e k : Int}
    {P : Int → Option MDesc → Prop} (hI : IsIface S w y s e) (hk1 : s ≤ k) (hk2 : k ≤ e + 1)
    (hword : ∀ x, s ≤ x → x ≤ e → (ρ x).color w = gw γ k x)
    (hK : k ≤ e → P k (some (.key w.opposite (neighbor (k, y) w))))
    (hZ : k = e + 1 → P e (some (.zero w.opposite (neighbor (e, y) w))))
    (hN : ∀ x, P x none) {x : Int} (hx1 : s ≤ x) (hx2 : x ≤ e) :
    ∃ req, StepCore γ S frame w (x, y) (canonFlag S ρ y w x) ((ρ x).color w)
      (canonFlag S ρ y w (x + 1)) req ∧ P x req := by
  have hnb : S (neighbor (x, y) w) := (hI.2.1 x hx1 hx2).2
  have hf : canonFlag S ρ y w x = true ↔ k < x := canonFlag_iface hI hk1 hk2 hword hx1 hx2
  -- the next flag
  have hf' : canonFlag S ρ y w (x + 1) = true ↔ (k ≤ x ∧ ¬ IEnd S w (x, y)) := by
    by_cases hxe : x < e
    · rw [canonFlag_iface hI hk1 hk2 hword (by omega) (by omega)]
      have := iface_not_end hI hx1 hxe
      constructor
      · intro h; exact ⟨by omega, this⟩
      · intro h; omega
    · have hxe' : x = e := by omega
      subst hxe'
      have hfalse : canonFlag S ρ y w (x + 1) = false := by
        apply canonFlag_false_of
        rintro ⟨h1, h2, -, -⟩
        rcases hI.2.2.2 with h | h
        · exact h h1
        · exact h h2
      rw [hfalse]
      constructor
      · intro h; cases h
      · rintro ⟨-, h⟩; exact absurd hI.2.2.2 h
  rcases Int.lt_trichotomy x k with hxk | hxk | hxk
  · have hb : (ρ x).color w = 0 := by rw [hword x hx1 hx2, gw_lt hxk]
    have f0 : canonFlag S ρ y w x = false := by
      cases h : canonFlag S ρ y w x
      · rfl
      · have := hf.mp h; omega
    have f1 : canonFlag S ρ y w (x + 1) = false := by
      cases h : canonFlag S ρ y w (x + 1)
      · rfl
      · have := (hf'.mp h).1; omega
    by_cases hend : IEnd S w (x, y)
    · have hxe : x = e := by
        apply Classical.byContradiction
        intro hne
        exact iface_not_end hI hx1 (by omega) hend
      have hke : k = e + 1 := by omega
      refine ⟨_, Or.inr (Or.inr (Or.inl ⟨hnb, f0, hb, hend, f1, rfl⟩)), ?_⟩
      have := hZ hke
      rw [← hxe] at this
      exact this
    · exact ⟨none, Or.inr (Or.inl ⟨hnb, f0, hb, hend, f1, rfl⟩), hN x⟩
  · subst hxk
    have hb : (ρ x).color w = 1 := by rw [hword x hx1 hx2, gw_self]
    have f0 : canonFlag S ρ y w x = false := by
      cases h : canonFlag S ρ y w x
      · rfl
      · have := hf.mp h; omega
    refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inl ⟨hnb, f0, hb, ?_, rfl⟩))), hK hx2⟩
    rw [hf']
    exact ⟨fun h => h.2, fun h => ⟨Int.le_refl _, h⟩⟩
  · have hb : (ρ x).color w = γ := by rw [hword x hx1 hx2, gw_gt hxk]
    have f0 : canonFlag S ρ y w x = true := hf.mpr hxk
    refine ⟨none, Or.inr (Or.inr (Or.inr (Or.inr ⟨hnb, f0, iface_not_start hI (by omega) hx2,
      hb, ?_, rfl⟩))), hN x⟩
    rw [hf']
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-- **Every column with a neighbor on the side `w` lies in an interval of common edges.** -/
theorem exists_iface {r : Row} (hr : IsRowOf S r) {w : Side} {x : Int} (h1 : r.x0 ≤ x)
    (h2 : x ≤ r.x1) (hn : S (neighbor (x, r.y) w)) :
    ∃ s e, IsIface S w r.y s e ∧ r.x0 ≤ s ∧ s ≤ x ∧ x ≤ e ∧ e ≤ r.x1 := by
  have hP : ∀ z : Int, (r.x0 ≤ z ∧ z ≤ r.x1 ∧ S (neighbor (z, r.y) w)) → S (z, r.y) ∧
      S (neighbor (z, r.y) w) := fun z hz => ⟨hr.mem' rfl hz.1 hz.2.1, hz.2.2⟩
  -- extend to the west
  obtain ⟨a, ha, ha'⟩ := exists_last
    (fun i => ∀ j : Nat, j ≤ i → r.x0 ≤ x - j ∧ x - j ≤ r.x1 ∧ S (neighbor (x - j, r.y) w))
    (fun j hj => by
      have : j = 0 := by omega
      subst this
      have e : x - ((0 : Nat) : Int) = x := by omega
      rw [e]
      exact ⟨h1, h2, hn⟩)
    (x - r.x0 + 1).toNat (fun h => by have := (h (x - r.x0 + 1).toNat (Nat.le_refl _)).1; omega)
  -- extend to the east
  obtain ⟨b, hb, hb'⟩ := exists_last
    (fun i => ∀ j : Nat, j ≤ i → r.x0 ≤ x + j ∧ x + j ≤ r.x1 ∧ S (neighbor (x + j, r.y) w))
    (fun j hj => by
      have : j = 0 := by omega
      subst this
      have e : x + ((0 : Nat) : Int) = x := by omega
      rw [e]
      exact ⟨h1, h2, hn⟩)
    (r.x1 - x + 1).toNat (fun h => by have := (h (r.x1 - x + 1).toNat (Nat.le_refl _)).2.1; omega)
  have hW : ∀ z, x - a ≤ z → z ≤ x → r.x0 ≤ z ∧ z ≤ r.x1 ∧ S (neighbor (z, r.y) w) := by
    intro z hz1 hz2
    have := ha (x - z).toNat (by omega)
    have e : x - (((x - z).toNat : Nat) : Int) = z := by omega
    rw [e] at this
    exact this
  have hE : ∀ z, x ≤ z → z ≤ x + b → r.x0 ≤ z ∧ z ≤ r.x1 ∧ S (neighbor (z, r.y) w) := by
    intro z hz1 hz2
    have := hb (z - x).toNat (by omega)
    have e : x + (((z - x).toNat : Nat) : Int) = z := by omega
    rw [e] at this
    exact this
  have hW1 : ¬ (r.x0 ≤ x - a - 1 ∧ x - a - 1 ≤ r.x1 ∧ S (neighbor (x - a - 1, r.y) w)) := by
    intro hc
    apply ha'
    intro j hj
    by_cases hja : j ≤ a
    · exact ha j hja
    · have : j = a + 1 := by omega
      subst this
      have e : x - ((a + 1 : Nat) : Int) = x - a - 1 := by omega
      rw [e]
      exact hc
  have hE1 : ¬ (r.x0 ≤ x + b + 1 ∧ x + b + 1 ≤ r.x1 ∧ S (neighbor (x + b + 1, r.y) w)) := by
    intro hc
    apply hb'
    intro j hj
    by_cases hjb : j ≤ b
    · exact hb j hjb
    · have : j = b + 1 := by omega
      subst this
      have e : x + ((b + 1 : Nat) : Int) = x + b + 1 := by omega
      rw [e]
      exact hc
  have hs0 := (hW (x - a) (Int.le_refl _) (by omega)).1
  have he1 := (hE (x + b) (by omega) (Int.le_refl _)).2.1
  refine ⟨x - a, x + b, ⟨by omega, fun z hz1 hz2 => ?_, ?_, ?_⟩, hs0, by omega, by omega, he1⟩
  · by_cases hz : z ≤ x
    · exact hP z (hW z hz1 hz)
    · exact hP z (hE z (by omega) hz2)
  · -- the start
    by_cases hlt : x - a - 1 < r.x0
    · left
      exact hr.not_mem_left (c := neighbor (x - a, r.y) .west) rfl
        (by show x - a - 1 = r.x0 - 1; omega)
    · right
      intro hc
      exact hW1 ⟨by omega, by omega, hc⟩
  · -- the end
    by_cases hlt : r.x1 < x + b + 1
    · left
      exact hr.not_mem_right (c := neighbor (x + b, r.y) .east) rfl
        (by show x + b + 1 = r.x1 + 1; omega)
    · right
      intro hc
      exact hE1 ⟨by omega, by omega, hc⟩

/-- **The canonical scan of a row of tiles.** A row of tiles whose word on every interval of
common edges is a special-column word, whose requirement holds or is the unchecked
requirement, has a scan with the canonical horizontal colors and flags. -/
theorem rowScan_of_rowOK {r : Row} (hr : IsRowOf S r) {ex : Option (Side × Int)}
    {ρ : Int → WangTile} (hok : RowOK T S frame r ρ)
    (hword : ∀ w s e, IsVert w → IsIface S w r.y s e → r.x0 ≤ s → e ≤ r.x1 →
      ∃ k, s ≤ k ∧ k ≤ e + 1 ∧ (∀ x, s ≤ x → x ≤ e → (ρ x).color w = gw γ k x) ∧
        (k ≤ e → (ex = some (w, k) ∨
          Holds T γ S frame (.key w.opposite (neighbor (k, r.y) w)))) ∧
        (k = e + 1 → (ex = some (w, e) ∨
          Holds T γ S frame (.zero w.opposite (neighbor (e, r.y) w))))) :
    RowScan T γ S frame r ex ρ (canonHc frame r ρ) (fun w x => canonFlag S ρ r.y w x) := by
  have hx01 := hr.1
  refine ⟨?_, ?_, fun w _ => ?_, fun w _ => ?_, fun x h1 h2 => ?_⟩
  · unfold canonHc
    rw [ite_eq_left rfl]
  · unfold canonHc
    rw [ite_eq_right (by omega), Int.add_sub_cancel]
    exact (hok r.x1 hx01 (Int.le_refl _)).2.2.2.1 rfl
  · apply canonFlag_false_of
    rintro ⟨-, -, h, -⟩
    exact hr.not_mem_left rfl rfl h
  · apply canonFlag_false_of
    rintro ⟨h, -⟩
    exact hr.not_mem_right rfl rfl h
  · obtain ⟨ht, heast, hwest, hend, hvert⟩ := hok x h1 h2
    refine ⟨ht, ?_, ?_, fun w hw => ?_⟩
    · unfold canonHc
      by_cases hx : x = r.x0
      · rw [ite_eq_left hx, ← hx]
        exact hwest hx
      · rw [ite_eq_right hx]
        have := (hok (x - 1) (by omega) (by omega)).2.1 (by omega)
        rw [Int.sub_add_cancel] at this
        exact this.symm
    · unfold canonHc
      rw [ite_eq_right (by omega), Int.add_sub_cancel]
    · by_cases hn : S (neighbor (x, r.y) w)
      · obtain ⟨s, e, hI, hs0, hsx, hxe, he1⟩ := exists_iface hr h1 h2 hn
        obtain ⟨k, hk1, hk2, hk, hK, hZ⟩ := hword w s e hw hI hs0 he1
        exact steps_of_word (P := fun x req => ex = some (w, x) ∨
            ∀ d, req = some d → Holds T γ S frame d) hI hk1 hk2 hk
          (fun hke => by
            rcases hK hke with h | h
            · exact Or.inl h
            · exact Or.inr fun d hd => by cases hd; exact h)
          (fun hke => by
            rcases hZ hke with h | h
            · exact Or.inl h
            · exact Or.inr fun d hd => by cases hd; exact h)
          (fun x => Or.inr fun d hd => by cases hd) hsx hxe
      · refine ⟨none, Or.inl ⟨hn, ?_, hvert w hw hn, ?_, rfl⟩, Or.inr fun d hd => by cases hd⟩
        · apply canonFlag_false_of
          rintro ⟨-, h, -⟩
          exact hn h
        · apply canonFlag_false_of
          rintro ⟨-, -, -, h⟩
          rw [Int.add_sub_cancel] at h
          exact hn h

end Canon

end Tiling.Wang4
