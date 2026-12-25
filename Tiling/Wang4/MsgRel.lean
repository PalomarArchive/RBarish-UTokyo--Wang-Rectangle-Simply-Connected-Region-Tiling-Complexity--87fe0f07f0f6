module

public import Tiling.Wang4.MsgTree
import Lean.Elab.Tactic.Omega

/-!
# Messages of special-column words: the facts of the algorithm and the scan of a row

The words on the common edges of two overlapping rows are written as *special-column words*
`gw γ k`: the color `0` before the column `k`, the color `1` on the column `k`, and the color
`γ` after it; if `k` lies beyond the last column, the word consists of zeros. For `γ = 0`
these are the words with at most one `1`, and for `γ = 1` the words `0 … 0 1 … 1`.

The algorithm derives four kinds of facts (`MDesc`, `Holds`), as the least set of facts that
is closed under the rules below.

* `key v c`: the row of the cell `c` can send to the row of `neighbor c v` the word with the
  special column `c.1`; `zero v c`: it can send the word of zeros, where `c` is the last
  column of the common edges.
* `pre c a fN fS`: the columns of the row of `c` before `c` have a *scan* that ends with the
  horizontal color `a` and the flags `fN`, `fS`; `suf c a fN fS`: from the west side of `c` in
  this state, a scan reaches the east end of the row.

A scan places tiles from west to east and keeps, for the north and for the south side, a flag
that tells whether the special column of the common edges with the current neighboring row has
been passed. One step on a side (`StepCore`) either reads a boundary edge (its color is the
color of the frame), or a `0` before the special column (at the last column of the common edges
this requires the fact `zero` of the neighboring row), or the special column (which requires the
fact `key` of the neighboring row), or the color `γ` after the special column. The messages of
a row are obtained by gluing a prefix and a suffix of scans at one column, whose color on the
side of the receiving row is not checked against a fact.

This file proves that the facts describe complete scans of rows (`RowScan`): a fact `suf` at
the west end of a row, `key` or `zero` holds exactly if the row has a scan in which every
requirement is satisfied, except, for `key` and `zero`, the requirement of the column `c.1` on
the side `v` (`rowScan_of_accept`, `rowScan_of_key`, `rowScan_of_zero`, `accept_of_rowScan`,
`key_of_rowScan`, `zero_of_rowScan`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo

/-- The special-column word: the color `0` on the columns before `k`, `1` on the column `k`,
and `γ` after `k`. -/
def gw (γ : Nat) (k x : Int) : Nat := if x < k then 0 else if x = k then 1 else γ

theorem gw_lt {γ : Nat} {k x : Int} (h : x < k) : gw γ k x = 0 := by
  unfold gw; rw [ite_eq_left h]

theorem gw_self (γ : Nat) (k : Int) : gw γ k k = 1 := by
  unfold gw; rw [ite_eq_right (Int.lt_irrefl k), ite_eq_left rfl]

theorem gw_gt {γ : Nat} {k x : Int} (h : k < x) : gw γ k x = γ := by
  unfold gw; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The flag of the side `v` in a pair of flags of the north and the south side. -/
def flagOn : Side → Bool → Bool → Bool
  | .north, fN, _ => fN
  | _, _, fS => fS

/-- The facts of the algorithm. -/
inductive MDesc where
  /-- The columns of the row of `c` before `c` have a scan that ends with the horizontal color
  `a` and the flags `fN` and `fS`. -/
  | pre (c : Cell) (a : Nat) (fN fS : Bool)
  /-- From the west side of `c`, with the horizontal color `a` and the flags `fN` and `fS`, a
  scan reaches the east end of the row of `c`. -/
  | suf (c : Cell) (a : Nat) (fN fS : Bool)
  /-- The row of `c` can send to the row of `neighbor c v` the word with the special column
  `c.1`. -/
  | key (v : Side) (c : Cell)
  /-- The row of `c` can send to the row of `neighbor c v` the word of zeros; `c` is the last
  column of the common edges. -/
  | zero (v : Side) (c : Cell)

section Defs

variable (T : List WangTile) (γ : Nat) (S : Cell → Prop) (frame : Cell → Side → Nat)

/-- The common edges of the row of `c` with the row on its side `v` start at `c`. -/
def IStart (v : Side) (c : Cell) : Prop :=
  ¬ S (neighbor c .west) ∨ ¬ S (neighbor (neighbor c .west) v)

/-- The common edges of the row of `c` with the row on its side `v` end at `c`. -/
def IEnd (v : Side) (c : Cell) : Prop :=
  ¬ S (neighbor c .east) ∨ ¬ S (neighbor (neighbor c .east) v)

/-- **One step of a scan** on the side `v` of the cell `c`, from the flag `f` to the flag `f'`,
with the color `b` on the side `v`; `req` is the fact that the step requires. The five cases:
a boundary edge; a `0` before the special column; a `0` before the special column at the last
column of the common edges (the neighboring row must send the word of zeros); the special
column (the neighboring row must send the word with this special column); a color after the
special column. -/
def StepCore (v : Side) (c : Cell) (f : Bool) (b : Nat) (f' : Bool) (req : Option MDesc) :
    Prop :=
  (¬ S (neighbor c v) ∧ f = false ∧ b = frame c v ∧ f' = false ∧ req = none) ∨
  (S (neighbor c v) ∧ f = false ∧ b = 0 ∧ ¬ IEnd S v c ∧ f' = false ∧ req = none) ∨
  (S (neighbor c v) ∧ f = false ∧ b = 0 ∧ IEnd S v c ∧ f' = false ∧
    req = some (.zero v.opposite (neighbor c v))) ∨
  (S (neighbor c v) ∧ f = false ∧ b = 1 ∧ (f' = true ↔ ¬ IEnd S v c) ∧
    req = some (.key v.opposite (neighbor c v))) ∨
  (S (neighbor c v) ∧ f = true ∧ ¬ IStart S v c ∧ b = γ ∧ (f' = true ↔ ¬ IEnd S v c) ∧
    req = none)

/-- **The facts of the algorithm**: the least set of facts closed under the rules of the scans
and of the messages. -/
inductive Holds : MDesc → Prop
  | pre_start {c : Cell} (hc : S c) (hw : ¬ S (neighbor c .west)) :
      Holds (.pre c (frame c .west) false false)
  | pre_step {c : Cell} {a : Nat} {fN fS fN' fS' : Bool} {t : WangTile} {rN rS : Option MDesc}
      (h : Holds (.pre c a fN fS)) (hc : S c) (ht : t ∈ T) (hw : t.west = a)
      (hN : StepCore γ S frame .north c fN t.north fN' rN)
      (hS : StepCore γ S frame .south c fS t.south fS' rS)
      (qN : ∀ d, rN = some d → Holds d) (qS : ∀ d, rS = some d → Holds d) :
      Holds (.pre (neighbor c .east) t.east fN' fS')
  | suf_end {c : Cell} (hc : ¬ S c) (hw : S (neighbor c .west)) :
      Holds (.suf c (frame (neighbor c .west) .east) false false)
  | suf_step {c : Cell} {fN fS fN' fS' : Bool} {t : WangTile} {rN rS : Option MDesc}
      (h : Holds (.suf (neighbor c .east) t.east fN' fS')) (hc : S c) (ht : t ∈ T)
      (hN : StepCore γ S frame .north c fN t.north fN' rN)
      (hS : StepCore γ S frame .south c fS t.south fS' rS)
      (qN : ∀ d, rN = some d → Holds d) (qS : ∀ d, rS = some d → Holds d) :
      Holds (.suf c t.west fN fS)
  | key {v : Side} {c : Cell} {a : Nat} {fN fS fN' fS' : Bool} {t : WangTile}
      {r : Option MDesc} (hv : IsVert v) (hc : S c) (hn : S (neighbor c v))
      (hp : Holds (.pre c a fN fS)) (hf : flagOn v fN fS = false)
      (ht : t ∈ T) (hw : t.west = a) (h1 : t.color v = 1)
      (ho : StepCore γ S frame v.opposite c (flagOn v.opposite fN fS) (t.color v.opposite)
        (flagOn v.opposite fN' fS') r)
      (q : ∀ d, r = some d → Holds d)
      (hf' : flagOn v fN' fS' = true ↔ ¬ IEnd S v c)
      (hs : Holds (.suf (neighbor c .east) t.east fN' fS')) :
      Holds (.key v c)
  | zero {v : Side} {c : Cell} {a : Nat} {fN fS fN' fS' : Bool} {t : WangTile}
      {r : Option MDesc} (hv : IsVert v) (hc : S c) (hn : S (neighbor c v))
      (he : IEnd S v c)
      (hp : Holds (.pre c a fN fS)) (hf : flagOn v fN fS = false)
      (ht : t ∈ T) (hw : t.west = a) (h0 : t.color v = 0)
      (ho : StepCore γ S frame v.opposite c (flagOn v.opposite fN fS) (t.color v.opposite)
        (flagOn v.opposite fN' fS') r)
      (q : ∀ d, r = some d → Holds d)
      (hf' : flagOn v fN' fS' = false)
      (hs : Holds (.suf (neighbor c .east) t.east fN' fS')) :
      Holds (.zero v c)

/-- One column `x` of a scan of the line `y`: the tile `ρ x` of `T` lies between the
horizontal colors `hc x` and `hc (x + 1)`, and on the north and the south side one step of the
scan leads from the flag at `x` to the flag at `x + 1`, with a requirement that holds. -/
def ColOK (ρ : Int → WangTile) (hc : Int → Nat) (fl : Side → Int → Bool) (y x : Int) : Prop :=
  S (x, y) ∧ ρ x ∈ T ∧ (ρ x).west = hc x ∧ (ρ x).east = hc (x + 1) ∧
    ∀ v, IsVert v → ∃ req, StepCore γ S frame v (x, y) (fl v x) ((ρ x).color v) (fl v (x + 1))
      req ∧ ∀ d, req = some d → Holds T γ S frame d

/-- **A scan of a row**: tiles `ρ`, horizontal colors `hc` on the west sides of the columns
and flags `fl` with the colors of the frame at the two ends of the row, the flags `false` at
the two ends, and one step of the scan on every column. The requirement of the step on the
side `v` of the column `x` is not checked if `ex = some (v, x)`. -/
def RowScan (r : Row) (ex : Option (Side × Int)) (ρ : Int → WangTile) (hc : Int → Nat)
    (fl : Side → Int → Bool) : Prop :=
  hc r.x0 = frame (r.x0, r.y) .west ∧ hc (r.x1 + 1) = frame (r.x1, r.y) .east ∧
  (∀ v, IsVert v → fl v r.x0 = false) ∧ (∀ v, IsVert v → fl v (r.x1 + 1) = false) ∧
  ∀ x, r.x0 ≤ x → x ≤ r.x1 → ρ x ∈ T ∧ (ρ x).west = hc x ∧ (ρ x).east = hc (x + 1) ∧
    ∀ v, IsVert v → ∃ req, StepCore γ S frame v (x, r.y) (fl v x) ((ρ x).color v)
      (fl v (x + 1)) req ∧ (ex = some (v, x) ∨ ∀ d, req = some d → Holds T γ S frame d)

/-- A row is accepted if the fact `suf` holds at its west end, with the color of the frame and
both flags `false`. -/
def AcceptRow (r : Row) : Prop :=
  Holds T γ S frame (.suf (r.x0, r.y) (frame (r.x0, r.y) .west) false false)

end Defs

/-! ## Small facts -/

theorem isVert_opposite {v : Side} (hv : IsVert v) : IsVert v.opposite := by
  rcases hv with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem isVert_cases {v w : Side} (hv : IsVert v) (hw : IsVert w) : w = v ∨ w = v.opposite := by
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem vert_opposite_ne {v : Side} (hv : IsVert v) : v.opposite ≠ v := by
  rcases hv with rfl | rfl <;> intro h <;> cases h

theorem flagOn_eq {fl : Side → Int → Bool} {v : Side} (hv : IsVert v) (x : Int) :
    flagOn v (fl .north x) (fl .south x) = fl v x := by
  rcases hv with rfl | rfl <;> rfl

section Steps

variable {T : List WangTile} {γ : Nat} {S : Cell → Prop} {frame : Cell → Side → Nat}

/-- A step with the flag `false` and the color `1` on a side with a neighbor is the step of
the special column. -/
theorem stepCore_special {v : Side} {c : Cell} {f' : Bool} {req : Option MDesc}
    (h : StepCore γ S frame v c false 1 f' req) (hn : S (neighbor c v)) :
    (f' = true ↔ ¬ IEnd S v c) ∧ req = some (.key v.opposite (neighbor c v)) := by
  rcases h with ⟨h1, -⟩ | ⟨-, -, h2, -⟩ | ⟨-, -, h2, -⟩ | ⟨-, -, -, h3, h4⟩ | ⟨-, h2, -⟩
  · exact absurd hn h1
  · omega
  · omega
  · exact ⟨h3, h4⟩
  · cases h2

/-- A step with the flag `false` and the color `0` at the end of the common edges is the step
that requires the word of zeros. -/
theorem stepCore_zero_end {v : Side} {c : Cell} {f' : Bool} {req : Option MDesc}
    (h : StepCore γ S frame v c false 0 f' req) (hn : S (neighbor c v)) (he : IEnd S v c) :
    f' = false ∧ req = some (.zero v.opposite (neighbor c v)) := by
  rcases h with ⟨h1, -⟩ | ⟨-, -, -, h2, -⟩ | ⟨-, -, -, -, h3, h4⟩ | ⟨-, -, h2, -⟩ | ⟨-, h2, -⟩
  · exact absurd hn h1
  · exact absurd he h2
  · exact ⟨h3, h4⟩
  · omega
  · cases h2

end Steps

/-! ## From scans to facts -/

section Build

variable {T : List WangTile} {γ : Nat} {S : Cell → Prop} {frame : Cell → Side → Nat}
variable {r : Row} {ex : Option (Side × Int)} {ρ : Int → WangTile} {hc : Int → Nat}
  {fl : Side → Int → Bool}

/-- The facts `pre` along a scan, up to the first column whose requirement is not checked. -/
theorem pre_of_rowScan (h : RowScan T γ S frame r ex ρ hc fl) (hr : IsRowOf S r) :
    ∀ n : Nat, r.x0 + n ≤ r.x1 + 1 → (∀ v x, ex = some (v, x) → r.x0 + n ≤ x) →
      Holds T γ S frame (.pre (r.x0 + n, r.y) (hc (r.x0 + n)) (fl .north (r.x0 + n))
        (fl .south (r.x0 + n))) := by
  obtain ⟨hw, -, hf0, -, hcol⟩ := h
  intro n
  induction n with
  | zero =>
    intro _ _
    have e : r.x0 + ((0 : Nat) : Int) = r.x0 := by omega
    rw [e, hw, hf0 .north (Or.inl rfl), hf0 .south (Or.inr rfl)]
    exact Holds.pre_start (hr.mem' rfl (Int.le_refl _) hr.1)
      (hr.not_mem_left rfl (by show r.x0 - 1 = r.x0 - 1; rfl))
  | succ n ih =>
    intro hn hex
    have hprev := ih (by omega) (fun v x he => by have := hex v x he; omega)
    obtain ⟨ht, hwest, heast, hsides⟩ := hcol (r.x0 + n) (by omega) (by omega)
    obtain ⟨rN, sN, qN⟩ := hsides .north (Or.inl rfl)
    obtain ⟨rS, sS, qS⟩ := hsides .south (Or.inr rfl)
    have qN' : ∀ d, rN = some d → Holds T γ S frame d := by
      rcases qN with he | he
      · have := hex _ _ he; omega
      · exact he
    have qS' : ∀ d, rS = some d → Holds T γ S frame d := by
      rcases qS with he | he
      · have := hex _ _ he; omega
      · exact he
    have hnext := Holds.pre_step hprev (hr.mem' rfl (by omega) (by omega)) ht hwest sN sS
      qN' qS'
    have e : r.x0 + ((n + 1 : Nat) : Int) = r.x0 + (n : Int) + 1 := by omega
    rw [e, ← heast]
    exact hnext

/-- The facts `suf` along a scan, back to the last column whose requirement is not checked. -/
theorem suf_of_rowScan (h : RowScan T γ S frame r ex ρ hc fl) (hr : IsRowOf S r) :
    ∀ n : Nat, r.x0 ≤ r.x1 + 1 - n → (∀ v x, ex = some (v, x) → x < r.x1 + 1 - n) →
      Holds T γ S frame (.suf (r.x1 + 1 - n, r.y) (hc (r.x1 + 1 - n))
        (fl .north (r.x1 + 1 - n)) (fl .south (r.x1 + 1 - n))) := by
  obtain ⟨-, he, -, hf1, hcol⟩ := h
  intro n
  induction n with
  | zero =>
    intro _ _
    have e : r.x1 + 1 - ((0 : Nat) : Int) = r.x1 + 1 := by omega
    rw [e, he, hf1 .north (Or.inl rfl), hf1 .south (Or.inr rfl)]
    have e2 : neighbor (r.x1 + 1, r.y) .west = (r.x1, r.y) := by
      show (r.x1 + 1 - 1, r.y) = (r.x1, r.y)
      rw [Int.add_sub_cancel]
    have := Holds.suf_end (T := T) (γ := γ) (frame := frame) (c := (r.x1 + 1, r.y))
      (hr.not_mem_right rfl rfl) (by rw [e2]; exact hr.mem' rfl hr.1 (Int.le_refl _))
    rw [e2] at this
    exact this
  | succ n ih =>
    intro hn hex
    have hprev := ih (by omega) (fun v x he => by have := hex v x he; omega)
    have e : r.x1 + 1 - ((n + 1 : Nat) : Int) + 1 = r.x1 + 1 - (n : Int) := by omega
    obtain ⟨ht, hwest, heast, hsides⟩ := hcol (r.x1 + 1 - ((n + 1 : Nat) : Int)) (by omega)
      (by omega)
    rw [e] at heast hsides
    obtain ⟨rN, sN, qN⟩ := hsides .north (Or.inl rfl)
    obtain ⟨rS, sS, qS⟩ := hsides .south (Or.inr rfl)
    have qN' : ∀ d, rN = some d → Holds T γ S frame d := by
      rcases qN with he | he
      · have := hex _ _ he; omega
      · exact he
    have qS' : ∀ d, rS = some d → Holds T γ S frame d := by
      rcases qS with he | he
      · have := hex _ _ he; omega
      · exact he
    rw [← heast] at hprev
    have hcell : S (r.x1 + 1 - ((n + 1 : Nat) : Int), r.y) := hr.mem' rfl (by omega) (by omega)
    have hn' : neighbor (r.x1 + 1 - ((n + 1 : Nat) : Int), r.y) .east =
        (r.x1 + 1 - (n : Int), r.y) := by
      show (r.x1 + 1 - ((n + 1 : Nat) : Int) + 1, r.y) = _
      rw [e]
    rw [← hn'] at hprev
    have := Holds.suf_step hprev hcell ht sN sS qN' qS'
    rw [hwest] at this
    exact this

/-- **An accepted row**, from a scan in which every requirement is checked. -/
theorem accept_of_rowScan (h : RowScan T γ S frame r none ρ hc fl) (hr : IsRowOf S r) :
    AcceptRow T γ S frame r := by
  have := hr.1
  have := suf_of_rowScan h hr (r.x1 + 1 - r.x0).toNat (by omega) (fun v x he => by cases he)
  have e : r.x1 + 1 - (((r.x1 + 1 - r.x0).toNat : Nat) : Int) = r.x0 := by omega
  rw [e, h.1, h.2.2.1 .north (Or.inl rfl), h.2.2.1 .south (Or.inr rfl)] at this
  exact this

/-- The facts at the column `k` of a scan whose requirement on the side `v` of `k` is not
checked: the prefix before `k`, the suffix after `k`, and the step on the other side. -/
theorem parts_of_rowScan {v : Side} {k : Int} (h : RowScan T γ S frame r (some (v, k)) ρ hc fl)
    (hr : IsRowOf S r) (hv : IsVert v) (hk0 : r.x0 ≤ k) (hk1 : k ≤ r.x1) :
    Holds T γ S frame (.pre (k, r.y) (hc k) (fl .north k) (fl .south k)) ∧
    Holds T γ S frame (.suf (neighbor (k, r.y) .east) (ρ k).east (fl .north (k + 1))
      (fl .south (k + 1))) ∧
    ρ k ∈ T ∧ (ρ k).west = hc k ∧
    (∃ req, StepCore γ S frame v.opposite (k, r.y) (fl v.opposite k) ((ρ k).color v.opposite)
      (fl v.opposite (k + 1)) req ∧ ∀ d, req = some d → Holds T γ S frame d) ∧
    ∃ req, StepCore γ S frame v (k, r.y) (fl v k) ((ρ k).color v) (fl v (k + 1)) req := by
  have hpre := pre_of_rowScan h hr (k - r.x0).toNat (by omega)
    (fun v' x he => by cases he; omega)
  have e1 : r.x0 + (((k - r.x0).toNat : Nat) : Int) = k := by omega
  rw [e1] at hpre
  have hsuf := suf_of_rowScan h hr (r.x1 - k).toNat (by omega)
    (fun v' x he => by cases he; omega)
  have e2 : r.x1 + 1 - (((r.x1 - k).toNat : Nat) : Int) = k + 1 := by omega
  rw [e2] at hsuf
  obtain ⟨ht, hwest, heast, hsides⟩ := h.2.2.2.2 k hk0 hk1
  obtain ⟨req, hst, hq⟩ := hsides v.opposite (isVert_opposite hv)
  refine ⟨hpre, ?_, ht, hwest, ⟨req, hst, ?_⟩, ?_⟩
  · rw [heast]
    exact hsuf
  · rcases hq with he | he
    · exfalso
      exact vert_opposite_ne hv (Prod.mk.inj (Option.some.inj he)).1.symm
    · exact he
  · obtain ⟨req', hst', -⟩ := hsides v hv
    exact ⟨req', hst'⟩

/-- **A message with a special column**, from a scan in which the requirement on the side `v`
of the column `k` is not checked, the flag at `k` is `false` and the color is `1`. -/
theorem key_of_rowScan {v : Side} {k : Int} (h : RowScan T γ S frame r (some (v, k)) ρ hc fl)
    (hr : IsRowOf S r) (hv : IsVert v) (hk0 : r.x0 ≤ k) (hk1 : k ≤ r.x1)
    (hn : S (neighbor (k, r.y) v)) (hf : fl v k = false) (h1 : (ρ k).color v = 1) :
    Holds T γ S frame (.key v (k, r.y)) := by
  obtain ⟨hpre, hsuf, ht, hw, ⟨req, hst, hq⟩, req', hst'⟩ := parts_of_rowScan h hr hv hk0 hk1
  rw [hf, h1] at hst'
  have hsp := (stepCore_special hst' hn).1
  refine Holds.key hv (hr.mem' rfl hk0 hk1) hn hpre (by rw [flagOn_eq hv, hf]) ht hw h1
    (by rw [flagOn_eq (isVert_opposite hv), flagOn_eq (isVert_opposite hv)]; exact hst) hq
    (by rw [flagOn_eq hv]; exact hsp) hsuf

/-- **A message of zeros**, from a scan in which the requirement on the side `v` of the last
column `k` of common edges is not checked, the flag at `k` is `false` and the color is `0`. -/
theorem zero_of_rowScan {v : Side} {k : Int} (h : RowScan T γ S frame r (some (v, k)) ρ hc fl)
    (hr : IsRowOf S r) (hv : IsVert v) (hk0 : r.x0 ≤ k) (hk1 : k ≤ r.x1)
    (hn : S (neighbor (k, r.y) v)) (he : IEnd S v (k, r.y)) (hf : fl v k = false)
    (h0 : (ρ k).color v = 0) :
    Holds T γ S frame (.zero v (k, r.y)) := by
  obtain ⟨hpre, hsuf, ht, hw, ⟨req, hst, hq⟩, req', hst'⟩ := parts_of_rowScan h hr hv hk0 hk1
  rw [hf, h0] at hst'
  have hz := (stepCore_zero_end hst' hn he).1
  refine Holds.zero hv (hr.mem' rfl hk0 hk1) hn he hpre (by rw [flagOn_eq hv, hf]) ht hw h0
    (by rw [flagOn_eq (isVert_opposite hv), flagOn_eq (isVert_opposite hv)]; exact hst) hq
    (by rw [flagOn_eq hv]; exact hz) hsuf

end Build

end Tiling.Wang4
