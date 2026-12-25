module

public import Tiling.Wang4.MsgCorrect
import Lean.Elab.Tactic.Omega

/-!
# Messages as layered automata: the facts of the algorithm and scans of rows

The message from a row to an overlapping row is a *layered automaton* on the columns of their
common edges: its states lie between consecutive columns, the transition on a column reads the
color of the sending row on the side of the receiving row, a single initial state lies before
the first column and a single final state after the last. All states are numbers, and the
initial and the final state are `0`.

A transition is derived from a *scan* of the sending row in which the side of the receiving row
is free on the common edges. A scan places tiles from west to east and keeps, for the north and
for the south side, the state of the automaton of the neighboring row on this side (the state
`0` on boundary edges). The state of the message after a column with horizontal color `a`, where
the state on the other side is `q`, is `num a q`: `0` if `a = 0`, and `q + 1` otherwise. All
states with horizontal color `0` are thus merged.

The facts (`ADesc`, `AHolds`) are: `gpre` and `gsuf`, the prefixes and the suffixes of scans in
which all common edges are checked against the automata of the neighbors; `fpre` and `fsuf`, the
prefixes and the suffixes of scans whose common edges with the row on the side `v` that contain
the current column are free; and `tr`, the transitions of the message automata.

This file defines the facts and scans of rows (`ColA`, `RowScanA`) and derives the facts from
scans: the prefixes and suffixes along a scan (`gpre_of_scan`, `gsuf_of_scan`, `fpre_of_scan`,
`fsuf_of_scan`), an accepted row (`acceptA_of_scan`), and the transitions of a scan whose common
edges on the side `v` are free (`tr_of_scan`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo

/-- The state of the side `v` in a pair of states of the north and the south side. -/
def qOn : Side → Nat → Nat → Nat
  | .north, qN, _ => qN
  | _, _, qS => qS

theorem qOn_eq {q : Side → Int → Nat} {v : Side} (hv : IsVert v) (x : Int) :
    qOn v (q .north x) (q .south x) = q v x := by
  rcases hv with rfl | rfl <;> rfl

/-- The number of a state of a message: `0` after a column with horizontal color `0`, and
`q + 1` after a column with another horizontal color, where `q` is the state on the other
side. -/
def num (a q : Nat) : Nat := if a = 0 then 0 else q + 1

/-- The facts of the algorithm of message automata. -/
inductive ADesc where
  /-- The prefix of a checked scan up to the west side of `c`, in the state `(qN, qS, a)`. -/
  | gpre (c : Cell) (qN qS a : Nat)
  /-- A checked scan from the west side of `c` in the state `(qN, qS, a)` to the east end. -/
  | gsuf (c : Cell) (qN qS a : Nat)
  /-- The prefix of a scan up to the west side of `c` whose common edges on the side `v` that
  contain `c` are free; `q` is the state on the other side. -/
  | fpre (v : Side) (c : Cell) (q a : Nat)
  /-- A scan from the west side of `c` to the east end whose common edges on the side `v` that
  contain the column before `c` are free; `q` is the state on the other side. -/
  | fsuf (v : Side) (c : Cell) (q a : Nat)
  /-- A transition of the message automaton from the row of `c` to the row on its side `v`, on
  the column of `c`, from the state `j` to the state `j'`, with the label `b`. -/
  | tr (v : Side) (c : Cell) (j j' b : Nat)

section Defs

variable (T : List WangTile) (S : Cell → Prop) (frame : Cell → Side → Nat)

/-- **One step of a scan on the side `u` of the cell `c`**, from the state `q` to the state
`q'`, with the color `b` on the side `u`, and the requirement `req`: a boundary edge (the color
of the frame, the state `0`), a checked common edge (a transition of the automaton of the
neighboring row), or a free common edge (the state `0`, any color). -/
def SideStep (u : Side) (c : Cell) (free : Bool) (q b q' : Nat) (req : Option ADesc) : Prop :=
  (¬ S (neighbor c u) ∧ q = 0 ∧ q' = 0 ∧ b = frame c u ∧ req = none) ∨
  (S (neighbor c u) ∧ free = false ∧ req = some (.tr u.opposite (neighbor c u) q q' b)) ∨
  (S (neighbor c u) ∧ free = true ∧ q = 0 ∧ q' = 0 ∧ req = none)

/-- **The facts of the algorithm of message automata**: the least set of facts closed under
the rules of the scans and of the transitions. -/
inductive AHolds : ADesc → Prop
  | gpre_start {c : Cell} (hc : S c) (hw : ¬ S (neighbor c .west)) :
      AHolds (.gpre c 0 0 (frame c .west))
  | gpre_step {c : Cell} {qN qS a qN' qS' : Nat} {t : WangTile} {rN rS : Option ADesc}
      (h : AHolds (.gpre c qN qS a)) (hc : S c) (ht : t ∈ T) (hw : t.west = a)
      (sN : SideStep S frame .north c false qN t.north qN' rN)
      (sS : SideStep S frame .south c false qS t.south qS' rS)
      (oN : ∀ d, rN = some d → AHolds d) (oS : ∀ d, rS = some d → AHolds d) :
      AHolds (.gpre (neighbor c .east) qN' qS' t.east)
  | gsuf_end {c : Cell} (hc : ¬ S c) (hw : S (neighbor c .west)) :
      AHolds (.gsuf c 0 0 (frame (neighbor c .west) .east))
  | gsuf_step {c : Cell} {qN qS qN' qS' : Nat} {t : WangTile} {rN rS : Option ADesc}
      (h : AHolds (.gsuf (neighbor c .east) qN' qS' t.east)) (hc : S c) (ht : t ∈ T)
      (sN : SideStep S frame .north c false qN t.north qN' rN)
      (sS : SideStep S frame .south c false qS t.south qS' rS)
      (oN : ∀ d, rN = some d → AHolds d) (oS : ∀ d, rS = some d → AHolds d) :
      AHolds (.gsuf c qN qS t.west)
  | fpre_start {v : Side} {c : Cell} {qN qS a : Nat} (hv : IsVert v)
      (h : AHolds (.gpre c qN qS a)) (hc : S c) (hn : S (neighbor c v)) (hst : IStart S v c)
      (h0 : qOn v qN qS = 0) :
      AHolds (.fpre v c (qOn v.opposite qN qS) a)
  | fpre_step {v : Side} {c : Cell} {q a q' : Nat} {t : WangTile} {r : Option ADesc}
      (h : AHolds (.fpre v c q a)) (hv : IsVert v) (hc : S c) (hn : S (neighbor c v))
      (hne : ¬ IEnd S v c) (ht : t ∈ T) (hw : t.west = a)
      (s : SideStep S frame v.opposite c false q (t.color v.opposite) q' r)
      (o : ∀ d, r = some d → AHolds d) :
      AHolds (.fpre v (neighbor c .east) q' t.east)
  | fsuf_end {v : Side} {c : Cell} {qN qS a : Nat} (hv : IsVert v)
      (h : AHolds (.gsuf (neighbor c .east) qN qS a)) (hc : S c) (hn : S (neighbor c v))
      (he : IEnd S v c) (h0 : qOn v qN qS = 0) :
      AHolds (.fsuf v (neighbor c .east) (qOn v.opposite qN qS) a)
  | fsuf_step {v : Side} {c : Cell} {q q' : Nat} {t : WangTile} {r : Option ADesc}
      (h : AHolds (.fsuf v (neighbor c .east) q' t.east)) (hv : IsVert v) (hc : S c)
      (hn : S (neighbor c v)) (ht : t ∈ T)
      (s : SideStep S frame v.opposite c false q (t.color v.opposite) q' r)
      (o : ∀ d, r = some d → AHolds d) :
      AHolds (.fsuf v c q t.west)
  | tr {v : Side} {c : Cell} {q a q' j j' : Nat} {t : WangTile} {r : Option ADesc}
      (hv : IsVert v) (h : AHolds (.fpre v c q a)) (hc : S c) (hn : S (neighbor c v))
      (ht : t ∈ T) (hw : t.west = a)
      (s : SideStep S frame v.opposite c false q (t.color v.opposite) q' r)
      (o : ∀ d, r = some d → AHolds d) (hf : AHolds (.fsuf v (neighbor c .east) q' t.east))
      (hj : (IStart S v c → j = 0) ∧ (¬ IStart S v c → j = num a q))
      (hj' : (IEnd S v c → j' = 0) ∧ (¬ IEnd S v c → j' = num t.east q')) :
      AHolds (.tr v c j j' (t.color v))

/-- One column `x` of a scan of the line `y`, with the sides marked free by `fr`: the tile
`ρ x` of `T` lies between the horizontal colors `hc x` and `hc (x + 1)`, and on the north and
the south side one step of the scan leads from the state at `x` to the state at `x + 1`, with
a requirement that holds. -/
def ColA (fr : Side → Int → Bool) (ρ : Int → WangTile) (hc : Int → Nat)
    (q : Side → Int → Nat) (y x : Int) : Prop :=
  S (x, y) ∧ ρ x ∈ T ∧ (ρ x).west = hc x ∧ (ρ x).east = hc (x + 1) ∧
    ∀ u, IsVert u → ∃ req, SideStep S frame u (x, y) (fr u x) (q u x) ((ρ x).color u)
      (q u (x + 1)) req ∧ ∀ d, req = some d → AHolds T S frame d

/-- **A scan of a row** with the sides marked free by `fr`: the colors of the frame at the two
ends, the states `0` at the two ends, and one step on every column. -/
def RowScanA (r : Row) (fr : Side → Int → Bool) (ρ : Int → WangTile) (hc : Int → Nat)
    (q : Side → Int → Nat) : Prop :=
  hc r.x0 = frame (r.x0, r.y) .west ∧ hc (r.x1 + 1) = frame (r.x1, r.y) .east ∧
  (∀ u, IsVert u → q u r.x0 = 0) ∧ (∀ u, IsVert u → q u (r.x1 + 1) = 0) ∧
  ∀ x, r.x0 ≤ x → x ≤ r.x1 → ColA T S frame fr ρ hc q r.y x

/-- A row is accepted if a checked scan leads from its west end, with the color of the frame
and the states `0`, to its east end. -/
def AcceptA (r : Row) : Prop :=
  AHolds T S frame (.gsuf (r.x0, r.y) 0 0 (frame (r.x0, r.y) .west))

/-- The mask of a free interval of common edges: the side `v` on the columns `[s, e]`. -/
def freeOn (v : Side) (s e : Int) (u : Side) (x : Int) : Bool :=
  decide (u = v ∧ s ≤ x ∧ x ≤ e)

/-- The states of the message read off a scan with the free interval `[s, e]`: `0` at the two
ends, and the number of the state of the scan in between. -/
def pathOf (s e : Int) (hc : Int → Nat) (qw : Int → Nat) (x : Int) : Nat :=
  if x ≤ s ∨ e < x then 0 else num (hc x) (qw x)

end Defs

/-! ## Facts from scans -/

section Build

variable {T : List WangTile} {S : Cell → Prop} {frame : Cell → Side → Nat}
variable {r : Row} {fr : Side → Int → Bool} {ρ : Int → WangTile} {hc : Int → Nat}
  {q : Side → Int → Nat}

/-- The checked prefixes along a scan. -/
theorem gpre_of_scan (h : RowScanA T S frame r fr ρ hc q) (hr : IsRowOf S r) {k : Int}
    (hfr : ∀ u x, r.x0 ≤ x → x < k → fr u x = false) :
    ∀ n : Nat, r.x0 + n ≤ k → r.x0 + n ≤ r.x1 + 1 →
      AHolds T S frame (.gpre (r.x0 + n, r.y) (q .north (r.x0 + n)) (q .south (r.x0 + n))
        (hc (r.x0 + n))) := by
  obtain ⟨hw, -, hq0, -, hcol⟩ := h
  intro n
  induction n with
  | zero =>
    intro _ _
    have e : r.x0 + ((0 : Nat) : Int) = r.x0 := by omega
    rw [e, hw, hq0 .north (Or.inl rfl), hq0 .south (Or.inr rfl)]
    exact AHolds.gpre_start (hr.mem' rfl (Int.le_refl _) hr.1) (hr.not_mem_left rfl rfl)
  | succ n ih =>
    intro hn1 hn2
    have hprev := ih (by omega) (by omega)
    obtain ⟨hS, ht, hwest, heast, hsides⟩ := hcol (r.x0 + n) (by omega) (by omega)
    obtain ⟨rN, sN, oN⟩ := hsides .north (Or.inl rfl)
    obtain ⟨rS, sS, oS⟩ := hsides .south (Or.inr rfl)
    rw [hfr _ _ (by omega) (by omega)] at sN sS
    have hnext := AHolds.gpre_step hprev hS ht hwest sN sS oN oS
    have e : r.x0 + ((n + 1 : Nat) : Int) = r.x0 + (n : Int) + 1 := by omega
    rw [e, ← heast]
    exact hnext

/-- The checked suffixes along a scan. -/
theorem gsuf_of_scan (h : RowScanA T S frame r fr ρ hc q) (hr : IsRowOf S r) {k : Int}
    (hfr : ∀ u x, k ≤ x → x ≤ r.x1 → fr u x = false) :
    ∀ n : Nat, k ≤ r.x1 + 1 - n → r.x0 ≤ r.x1 + 1 - n →
      AHolds T S frame (.gsuf (r.x1 + 1 - n, r.y) (q .north (r.x1 + 1 - n))
        (q .south (r.x1 + 1 - n)) (hc (r.x1 + 1 - n))) := by
  obtain ⟨-, he, -, hq1, hcol⟩ := h
  intro n
  induction n with
  | zero =>
    intro _ _
    have e : r.x1 + 1 - ((0 : Nat) : Int) = r.x1 + 1 := by omega
    rw [e, he, hq1 .north (Or.inl rfl), hq1 .south (Or.inr rfl)]
    have e2 : neighbor (r.x1 + 1, r.y) .west = (r.x1, r.y) := by
      show (r.x1 + 1 - 1, r.y) = (r.x1, r.y)
      rw [Int.add_sub_cancel]
    have := AHolds.gsuf_end (T := T) (frame := frame) (c := (r.x1 + 1, r.y))
      (hr.not_mem_right rfl rfl) (by rw [e2]; exact hr.mem' rfl hr.1 (Int.le_refl _))
    rw [e2] at this
    exact this
  | succ n ih =>
    intro hn1 hn2
    have hprev := ih (by omega) (by omega)
    have e : r.x1 + 1 - ((n + 1 : Nat) : Int) + 1 = r.x1 + 1 - (n : Int) := by omega
    obtain ⟨hS, ht, hwest, heast, hsides⟩ := hcol (r.x1 + 1 - ((n + 1 : Nat) : Int)) (by omega)
      (by omega)
    rw [e] at heast hsides
    obtain ⟨rN, sN, oN⟩ := hsides .north (Or.inl rfl)
    obtain ⟨rS, sS, oS⟩ := hsides .south (Or.inr rfl)
    rw [hfr _ _ (by omega) (by omega)] at sN sS
    rw [← heast] at hprev
    have hn' : neighbor (r.x1 + 1 - ((n + 1 : Nat) : Int), r.y) .east =
        (r.x1 + 1 - (n : Int), r.y) := by
      show (r.x1 + 1 - ((n + 1 : Nat) : Int) + 1, r.y) = _
      rw [e]
    rw [← hn'] at hprev
    have := AHolds.gsuf_step hprev hS ht sN sS oN oS
    rw [hwest] at this
    exact this

/-- **An accepted row**, from a scan with no free side. -/
theorem acceptA_of_scan (h : RowScanA T S frame r (fun _ _ => false) ρ hc q)
    (hr : IsRowOf S r) : AcceptA T S frame r := by
  have := hr.1
  have h1 := gsuf_of_scan h hr (k := r.x0) (fun _ _ _ _ => rfl) (r.x1 + 1 - r.x0).toNat
    (by omega) (by omega)
  have e : r.x1 + 1 - (((r.x1 + 1 - r.x0).toNat : Nat) : Int) = r.x0 := by omega
  rw [e, h.1, h.2.2.1 .north (Or.inl rfl), h.2.2.1 .south (Or.inr rfl)] at h1
  exact h1

theorem freeOn_opposite {v : Side} (hv : IsVert v) (s e x : Int) :
    freeOn v s e v.opposite x = false := by
  unfold freeOn
  exact decide_eq_false fun h => vert_opposite_ne hv h.1

theorem freeOn_out {v u : Side} {s e x : Int} (h : x < s ∨ e < x) : freeOn v s e u x = false := by
  unfold freeOn
  exact decide_eq_false fun h' => by have := h'.2; omega

theorem freeOn_in {v : Side} {s e x : Int} (h1 : s ≤ x) (h2 : x ≤ e) : freeOn v s e v x = true := by
  unfold freeOn
  exact decide_eq_true ⟨rfl, h1, h2⟩

variable {v : Side} {s e : Int}

/-- The free prefixes along a scan whose interval `[s, e]` of common edges on the side `v` is
free. -/
theorem fpre_of_scan (h : RowScanA T S frame r (freeOn v s e) ρ hc q) (hr : IsRowOf S r)
    (hv : IsVert v) (hI : IsIface S v r.y s e) (hs : r.x0 ≤ s) (he : e ≤ r.x1) :
    ∀ n : Nat, s + n ≤ e →
      AHolds T S frame (.fpre v (s + n, r.y) (q v.opposite (s + n)) (hc (s + n))) := by
  have hcol := h.2.2.2.2
  intro n
  induction n with
  | zero =>
    intro _
    have e0 : s + ((0 : Nat) : Int) = s := by omega
    rw [e0]
    have hg := gpre_of_scan h hr (k := s) (fun u x _ hx => freeOn_out (Or.inl hx))
      (s - r.x0).toNat (by omega) (by omega)
    have e1 : r.x0 + (((s - r.x0).toNat : Nat) : Int) = s := by omega
    rw [e1] at hg
    have hqv : q v s = 0 := by
      by_cases hs0 : s = r.x0
      · rw [hs0]; exact h.2.2.1 v hv
      · obtain ⟨-, -, -, -, hsides⟩ := hcol (s - 1) (by omega) (by omega)
        obtain ⟨req, hst, -⟩ := hsides v hv
        rw [Int.sub_add_cancel] at hst
        rcases hst with ⟨-, -, h0, -⟩ | ⟨hn, -⟩ | ⟨-, -, -, h0, -⟩
        · exact h0
        · exfalso
          rcases hI.2.2.1 with h' | h'
          · exact h' (hr.mem' rfl (by show r.x0 ≤ s - 1; omega) (by show s - 1 ≤ r.x1; omega))
          · exact h' hn
        · exact h0
    have := AHolds.fpre_start hv hg (hI.2.1 s (Int.le_refl _) hI.1).1
      (hI.2.1 s (Int.le_refl _) hI.1).2 hI.2.2.1 (by rw [qOn_eq hv]; exact hqv)
    rw [qOn_eq (isVert_opposite hv)] at this
    exact this
  | succ n ih =>
    intro hn
    have hprev := ih (by omega)
    obtain ⟨hS, ht, hwest, heast, hsides⟩ := hcol (s + n) (by omega) (by omega)
    obtain ⟨req, hst, ho⟩ := hsides v.opposite (isVert_opposite hv)
    rw [freeOn_opposite hv] at hst
    have := AHolds.fpre_step hprev hv hS (hI.2.1 (s + n) (by omega) (by omega)).2
      (iface_not_end hI (by omega) (by omega)) ht hwest hst ho
    have e1 : s + ((n + 1 : Nat) : Int) = s + (n : Int) + 1 := by omega
    rw [e1, ← heast]
    exact this

/-- The free suffixes along a scan whose interval `[s, e]` of common edges on the side `v` is
free. -/
theorem fsuf_of_scan (h : RowScanA T S frame r (freeOn v s e) ρ hc q) (hr : IsRowOf S r)
    (hv : IsVert v) (hI : IsIface S v r.y s e) (hs : r.x0 ≤ s) (he : e ≤ r.x1) :
    ∀ n : Nat, s ≤ e + 1 - n →
      AHolds T S frame (.fsuf v (e + 1 - n, r.y) (q v.opposite (e + 1 - n))
        (hc (e + 1 - n))) := by
  have hcol := h.2.2.2.2
  have hse := hI.1
  intro n
  induction n with
  | zero =>
    intro _
    have e0 : e + 1 - ((0 : Nat) : Int) = e + 1 := by omega
    rw [e0]
    have hg := gsuf_of_scan h hr (k := e + 1) (fun u x hx _ => freeOn_out (Or.inr hx))
      (r.x1 - e).toNat (by omega) (by omega)
    have e1 : r.x1 + 1 - (((r.x1 - e).toNat : Nat) : Int) = e + 1 := by omega
    rw [e1] at hg
    have hqv : q v (e + 1) = 0 := by
      obtain ⟨-, -, -, -, hsides⟩ := hcol e (by omega) he
      obtain ⟨req, hst, -⟩ := hsides v hv
      rw [freeOn_in (by omega) (Int.le_refl _)] at hst
      rcases hst with ⟨hn, -⟩ | ⟨-, hf, -⟩ | ⟨-, -, -, h0, -⟩
      · exact absurd (hI.2.1 e hI.1 (Int.le_refl _)).2 hn
      · cases hf
      · exact h0
    have he' : neighbor (e, r.y) .east = (e + 1, r.y) := rfl
    rw [← he'] at hg ⊢
    have := AHolds.fsuf_end hv hg (hI.2.1 e hI.1 (Int.le_refl _)).1
      (hI.2.1 e hI.1 (Int.le_refl _)).2 hI.2.2.2 (by rw [qOn_eq hv]; exact hqv)
    rw [qOn_eq (isVert_opposite hv)] at this
    exact this
  | succ n ih =>
    intro hn
    have hprev := ih (by omega)
    have e1 : e + 1 - ((n + 1 : Nat) : Int) + 1 = e + 1 - (n : Int) := by omega
    obtain ⟨hS, ht, hwest, heast, hsides⟩ := hcol (e + 1 - ((n + 1 : Nat) : Int)) (by omega)
      (by omega)
    obtain ⟨req, hst, ho⟩ := hsides v.opposite (isVert_opposite hv)
    rw [freeOn_opposite hv, e1] at hst
    rw [e1] at heast
    rw [← heast] at hprev
    have hn' : neighbor (e + 1 - ((n + 1 : Nat) : Int), r.y) .east = (e + 1 - (n : Int), r.y) := by
      show (e + 1 - ((n + 1 : Nat) : Int) + 1, r.y) = _
      rw [e1]
    rw [← hn'] at hprev
    have := AHolds.fsuf_step hprev hv hS (hI.2.1 _ (by omega) (by omega)).2 ht hst ho
    rw [hwest] at this
    exact this

/-- **The transitions of a scan whose interval `[s, e]` of common edges on the side `v` is
free**: the states read off the scan form a path of the message automaton. -/
theorem tr_of_scan (h : RowScanA T S frame r (freeOn v s e) ρ hc q) (hr : IsRowOf S r)
    (hv : IsVert v) (hI : IsIface S v r.y s e) (hs : r.x0 ≤ s) (he : e ≤ r.x1) {x : Int}
    (hx1 : s ≤ x) (hx2 : x ≤ e) :
    AHolds T S frame (.tr v (x, r.y) (pathOf s e hc (q v.opposite) x)
      (pathOf s e hc (q v.opposite) (x + 1)) ((ρ x).color v)) := by
  have hpre := fpre_of_scan h hr hv hI hs he (x - s).toNat (by omega)
  have e1 : s + (((x - s).toNat : Nat) : Int) = x := by omega
  rw [e1] at hpre
  have hsuf := fsuf_of_scan h hr hv hI hs he (e - x).toNat (by omega)
  have e2 : e + 1 - (((e - x).toNat : Nat) : Int) = x + 1 := by omega
  rw [e2] at hsuf
  obtain ⟨hS, ht, hwest, heast, hsides⟩ := h.2.2.2.2 x (by omega) (by omega)
  obtain ⟨req, hst, ho⟩ := hsides v.opposite (isVert_opposite hv)
  rw [freeOn_opposite hv] at hst
  rw [← heast] at hsuf
  refine AHolds.tr hv hpre hS (hI.2.1 x hx1 hx2).2 ht hwest hst ho hsuf ⟨fun hst' => ?_, fun hst' => ?_⟩
    ⟨fun hen => ?_, fun hen => ?_⟩
  · unfold pathOf
    rw [ite_eq_left (Or.inl (by
      apply Classical.byContradiction
      intro hlt
      exact iface_not_start hI (by omega) hx2 hst'))]
  · unfold pathOf
    rw [ite_eq_right (by
      intro hc'
      rcases hc' with hc' | hc'
      · have hxs : x = s := by omega
        subst hxs
        exact hst' hI.2.2.1
      · omega)]
  · unfold pathOf
    rw [ite_eq_left (Or.inr (by
      apply Classical.byContradiction
      intro hlt
      exact iface_not_end hI hx1 (by omega) hen))]
  · unfold pathOf
    rw [heast, ite_eq_right (by
      intro hc'
      rcases hc' with hc' | hc'
      · omega
      · have hxe : x = e := by omega
        subst hxe
        exact hen hI.2.2.2)]

end Build

end Tiling.Wang4
