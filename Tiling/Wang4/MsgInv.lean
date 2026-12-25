module

public import Tiling.Wang4.MsgRel
import Lean.Elab.Tactic.Omega

/-!
# Messages of special-column words: from facts to scans

Every fact of the algorithm comes from a scan. A fact `pre c a fN fS` comes from a scan of the
columns of the row of `c` from the west end of the row to `c` (`preSem_of_holds`), and a fact
`suf c a fN fS` from a scan from `c` to the east end of the row (`sufSem_of_holds`). Gluing a
prefix and a suffix at the column of a message gives a scan of the whole row in which every
requirement holds except the requirement of the column of the message on the side of the
receiving row (`rowScan_of_key`, `rowScan_of_zero`); an accepted row has a scan in which every
requirement holds (`rowScan_of_accept`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo

section Inv

variable {T : List WangTile} {γ : Nat} {S : Cell → Prop} {frame : Cell → Side → Nat}

theorem ColOK.congr {ρ ρ' : Int → WangTile} {hc hc' : Int → Nat} {fl fl' : Side → Int → Bool}
    {y x : Int} (h : ColOK T γ S frame ρ hc fl y x) (e1 : ρ' x = ρ x) (e2 : hc' x = hc x)
    (e3 : hc' (x + 1) = hc (x + 1)) (e4 : ∀ v, fl' v x = fl v x)
    (e5 : ∀ v, fl' v (x + 1) = fl v (x + 1)) : ColOK T γ S frame ρ' hc' fl' y x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, e1 ▸ h2, ?_, ?_, fun v hv => ?_⟩
  · rw [e1, e2]; exact h3
  · rw [e1, e3]; exact h4
  · rw [e1, e4, e5]; exact h5 v hv

/-- A column of a scan from its tile, its colors, its flags and its two steps. -/
theorem colOK_mk {ρ : Int → WangTile} {hc : Int → Nat} {fl : Side → Int → Bool} {y x : Int}
    {t : WangTile} {fN fS fN' fS' : Bool} {rN rS : Option MDesc}
    (hS : S (x, y)) (hρ : ρ x = t) (ht : t ∈ T) (h1 : hc x = t.west) (h2 : hc (x + 1) = t.east)
    (f1 : fl .north x = fN) (f2 : fl .south x = fS) (f3 : fl .north (x + 1) = fN')
    (f4 : fl .south (x + 1) = fS')
    (sN : StepCore γ S frame .north (x, y) fN t.north fN' rN)
    (sS : StepCore γ S frame .south (x, y) fS t.south fS' rS)
    (qN : ∀ d, rN = some d → Holds T γ S frame d) (qS : ∀ d, rS = some d → Holds T γ S frame d) :
    ColOK T γ S frame ρ hc fl y x := by
  refine ⟨hS, hρ ▸ ht, by rw [hρ, h1], by rw [hρ, h2], fun v hv => ?_⟩
  rcases hv with rfl | rfl
  · exact ⟨rN, by rw [hρ, f1, f3]; exact sN, qN⟩
  · exact ⟨rS, by rw [hρ, f2, f4]; exact sS, qS⟩

/-- The meaning of a fact `pre`: a scan of the columns of the line from a west end of a row
up to the column of the fact. -/
def PreSem (T : List WangTile) (γ : Nat) (S : Cell → Prop) (frame : Cell → Side → Nat) :
    MDesc → Prop
  | .pre c a fN fS => ∃ xa : Int, ∃ ρ : Int → WangTile, ∃ hc : Int → Nat,
      ∃ fl : Side → Int → Bool, xa ≤ c.1 ∧ ¬ S (xa - 1, c.2) ∧ hc xa = frame (xa, c.2) .west ∧
      (∀ v, IsVert v → fl v xa = false) ∧
      (∀ x, xa ≤ x → x < c.1 → ColOK T γ S frame ρ hc fl c.2 x) ∧
      hc c.1 = a ∧ fl .north c.1 = fN ∧ fl .south c.1 = fS
  | _ => True

/-- The meaning of a fact `suf`: a scan of the columns of the line from the column of the fact
to an east end of a row. -/
def SufSem (T : List WangTile) (γ : Nat) (S : Cell → Prop) (frame : Cell → Side → Nat) :
    MDesc → Prop
  | .suf c a fN fS => ∃ xb : Int, ∃ ρ : Int → WangTile, ∃ hc : Int → Nat,
      ∃ fl : Side → Int → Bool, c.1 ≤ xb ∧ ¬ S (xb, c.2) ∧ S (xb - 1, c.2) ∧
      hc xb = frame (xb - 1, c.2) .east ∧ (∀ v, IsVert v → fl v xb = false) ∧
      (∀ x, c.1 ≤ x → x < xb → ColOK T γ S frame ρ hc fl c.2 x) ∧
      hc c.1 = a ∧ fl .north c.1 = fN ∧ fl .south c.1 = fS
  | _ => True

/-- **A fact `pre` comes from a scan.** -/
theorem preSem_of_holds {d : MDesc} (h : Holds T γ S frame d) : PreSem T γ S frame d := by
  induction h with
  | @pre_start c hc hw =>
    dsimp only [PreSem]
    exact ⟨c.1, fun _ => default, fun _ => frame c .west, fun _ _ => false, Int.le_refl _, hw,
      rfl, fun _ _ => rfl, fun x h1 h2 => absurd h2 (by omega), rfl, rfl, rfl⟩
  | @pre_step c a fN fS fN' fS' t rN rS _ hc ht hw hN hS qN qS ih _ _ =>
    dsimp only [PreSem, neighbor] at ih ⊢
    obtain ⟨xa, ρ, hcol, fl, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
    refine ⟨xa, fun x => if x = c.1 then t else ρ x,
      fun x => if x = c.1 + 1 then t.east else hcol x,
      fun v x => if x = c.1 + 1 then flagOn v fN' fS' else fl v x, by omega, h2, ?_, ?_, ?_,
      by simp, by simp [flagOn], by simp [flagOn]⟩
    · dsimp only
      rw [ite_eq_right (by omega)]
      exact h3
    · intro v hv
      dsimp only
      rw [ite_eq_right (by omega)]
      exact h4 v hv
    · intro x hx1 hx2
      by_cases hx : x = c.1
      · rw [hx]
        exact colOK_mk hc (by simp) ht (by rw [ite_eq_right (by omega), h6, hw])
          (by simp) (by rw [ite_eq_right (by omega), h7])
          (by rw [ite_eq_right (by omega), h8]) (by simp [flagOn])
          (by simp [flagOn]) hN hS qN qS
      · exact (h5 x hx1 (by omega)).congr (by rw [ite_eq_right hx])
          (by rw [ite_eq_right (by omega)])
          (by rw [ite_eq_right (by omega)])
          (fun v => by rw [ite_eq_right (by omega)])
          (fun v => by rw [ite_eq_right (by omega)])
  | suf_end => trivial
  | suf_step => trivial
  | key => trivial
  | zero => trivial

/-- **A fact `suf` comes from a scan.** -/
theorem sufSem_of_holds {d : MDesc} (h : Holds T γ S frame d) : SufSem T γ S frame d := by
  induction h with
  | pre_start => trivial
  | pre_step => trivial
  | @suf_end c hc hw =>
    dsimp only [SufSem]
    exact ⟨c.1, fun _ => default, fun _ => frame (neighbor c .west) .east, fun _ _ => false,
      Int.le_refl _, hc, hw, rfl, fun _ _ => rfl, fun x h1 h2 => absurd h2 (by omega), rfl,
      rfl, rfl⟩
  | @suf_step c fN fS fN' fS' t rN rS _ hc ht hN hS qN qS ih _ _ =>
    dsimp only [SufSem, neighbor] at ih ⊢
    obtain ⟨xb, ρ, hcol, fl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih
    refine ⟨xb, fun x => if x = c.1 then t else ρ x,
      fun x => if x = c.1 then t.west else hcol x,
      fun v x => if x = c.1 then flagOn v fN fS else fl v x, by omega, h2, h3, ?_, ?_, ?_,
      by simp, by simp [flagOn], by simp [flagOn]⟩
    · dsimp only
      rw [ite_eq_right (by omega)]
      exact h4
    · intro v hv
      dsimp only
      rw [ite_eq_right (by omega)]
      exact h5 v hv
    · intro x hx1 hx2
      by_cases hx : x = c.1
      · rw [hx]
        exact colOK_mk hc (by simp) ht (by simp) (by rw [ite_eq_right (by omega), h7])
          (by simp [flagOn]) (by simp [flagOn])
          (by rw [ite_eq_right (by omega), h8])
          (by rw [ite_eq_right (by omega), h9]) hN hS qN qS
      · exact (h6 x (by omega) hx2).congr (by rw [ite_eq_right hx])
          (by rw [ite_eq_right hx])
          (by rw [ite_eq_right (by omega)])
          (fun v => by rw [ite_eq_right hx])
          (fun v => by rw [ite_eq_right (by omega)])
  | key => trivial
  | zero => trivial

/-! ## Scans of whole rows -/

theorem clause_of_colOK {ρ : Int → WangTile} {hc : Int → Nat} {fl : Side → Int → Bool}
    {y x : Int} {ex : Option (Side × Int)} (h : ColOK T γ S frame ρ hc fl y x) :
    ρ x ∈ T ∧ (ρ x).west = hc x ∧ (ρ x).east = hc (x + 1) ∧
      ∀ v, IsVert v → ∃ req, StepCore γ S frame v (x, y) (fl v x) ((ρ x).color v)
        (fl v (x + 1)) req ∧ (ex = some (v, x) ∨ ∀ d, req = some d → Holds T γ S frame d) := by
  obtain ⟨-, h2, h3, h4, h5⟩ := h
  refine ⟨h2, h3, h4, fun v hv => ?_⟩
  obtain ⟨req, hs, hq⟩ := h5 v hv
  exact ⟨req, hs, Or.inr hq⟩

/-- A scan that starts after a cell outside the set and passes the column `k` of a row starts
at the west end of the row. -/
theorem row_x0_eq {r : Row} (hr : IsRowOf S r) {xa k : Int} (hk0 : r.x0 ≤ k)
    (hk1 : k ≤ r.x1 + 1) (hxa : xa ≤ k) (hout : ¬ S (xa - 1, r.y))
    (hin : ∀ x, xa ≤ x → x < k → S (x, r.y)) : xa = r.x0 := by
  apply Classical.byContradiction
  intro hne
  rcases Int.lt_or_gt_of_ne hne with h | h
  · exact hr.not_mem_left (c := (r.x0 - 1, r.y)) rfl rfl (hin _ (by omega) (by omega))
  · exact hout (hr.mem' rfl (by show r.x0 ≤ xa - 1; omega) (by show xa - 1 ≤ r.x1; omega))

/-- A scan that ends before a cell outside the set and passes the column `k` of a row ends at
the east end of the row. -/
theorem row_x1_eq {r : Row} (hr : IsRowOf S r) {xb k : Int} (hk0 : r.x0 ≤ k)
    (hk1 : k ≤ r.x1 + 1) (hxb : k ≤ xb) (hout : ¬ S (xb, r.y))
    (hin : ∀ x, k ≤ x → x < xb → S (x, r.y)) : xb = r.x1 + 1 := by
  apply Classical.byContradiction
  intro hne
  rcases Int.lt_or_gt_of_ne hne with h | h
  · exact hout (hr.mem' rfl (by show r.x0 ≤ xb; omega) (by show xb ≤ r.x1; omega))
  · exact hr.not_mem_right (c := (r.x1 + 1, r.y)) rfl rfl (hin _ (by omega) (by omega))

/-- **An accepted row has a scan** in which every requirement holds. -/
theorem rowScan_of_accept {r : Row} (hr : IsRowOf S r) (h : AcceptRow T γ S frame r) :
    ∃ ρ hc fl, RowScan T γ S frame r none ρ hc fl := by
  have hs := sufSem_of_holds h
  dsimp only [SufSem] at hs
  obtain ⟨xb, ρ, hcol, fl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hs
  have hx0 := hr.1
  have hS0 : S (r.x0, r.y) := hr.mem' rfl (Int.le_refl _) hx0
  have hlt : r.x0 < xb := by
    rcases Int.lt_or_eq_of_le h1 with h | h
    · exact h
    · exfalso
      rw [← h] at h2
      exact h2 hS0
  have hxb : xb = r.x1 + 1 := row_x1_eq hr (k := r.x0) (Int.le_refl _) (by omega) h1 h2
    (fun x a1 a2 => (h6 x a1 a2).1)
  subst hxb
  refine ⟨ρ, hcol, fl, h7, ?_, fun v hv => ?_, h5, fun x a1 a2 => clause_of_colOK (h6 x a1 (by omega))⟩
  · rw [h4, Int.add_sub_cancel]
  · rcases hv with rfl | rfl
    · exact h8
    · exact h9

/-- Gluing a scan of the columns before `k`, a tile on the column `k` and a scan of the columns
after `k` gives a scan of the row, in which the requirement on the side `v` of `k` is not
checked. -/
theorem rowScan_glue {r : Row} {v : Side} (hv : IsVert v) {k : Int}
    {ρ1 ρ2 : Int → WangTile} {hc1 hc2 : Int → Nat} {fl1 fl2 : Side → Int → Bool} {t : WangTile}
    {fN fS fN' fS' : Bool} {req reqv : Option MDesc}
    (a3 : hc1 r.x0 = frame (r.x0, r.y) .west) (a4 : ∀ w, IsVert w → fl1 w r.x0 = false)
    (a5 : ∀ x, r.x0 ≤ x → x < k → ColOK T γ S frame ρ1 hc1 fl1 r.y x)
    (a6 : hc1 k = t.west) (a7 : fl1 .north k = fN) (a8 : fl1 .south k = fS)
    (b4 : hc2 (r.x1 + 1) = frame (r.x1, r.y) .east) (b5 : ∀ w, IsVert w → fl2 w (r.x1 + 1) = false)
    (b6 : ∀ x, k + 1 ≤ x → x < r.x1 + 1 → ColOK T γ S frame ρ2 hc2 fl2 r.y x)
    (b7 : hc2 (k + 1) = t.east) (b8 : fl2 .north (k + 1) = fN') (b9 : fl2 .south (k + 1) = fS')
    (hk0 : r.x0 ≤ k) (hk1 : k ≤ r.x1) (ht : t ∈ T)
    (ho : StepCore γ S frame v.opposite (k, r.y) (flagOn v.opposite fN fS) (t.color v.opposite)
      (flagOn v.opposite fN' fS') req) (q : ∀ d, req = some d → Holds T γ S frame d)
    (hsv : StepCore γ S frame v (k, r.y) (flagOn v fN fS) (t.color v) (flagOn v fN' fS') reqv) :
    RowScan T γ S frame r (some (v, k)) (fun x => if x < k then ρ1 x else if x = k then t else ρ2 x)
      (fun x => if x ≤ k then hc1 x else hc2 x) (fun w x => if x ≤ k then fl1 w x else fl2 w x) := by
  refine ⟨?_, ?_, fun w hw => ?_, fun w hw => ?_, fun x hx0 hx1 => ?_⟩
  · dsimp only; rw [ite_eq_left hk0]; exact a3
  · dsimp only; rw [ite_eq_right (by omega)]; exact b4
  · dsimp only; rw [ite_eq_left hk0]; exact a4 w hw
  · dsimp only; rw [ite_eq_right (by omega)]; exact b5 w hw
  · dsimp only
    rcases Int.lt_trichotomy x k with hx | hx | hx
    · have hcol : ColOK T γ S frame (fun x => if x < k then ρ1 x else if x = k then t else ρ2 x)
          (fun x => if x ≤ k then hc1 x else hc2 x) (fun w x => if x ≤ k then fl1 w x else fl2 w x)
          r.y x :=
        (a5 x hx0 hx).congr (by rw [ite_eq_left hx]) (by rw [ite_eq_left (by omega)])
          (by rw [ite_eq_left (by omega)]) (fun w => by rw [ite_eq_left (by omega)])
          (fun w => by rw [ite_eq_left (by omega)])
      exact clause_of_colOK hcol
    · subst hx
      have eρ : (if x < x then ρ1 x else if x = x then t else ρ2 x) = t := by
        rw [ite_eq_right (Int.lt_irrefl x), ite_eq_left rfl]
      have e1 : (if x ≤ x then hc1 x else hc2 x) = hc1 x := ite_eq_left (Int.le_refl x)
      have e2 : (if x + 1 ≤ x then hc1 (x + 1) else hc2 (x + 1)) = hc2 (x + 1) :=
        ite_eq_right (by omega)
      have f1 : ∀ w, (if x ≤ x then fl1 w x else fl2 w x) = fl1 w x :=
        fun w => ite_eq_left (Int.le_refl x)
      have f2 : ∀ w, (if x + 1 ≤ x then fl1 w (x + 1) else fl2 w (x + 1)) = fl2 w (x + 1) :=
        fun w => ite_eq_right (by omega)
      refine ⟨by rw [eρ]; exact ht, by rw [eρ, e1, a6], by rw [eρ, e2, b7], fun w hw => ?_⟩
      rw [eρ, f1, f2]
      rcases isVert_cases hv hw with rfl | rfl
      · refine ⟨reqv, ?_, Or.inl rfl⟩
        rw [← flagOn_eq (fl := fl1) hv x, a7, a8, ← flagOn_eq (fl := fl2) hv (x + 1), b8, b9]
        exact hsv
      · refine ⟨req, ?_, Or.inr q⟩
        rw [← flagOn_eq (fl := fl1) (isVert_opposite hv) x, a7, a8,
          ← flagOn_eq (fl := fl2) (isVert_opposite hv) (x + 1), b8, b9]
        exact ho
    · have hcol : ColOK T γ S frame (fun x => if x < k then ρ1 x else if x = k then t else ρ2 x)
          (fun x => if x ≤ k then hc1 x else hc2 x) (fun w x => if x ≤ k then fl1 w x else fl2 w x)
          r.y x :=
        (b6 x (by omega) (by omega)).congr
          (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
          (by rw [ite_eq_right (by omega)]) (by rw [ite_eq_right (by omega)])
          (fun w => by rw [ite_eq_right (by omega)]) (fun w => by rw [ite_eq_right (by omega)])
      exact clause_of_colOK hcol

/-- **A message with a special column comes from a scan of the sending row** in which every
requirement holds except the requirement of the special column on the side `v`. -/
theorem rowScan_of_key {v : Side} {c : Cell} (h : Holds T γ S frame (.key v c)) {r : Row}
    (hr : IsRowOf S r) (hcr : r.Mem c) :
    IsVert v ∧ S (neighbor c v) ∧ ∃ ρ hc fl, RowScan T γ S frame r (some (v, c.1)) ρ hc fl ∧
      fl v c.1 = false ∧ (ρ c.1).color v = 1 := by
  obtain ⟨cx, cy⟩ := c
  obtain ⟨hy, hk0, hk1⟩ := hcr
  simp only at hy hk0 hk1
  subst hy
  cases h with
  | @key _ _ a fN fS fN' fS' t req hv hc hn hp hf ht hw h1 ho q hf' hs =>
    have hpre := preSem_of_holds hp
    dsimp only [PreSem] at hpre
    obtain ⟨xa, ρ1, hc1, fl1, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hpre
    have hsuf := sufSem_of_holds hs
    dsimp only [SufSem, neighbor] at hsuf
    obtain ⟨xb, ρ2, hc2, fl2, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hsuf
    have hxa : xa = r.x0 := row_x0_eq hr hk0 (by omega) a1 a2 (fun x h1 h2 => (a5 x h1 h2).1)
    have hxb : xb = r.x1 + 1 := row_x1_eq hr (k := cx + 1) (by omega) (by omega) b1 b2
      (fun x h1 h2 => (b6 x h1 h2).1)
    subst hxa
    subst hxb
    refine ⟨hv, hn, _, _, _, rowScan_glue (reqv := some (.key v.opposite (neighbor (cx, r.y) v)))
      hv a3 a4 a5 (by rw [a6, hw]) a7 a8
      (by rw [b4, Int.add_sub_cancel]) b5 b6 b7 b8 b9 hk0 hk1 ht ho q ?_, ?_, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hn, hf, h1, hf', rfl⟩)))
    · dsimp only
      rw [ite_eq_left (Int.le_refl _), ← flagOn_eq (fl := fl1) hv cx, a7, a8]
      exact hf
    · dsimp only
      rw [ite_eq_right (Int.lt_irrefl _), ite_eq_left rfl]
      exact h1

/-- **A message of zeros comes from a scan of the sending row** in which every requirement
holds except the requirement of the last column of the common edges on the side `v`. -/
theorem rowScan_of_zero {v : Side} {c : Cell} (h : Holds T γ S frame (.zero v c)) {r : Row}
    (hr : IsRowOf S r) (hcr : r.Mem c) :
    IsVert v ∧ S (neighbor c v) ∧ IEnd S v c ∧
      ∃ ρ hc fl, RowScan T γ S frame r (some (v, c.1)) ρ hc fl ∧
        fl v c.1 = false ∧ (ρ c.1).color v = 0 := by
  obtain ⟨cx, cy⟩ := c
  obtain ⟨hy, hk0, hk1⟩ := hcr
  simp only at hy hk0 hk1
  subst hy
  cases h with
  | @zero _ _ a fN fS fN' fS' t req hv hc hn he hp hf ht hw h0 ho q hf' hs =>
    have hpre := preSem_of_holds hp
    dsimp only [PreSem] at hpre
    obtain ⟨xa, ρ1, hc1, fl1, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hpre
    have hsuf := sufSem_of_holds hs
    dsimp only [SufSem, neighbor] at hsuf
    obtain ⟨xb, ρ2, hc2, fl2, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hsuf
    have hxa : xa = r.x0 := row_x0_eq hr hk0 (by omega) a1 a2 (fun x h1 h2 => (a5 x h1 h2).1)
    have hxb : xb = r.x1 + 1 := row_x1_eq hr (k := cx + 1) (by omega) (by omega) b1 b2
      (fun x h1 h2 => (b6 x h1 h2).1)
    subst hxa
    subst hxb
    refine ⟨hv, hn, he, _, _, _,
      rowScan_glue (reqv := some (.zero v.opposite (neighbor (cx, r.y) v)))
      hv a3 a4 a5 (by rw [a6, hw]) a7 a8
      (by rw [b4, Int.add_sub_cancel]) b5 b6 b7 b8 b9 hk0 hk1 ht ho q ?_, ?_, ?_⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hn, hf, h0, he, hf', rfl⟩))
    · dsimp only
      rw [ite_eq_left (Int.le_refl _), ← flagOn_eq (fl := fl1) hv cx, a7, a8]
      exact hf
    · dsimp only
      rw [ite_eq_right (Int.lt_irrefl _), ite_eq_left rfl]
      exact h0

end Inv

end Tiling.Wang4
