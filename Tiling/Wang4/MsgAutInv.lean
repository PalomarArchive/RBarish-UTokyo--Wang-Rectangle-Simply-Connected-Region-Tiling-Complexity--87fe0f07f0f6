module

public import Tiling.Wang4.MsgAutRel
import Lean.Elab.Tactic.Omega

/-!
# Messages as layered automata: from facts to scans

Every fact comes from a scan: a checked prefix `gpre` from a scan of the columns from a west end
of a row (`gpreSem_of_holds`), a checked suffix `gsuf` from a scan to an east end
(`gsufSem_of_holds`), and the free prefixes and suffixes from scans whose common edges on the
side `v` are free from the start of the interval, or up to its end (`fpreSem_of_holds`,
`fsufSem_of_holds`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo

section Inv

variable {T : List WangTile} {S : Cell → Prop} {frame : Cell → Side → Nat}

theorem ColA.congr {fr fr' : Side → Int → Bool} {ρ ρ' : Int → WangTile} {hc hc' : Int → Nat}
    {q q' : Side → Int → Nat} {y x : Int} (h : ColA T S frame fr ρ hc q y x) (e1 : ρ' x = ρ x)
    (e2 : hc' x = hc x) (e3 : hc' (x + 1) = hc (x + 1)) (e4 : ∀ u, q' u x = q u x)
    (e5 : ∀ u, q' u (x + 1) = q u (x + 1)) (e6 : ∀ u, fr' u x = fr u x) :
    ColA T S frame fr' ρ' hc' q' y x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, e1 ▸ h2, ?_, ?_, fun u hu => ?_⟩
  · rw [e1, e2]; exact h3
  · rw [e1, e3]; exact h4
  · rw [e1, e4, e5, e6]; exact h5 u hu

/-- A column of a scan from its tile, its colors and its two steps. -/
theorem colA_mk {fr : Side → Int → Bool} {ρ : Int → WangTile} {hc : Int → Nat}
    {q : Side → Int → Nat} {y x : Int} {t : WangTile} {qN qS qN' qS' : Nat}
    {rN rS : Option ADesc} (hS : S (x, y)) (hρ : ρ x = t) (ht : t ∈ T) (h1 : hc x = t.west)
    (h2 : hc (x + 1) = t.east) (f1 : q .north x = qN) (f2 : q .south x = qS)
    (f3 : q .north (x + 1) = qN') (f4 : q .south (x + 1) = qS')
    (sN : SideStep S frame .north (x, y) (fr .north x) qN t.north qN' rN)
    (sS : SideStep S frame .south (x, y) (fr .south x) qS t.south qS' rS)
    (oN : ∀ d, rN = some d → AHolds T S frame d) (oS : ∀ d, rS = some d → AHolds T S frame d) :
    ColA T S frame fr ρ hc q y x := by
  refine ⟨hS, hρ ▸ ht, by rw [hρ, h1], by rw [hρ, h2], fun u hu => ?_⟩
  rcases hu with rfl | rfl
  · exact ⟨rN, by rw [hρ, f1, f3]; exact sN, oN⟩
  · exact ⟨rS, by rw [hρ, f2, f4]; exact sS, oS⟩

/-- A column of a scan with the side `v` free and a step on the other side. -/
theorem colA_free {fr : Side → Int → Bool} {ρ : Int → WangTile} {hc : Int → Nat}
    {q : Side → Int → Nat} {y x : Int} {v : Side} (hv : IsVert v) {t : WangTile} {q0 q0' : Nat}
    {r : Option ADesc} (hS : S (x, y)) (hn : S (neighbor (x, y) v)) (hρ : ρ x = t) (ht : t ∈ T)
    (h1 : hc x = t.west) (h2 : hc (x + 1) = t.east) (fv : fr v x = true)
    (fw : fr v.opposite x = false) (g1 : q v x = 0) (g2 : q v (x + 1) = 0)
    (g3 : q v.opposite x = q0) (g4 : q v.opposite (x + 1) = q0')
    (sw : SideStep S frame v.opposite (x, y) false q0 (t.color v.opposite) q0' r)
    (o : ∀ d, r = some d → AHolds T S frame d) : ColA T S frame fr ρ hc q y x := by
  refine ⟨hS, hρ ▸ ht, by rw [hρ, h1], by rw [hρ, h2], fun u hu => ?_⟩
  rcases isVert_cases hv hu with rfl | rfl
  · refine ⟨none, ?_, fun d hd => by cases hd⟩
    rw [fv, g1, g2]
    exact Or.inr (Or.inr ⟨hn, rfl, rfl, rfl, rfl⟩)
  · exact ⟨r, by rw [fw, g3, g4, hρ]; exact sw, o⟩

theorem freeOn_congr {v u : Side} {s e e' x : Int} (h1 : x ≤ e) (h2 : x ≤ e') :
    freeOn v s e u x = freeOn v s e' u x := by
  unfold freeOn
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨a, b, by omega⟩
  · rintro ⟨a, b, c⟩; exact ⟨a, b, by omega⟩

theorem freeOn_congr' {v u : Side} {s s' e x : Int} (h1 : s ≤ x) (h2 : s' ≤ x) :
    freeOn v s e u x = freeOn v s' e u x := by
  unfold freeOn
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨a, by omega, c⟩
  · rintro ⟨a, b, c⟩; exact ⟨a, by omega, c⟩

/-! ## The meaning of the facts -/

/-- The meaning of a checked prefix: a checked scan from a west end. -/
def GPreSem (T : List WangTile) (S : Cell → Prop) (frame : Cell → Side → Nat) : ADesc → Prop
  | .gpre c qN qS a => ∃ xa : Int, ∃ ρ : Int → WangTile, ∃ hc : Int → Nat,
      ∃ q : Side → Int → Nat, xa ≤ c.1 ∧ ¬ S (xa - 1, c.2) ∧ hc xa = frame (xa, c.2) .west ∧
      (∀ u, IsVert u → q u xa = 0) ∧
      (∀ x, xa ≤ x → x < c.1 → ColA T S frame (fun _ _ => false) ρ hc q c.2 x) ∧
      hc c.1 = a ∧ q .north c.1 = qN ∧ q .south c.1 = qS
  | _ => True

/-- The meaning of a checked suffix: a checked scan to an east end. -/
def GSufSem (T : List WangTile) (S : Cell → Prop) (frame : Cell → Side → Nat) : ADesc → Prop
  | .gsuf c qN qS a => ∃ xb : Int, ∃ ρ : Int → WangTile, ∃ hc : Int → Nat,
      ∃ q : Side → Int → Nat, c.1 ≤ xb ∧ ¬ S (xb, c.2) ∧ S (xb - 1, c.2) ∧
      hc xb = frame (xb - 1, c.2) .east ∧ (∀ u, IsVert u → q u xb = 0) ∧
      (∀ x, c.1 ≤ x → x < xb → ColA T S frame (fun _ _ => false) ρ hc q c.2 x) ∧
      hc c.1 = a ∧ q .north c.1 = qN ∧ q .south c.1 = qS
  | _ => True

/-- The meaning of a free prefix: a scan from a west end whose common edges on the side `v`
are free from the start `s` of the interval that contains the column of the fact. -/
def FPreSem (T : List WangTile) (S : Cell → Prop) (frame : Cell → Side → Nat) : ADesc → Prop
  | .fpre v c q0 a => ∃ xa s : Int, ∃ ρ : Int → WangTile, ∃ hc : Int → Nat,
      ∃ q : Side → Int → Nat, xa ≤ s ∧ s ≤ c.1 ∧ ¬ S (xa - 1, c.2) ∧
      hc xa = frame (xa, c.2) .west ∧ (∀ u, IsVert u → q u xa = 0) ∧
      (∀ x, xa ≤ x → x < c.1 → ColA T S frame (freeOn v s (c.1 - 1)) ρ hc q c.2 x) ∧
      hc c.1 = a ∧ q v c.1 = 0 ∧ q v.opposite c.1 = q0 ∧ IStart S v (s, c.2) ∧
      (∀ x, s ≤ x → x ≤ c.1 → S (x, c.2) ∧ S (neighbor (x, c.2) v))
  | _ => True

/-- The meaning of a free suffix: a scan to an east end whose common edges on the side `v`
are free up to the end `e` of the interval. -/
def FSufSem (T : List WangTile) (S : Cell → Prop) (frame : Cell → Side → Nat) : ADesc → Prop
  | .fsuf v d q0 a => ∃ xb e : Int, ∃ ρ : Int → WangTile, ∃ hc : Int → Nat,
      ∃ q : Side → Int → Nat, d.1 ≤ e + 1 ∧ e + 1 ≤ xb ∧ ¬ S (xb, d.2) ∧ S (xb - 1, d.2) ∧
      hc xb = frame (xb - 1, d.2) .east ∧ (∀ u, IsVert u → q u xb = 0) ∧
      (∀ x, d.1 ≤ x → x < xb → ColA T S frame (freeOn v d.1 e) ρ hc q d.2 x) ∧
      hc d.1 = a ∧ q v d.1 = 0 ∧ q v.opposite d.1 = q0 ∧ IEnd S v (e, d.2) ∧
      S (e, d.2) ∧ S (neighbor (e, d.2) v) ∧
      (∀ x, d.1 ≤ x → x ≤ e → S (x, d.2) ∧ S (neighbor (x, d.2) v))
  | _ => True

/-- **A checked prefix comes from a scan.** -/
theorem gpreSem_of_holds {d : ADesc} (h : AHolds T S frame d) : GPreSem T S frame d := by
  induction h with
  | @gpre_start c hc hw =>
    dsimp only [GPreSem]
    exact ⟨c.1, fun _ => default, fun _ => frame c .west, fun _ _ => 0, Int.le_refl _, hw, rfl,
      fun _ _ => rfl, fun x h1 h2 => absurd h2 (by omega), rfl, rfl, rfl⟩
  | @gpre_step c qN qS a qN' qS' t rN rS _ hc ht hw sN sS oN oS ih _ _ =>
    dsimp only [GPreSem, neighbor] at ih ⊢
    obtain ⟨xa, ρ, hcol, q, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
    refine ⟨xa, fun x => if x = c.1 then t else ρ x,
      fun x => if x = c.1 + 1 then t.east else hcol x,
      fun u x => if x = c.1 + 1 then qOn u qN' qS' else q u x, by omega, h2, ?_, ?_, ?_,
      by simp, by simp [qOn], by simp [qOn]⟩
    · dsimp only; rw [ite_eq_right (by omega)]; exact h3
    · intro u hu
      dsimp only
      rw [ite_eq_right (by omega)]
      exact h4 u hu
    · intro x hx1 hx2
      by_cases hx : x = c.1
      · rw [hx]
        exact colA_mk hc (by simp) ht (by rw [ite_eq_right (by omega), h6, hw]) (by simp)
          (by rw [ite_eq_right (by omega), h7]) (by rw [ite_eq_right (by omega), h8])
          (by simp [qOn]) (by simp [qOn]) sN sS oN oS
      · exact (h5 x hx1 (by omega)).congr (by rw [ite_eq_right hx])
          (by rw [ite_eq_right (by omega)]) (by rw [ite_eq_right (by omega)])
          (fun u => by rw [ite_eq_right (by omega)]) (fun u => by rw [ite_eq_right (by omega)])
          (fun u => rfl)
  | gsuf_end => trivial
  | gsuf_step => trivial
  | fpre_start => trivial
  | fpre_step => trivial
  | fsuf_end => trivial
  | fsuf_step => trivial
  | tr => trivial

/-- **A checked suffix comes from a scan.** -/
theorem gsufSem_of_holds {d : ADesc} (h : AHolds T S frame d) : GSufSem T S frame d := by
  induction h with
  | gpre_start => trivial
  | gpre_step => trivial
  | @gsuf_end c hc hw =>
    dsimp only [GSufSem]
    exact ⟨c.1, fun _ => default, fun _ => frame (neighbor c .west) .east, fun _ _ => 0,
      Int.le_refl _, hc, hw, rfl, fun _ _ => rfl, fun x h1 h2 => absurd h2 (by omega), rfl, rfl,
      rfl⟩
  | @gsuf_step c qN qS qN' qS' t rN rS _ hc ht sN sS oN oS ih _ _ =>
    dsimp only [GSufSem, neighbor] at ih ⊢
    obtain ⟨xb, ρ, hcol, q, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih
    refine ⟨xb, fun x => if x = c.1 then t else ρ x,
      fun x => if x = c.1 then t.west else hcol x,
      fun u x => if x = c.1 then qOn u qN qS else q u x, by omega, h2, h3, ?_, ?_, ?_,
      by simp, by simp [qOn], by simp [qOn]⟩
    · dsimp only; rw [ite_eq_right (by omega)]; exact h4
    · intro u hu
      dsimp only
      rw [ite_eq_right (by omega)]
      exact h5 u hu
    · intro x hx1 hx2
      by_cases hx : x = c.1
      · rw [hx]
        exact colA_mk hc (by simp) ht (by simp) (by rw [ite_eq_right (by omega), h7])
          (by simp [qOn]) (by simp [qOn]) (by rw [ite_eq_right (by omega), h8])
          (by rw [ite_eq_right (by omega), h9]) sN sS oN oS
      · exact (h6 x (by omega) hx2).congr (by rw [ite_eq_right hx]) (by rw [ite_eq_right hx])
          (by rw [ite_eq_right (by omega)]) (fun u => by rw [ite_eq_right hx])
          (fun u => by rw [ite_eq_right (by omega)]) (fun u => rfl)
  | fpre_start => trivial
  | fpre_step => trivial
  | fsuf_end => trivial
  | fsuf_step => trivial
  | tr => trivial

theorem both_of_not_iEnd {v : Side} {c : Cell} (h : ¬ IEnd S v c) :
    S (neighbor c .east) ∧ S (neighbor (neighbor c .east) v) :=
  ⟨Classical.byContradiction fun h1 => h (Or.inl h1),
    Classical.byContradiction fun h2 => h (Or.inr h2)⟩

/-- **A free prefix comes from a scan.** -/
theorem fpreSem_of_holds {d : ADesc} (h : AHolds T S frame d) : FPreSem T S frame d := by
  induction h with
  | @fpre_start v c qN qS a hv h hc hn hst h0 =>
    have hg := gpreSem_of_holds h
    dsimp only [GPreSem] at hg
    obtain ⟨xa, ρ, hcol, q, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hg
    dsimp only [FPreSem]
    refine ⟨xa, c.1, ρ, hcol, q, h1, Int.le_refl _, h2, h3, h4, fun x a b =>
      (h5 x a b).congr rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
        (fun u => freeOn_out (Or.inl b)), h6, ?_, ?_, hst, fun x a b => ?_⟩
    · rw [← qOn_eq (q := q) hv c.1, h7, h8]; exact h0
    · rw [← qOn_eq (q := q) (isVert_opposite hv) c.1, h7, h8]
    · have hx : x = c.1 := by omega
      rw [hx]
      exact ⟨hc, hn⟩
  | @fpre_step v c q a q' t r _ hv hc hn hne ht hw sw o ih _ =>
    dsimp only [FPreSem, neighbor] at ih ⊢
    obtain ⟨xa, s0, ρ, hcol, qq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := ih
    have hboth := both_of_not_iEnd hne
    refine ⟨xa, s0, fun x => if x = c.1 then t else ρ x,
      fun x => if x = c.1 + 1 then t.east else hcol x,
      fun u x => if x = c.1 + 1 then (if u = v then 0 else q') else qq u x, h1, by omega, h3,
      ?_, ?_, ?_, by simp, by simp, ?_, h10, fun x a b => ?_⟩
    · dsimp only; rw [ite_eq_right (by omega)]; exact h4
    · intro u hu
      dsimp only
      rw [ite_eq_right (by omega)]
      exact h5 u hu
    · intro x hx1 hx2
      by_cases hx : x = c.1
      · rw [hx]
        exact colA_free hv hc hn (by simp) ht (by rw [ite_eq_right (by omega), h7, hw])
          (by simp) (freeOn_in (by omega) (by omega)) (freeOn_opposite hv _ _ _)
          (by rw [ite_eq_right (by omega), h8]) (by simp) (by rw [ite_eq_right (by omega), h9])
          (by rw [ite_eq_left rfl, ite_eq_right (vert_opposite_ne hv)]) sw o
      · exact (h6 x hx1 (by omega)).congr (by rw [ite_eq_right hx])
          (by rw [ite_eq_right (by omega)]) (by rw [ite_eq_right (by omega)])
          (fun u => by rw [ite_eq_right (by omega)]) (fun u => by rw [ite_eq_right (by omega)])
          (fun u => freeOn_congr (by omega) (by omega))
    · dsimp only
      rw [ite_eq_left rfl, ite_eq_right (vert_opposite_ne hv)]
    · by_cases hx : x = c.1 + 1
      · rw [hx]
        exact hboth
      · exact h11 x a (by omega)
  | gpre_start => trivial
  | gpre_step => trivial
  | gsuf_end => trivial
  | gsuf_step => trivial
  | fsuf_end => trivial
  | fsuf_step => trivial
  | tr => trivial

/-- **A free suffix comes from a scan.** -/
theorem fsufSem_of_holds {d : ADesc} (h : AHolds T S frame d) : FSufSem T S frame d := by
  induction h with
  | @fsuf_end v c qN qS a hv h hc hn he h0 =>
    have hg := gsufSem_of_holds h
    dsimp only [GSufSem, neighbor] at hg
    obtain ⟨xb, ρ, hcol, q, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hg
    dsimp only [FSufSem, neighbor]
    refine ⟨xb, c.1, ρ, hcol, q, by omega, h1, h2, h3, h4, h5, fun x a b =>
      (h6 x a b).congr rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
        (fun u => freeOn_out (Or.inr (by omega))), h7, ?_, ?_, he, hc, hn,
      fun x a b => absurd b (by omega)⟩
    · rw [← qOn_eq (q := q) hv (c.1 + 1), h8, h9]; exact h0
    · rw [← qOn_eq (q := q) (isVert_opposite hv) (c.1 + 1), h8, h9]
  | @fsuf_step v c q q' t r _ hv hc hn ht sw o ih _ =>
    dsimp only [FSufSem, neighbor] at ih ⊢
    obtain ⟨xb, e, ρ, hcol, qq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
      ih
    refine ⟨xb, e, fun x => if x = c.1 then t else ρ x,
      fun x => if x = c.1 then t.west else hcol x,
      fun u x => if x = c.1 then (if u = v then 0 else q) else qq u x, by omega, h2, h3, h4,
      ?_, ?_, ?_, by simp, by simp, ?_, h11, h12, h13, fun x a b => ?_⟩
    · dsimp only; rw [ite_eq_right (by omega)]; exact h5
    · intro u hu
      dsimp only
      rw [ite_eq_right (by omega)]
      exact h6 u hu
    · intro x hx1 hx2
      by_cases hx : x = c.1
      · rw [hx]
        exact colA_free hv hc hn (by simp) ht (by simp) (by rw [ite_eq_right (by omega), h8])
          (freeOn_in (Int.le_refl _) (by omega)) (freeOn_opposite hv _ _ _) (by simp)
          (by rw [ite_eq_right (by omega), h9])
          (by rw [ite_eq_left rfl, ite_eq_right (vert_opposite_ne hv)])
          (by rw [ite_eq_right (by omega), h10]) sw o
      · exact (h7 x (by omega) hx2).congr (by rw [ite_eq_right hx]) (by rw [ite_eq_right hx])
          (by rw [ite_eq_right (by omega)]) (fun u => by rw [ite_eq_right hx])
          (fun u => by rw [ite_eq_right (by omega)])
          (fun u => freeOn_congr' (by omega) (by omega))
    · dsimp only
      rw [ite_eq_left rfl, ite_eq_right (vert_opposite_ne hv)]
    · by_cases hx : x = c.1
      · rw [hx]
        exact ⟨hc, hn⟩
      · exact h14 x (by omega) b
  | gpre_start => trivial
  | gpre_step => trivial
  | gsuf_end => trivial
  | gsuf_step => trivial
  | fpre_start => trivial
  | fpre_step => trivial
  | tr => trivial

end Inv

end Tiling.Wang4
