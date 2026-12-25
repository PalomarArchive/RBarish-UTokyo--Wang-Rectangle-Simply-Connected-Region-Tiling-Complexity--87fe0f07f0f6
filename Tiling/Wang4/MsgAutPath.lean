module

public import Tiling.Wang4.MsgAutInv
import Lean.Elab.Tactic.Omega

/-!
# Messages as layered automata: from paths to scans

An accepted row has a checked scan (`rowScanA_of_accept`). A path of a message automaton, from
the initial to the final state, comes from a single scan of the sending row whose interval of
common edges with the receiving row is free and which shows the labels of the path there
(`rowScanA_of_path`).

The scan is assembled from the free prefix of the first transition, the tiles of the
transitions as long as the states of the path are not `0`, and the free suffix of the
transition into the first state `0`. As long as the states are not `0`, the state of the path
determines the state of the scan (`num_eq_succ`), so that consecutive transitions fit together.
The merged states `0` are handled by the condition `P0` on the tiles: every tile with the west
color `0` has the color `0` on its north, east and south side. Hence after a state `0` all
tiles have only zeros, and so do the labels of the path and the free suffix.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo

theorem num_eq_zero {a q : Nat} : num a q = 0 ↔ a = 0 := by
  unfold num
  by_cases h : a = 0
  · simp [h]
  · simp [h]

theorem num_eq_succ {a q a' q' : Nat} (ha : a ≤ 1) (ha' : a' ≤ 1) (h : num a q = num a' q')
    (hne : num a q ≠ 0) : a = 1 ∧ a' = 1 ∧ q = q' := by
  unfold num at h hne
  by_cases h1 : a = 0
  · simp [h1] at hne
  · by_cases h2 : a' = 0
    · simp [h1, h2] at h
    · simp only [h1, h2, ite_false] at h
      exact ⟨by omega, by omega, by omega⟩

/-- The least zero of a function on an interval whose last value is zero. -/
theorem exists_first_zero (f : Int → Nat) :
    ∀ n : Nat, ∀ a b : Int, b - a = n → f b = 0 →
      ∃ k, a ≤ k ∧ k ≤ b ∧ f k = 0 ∧ ∀ z, a ≤ z → z < k → f z ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro a b hab hb
    exact ⟨b, by omega, Int.le_refl _, hb, fun z h1 h2 => absurd h2 (by omega)⟩
  | succ n ih =>
    intro a b hab hb
    by_cases ha : f a = 0
    · exact ⟨a, Int.le_refl _, by omega, ha, fun z h1 h2 => absurd h2 (by omega)⟩
    · obtain ⟨k, h1, h2, h3, h4⟩ := ih (a + 1) b (by omega) hb
      refine ⟨k, by omega, h2, h3, fun z hz1 hz2 => ?_⟩
      by_cases hz : z = a
      · rw [hz]; exact ha
      · exact h4 z (by omega) hz2

section Path

variable {T : List WangTile} {S : Cell → Prop} {frame : Cell → Side → Nat}

/-- **An accepted row has a checked scan.** -/
theorem rowScanA_of_accept {r : Row} (hr : IsRowOf S r) (h : AcceptA T S frame r) :
    ∃ ρ hc q, RowScanA T S frame r (fun _ _ => false) ρ hc q := by
  have hs := gsufSem_of_holds h
  dsimp only [GSufSem] at hs
  obtain ⟨xb, ρ, hcol, q, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hs
  have hx0 := hr.1
  have hS0 : S (r.x0, r.y) := hr.mem' rfl (Int.le_refl _) hx0
  have hxb : xb = r.x1 + 1 := row_x1_eq hr (k := r.x0) (Int.le_refl _) (by omega) h1 h2
    (fun x a1 a2 => (h6 x a1 a2).1)
  subst hxb
  refine ⟨ρ, hcol, q, h7, ?_, fun u hu => ?_, h5, fun x a1 a2 => h6 x a1 (by omega)⟩
  · rw [h4, Int.add_sub_cancel]
  · rcases hu with rfl | rfl
    · exact h8
    · exact h9

/-- The inversion of a transition. -/
theorem tr_inv {v : Side} {c : Cell} {j j' bb : Nat} (h : AHolds T S frame (.tr v c j j' bb)) :
    ∃ q a q' : Nat, ∃ t : WangTile, ∃ r : Option ADesc, AHolds T S frame (.fpre v c q a) ∧
      t ∈ T ∧ t.west = a ∧ SideStep S frame v.opposite c false q (t.color v.opposite) q' r ∧
      (∀ d, r = some d → AHolds T S frame d) ∧
      AHolds T S frame (.fsuf v (neighbor c .east) q' t.east) ∧
      ((IStart S v c → j = 0) ∧ (¬ IStart S v c → j = num a q)) ∧
      ((IEnd S v c → j' = 0) ∧ (¬ IEnd S v c → j' = num t.east q')) ∧ bb = t.color v ∧
      S c ∧ S (neighbor c v) := by
  cases h with
  | tr hv hp hc hn ht hw sw o hf hj hj' =>
    exact ⟨_, _, _, _, _, hp, ht, hw, sw, o, hf, hj, hj', rfl, hc, hn⟩

/-- **A path of a message automaton comes from a scan** of the sending row whose interval of
common edges with the receiving row is free and shows the labels of the path. -/
theorem rowScanA_of_path (hbin : ∀ t ∈ T, IsBinary t)
    (hP0 : ∀ t ∈ T, t.west = 0 → t.north = 0 ∧ t.east = 0 ∧ t.south = 0)
    {c : Row} (hc : IsRowOf S c) {v : Side} (hv : IsVert v) {s e : Int}
    (hI : IsIface S v c.y s e) (hs : c.x0 ≤ s) (he : e ≤ c.x1) {js b : Int → Nat}
    (h1 : js (e + 1) = 0)
    (htr : ∀ x, s ≤ x → x ≤ e → AHolds T S frame (.tr v (x, c.y) (js x) (js (x + 1)) (b x))) :
    ∃ ρ hcol q, RowScanA T S frame c (freeOn v s e) ρ hcol q ∧
      ∀ x, s ≤ x → x ≤ e → (ρ x).color v = b x := by
  have hse := hI.1
  have hch : ∀ x : Int, ∃ d : Nat × Nat × Nat × WangTile × Option ADesc, s ≤ x → x ≤ e →
      AHolds T S frame (.fpre v (x, c.y) d.1 d.2.1) ∧ d.2.2.2.1 ∈ T ∧ d.2.2.2.1.west = d.2.1 ∧
      SideStep S frame v.opposite (x, c.y) false d.1 (d.2.2.2.1.color v.opposite) d.2.2.1
        d.2.2.2.2 ∧
      (∀ dd, d.2.2.2.2 = some dd → AHolds T S frame dd) ∧
      AHolds T S frame (.fsuf v (neighbor (x, c.y) .east) d.2.2.1 d.2.2.2.1.east) ∧
      ((IStart S v (x, c.y) → js x = 0) ∧ (¬ IStart S v (x, c.y) → js x = num d.2.1 d.1)) ∧
      ((IEnd S v (x, c.y) → js (x + 1) = 0) ∧
        (¬ IEnd S v (x, c.y) → js (x + 1) = num d.2.2.2.1.east d.2.2.1)) ∧
      b x = d.2.2.2.1.color v := by
    intro x
    by_cases hx : s ≤ x ∧ x ≤ e
    · obtain ⟨q, a, q', t, r, A1, A2, A3, A4, A5, A6, A7, A8, A9, -, -⟩ :=
        tr_inv (htr x hx.1 hx.2)
      exact ⟨(q, a, q', t, r), fun _ _ => ⟨A1, A2, A3, A4, A5, A6, A7, A8, A9⟩⟩
    · exact ⟨(0, 0, 0, default, none), fun h1 h2 => absurd ⟨h1, h2⟩ hx⟩
  obtain ⟨F, hF⟩ := Classical.axiomOfChoice hch
  -- the first state `0` after the start
  obtain ⟨k, hk1, hk2, hk0, hknz⟩ := exists_first_zero js (e + 1 - (s + 1)).toNat (s + 1)
    (e + 1) (by omega) h1
  have tbin : ∀ x, s ≤ x → x ≤ e → (F x).2.2.2.1.west ≤ 1 ∧ (F x).2.2.2.1.east ≤ 1 :=
    fun x a b' => ⟨(hbin _ (hF x a b').2.1).2.2.2, (hbin _ (hF x a b').2.1).2.1⟩
  -- consecutive transitions fit together while the states are not `0`
  have chain : ∀ x, s < x → x < k → (F x).2.1 = 1 ∧ (F (x - 1)).2.2.2.1.east = 1 ∧
      (F x).1 = (F (x - 1)).2.2.1 := by
    intro x hx1 hx2
    obtain ⟨-, -, B3, -, -, -, B7, -, -⟩ := hF x (by omega) (by omega)
    obtain ⟨-, -, -, -, -, -, -, C8, -⟩ := hF (x - 1) (by omega) (by omega)
    have hj := B7.2 (iface_not_start hI (by omega) (by omega))
    have hj' := C8.2 (iface_not_end hI (x := x - 1) (by omega) (by omega))
    rw [Int.sub_add_cancel] at hj'
    have hne : num (F x).2.1 (F x).1 ≠ 0 := by rw [← hj]; exact hknz x (by omega) hx2
    have ha : (F x).2.1 ≤ 1 := by rw [← B3]; exact (tbin x (by omega) (by omega)).1
    obtain ⟨r1, r2, r3⟩ := num_eq_succ ha (tbin (x - 1) (by omega) (by omega)).2
      (hj.symm.trans hj') hne
    exact ⟨r1, r2, r3⟩
  -- the states stay `0` after `k`, and the tiles there have only zeros
  have jzero : ∀ n : Nat, k + n ≤ e + 1 → js (k + n) = 0 := by
    intro n
    induction n with
    | zero => intro _; simpa using hk0
    | succ n ih =>
      intro hn
      have hz := ih (by omega)
      obtain ⟨-, B2, B3, -, -, -, B7, B8, -⟩ := hF (k + n) (by omega) (by omega)
      have hj := B7.2 (iface_not_start hI (by omega) (by omega))
      rw [hz] at hj
      have ha := num_eq_zero.mp hj.symm
      rw [← B3] at ha
      have hP := hP0 _ B2 ha
      have e1 : k + ((n + 1 : Nat) : Int) = k + (n : Int) + 1 := by omega
      rw [e1]
      by_cases hend : IEnd S v (k + n, c.y)
      · exact B8.1 hend
      · rw [B8.2 hend, hP.2.1]
        rfl
  have bzero : ∀ x, k ≤ x → x ≤ e → b x = 0 := by
    intro x hx1 hx2
    obtain ⟨-, B2, B3, -, -, -, B7, -, B9⟩ := hF x (by omega) hx2
    have hz := jzero (x - k).toNat (by omega)
    have e1 : k + (((x - k).toNat : Nat) : Int) = x := by omega
    rw [e1] at hz
    have hj := B7.2 (iface_not_start hI (by omega) hx2)
    rw [hz] at hj
    have ha := num_eq_zero.mp hj.symm
    rw [← B3] at ha
    have hP := hP0 _ B2 ha
    rw [B9]
    rcases hv with rfl | rfl
    · exact hP.1
    · exact hP.2.2
  -- the prefix
  obtain ⟨A1, -, A3, -, -, -, -, -, -⟩ := hF s (Int.le_refl _) hse
  have hpre := fpreSem_of_holds A1
  dsimp only [FPreSem] at hpre
  obtain ⟨xa, s0, ρ1, hc1, q1, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := hpre
  have hs0 : s0 = s := by
    apply Classical.byContradiction
    intro hne
    have := p11 (s - 1) (by omega) (by omega)
    rcases hI.2.2.1 with h | h
    · exact h this.1
    · exact h this.2
  have hxa : xa = c.x0 := row_x0_eq hc hs (by omega) (by omega) p3
    (fun x a b' => (p6 x a b').1)
  -- the suffix, from the transition into the first state `0`
  obtain ⟨-, -, -, -, -, D6, -, D8, -⟩ := hF (k - 1) (by omega) (by omega)
  have hsuf := fsufSem_of_holds D6
  dsimp only [FSufSem, neighbor] at hsuf
  rw [Int.sub_add_cancel] at hsuf
  obtain ⟨xb, e0, ρ2, hc2, q2, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14⟩ :=
    hsuf
  have he0 : e0 = e := by
    apply Classical.byContradiction
    intro hne
    rcases Int.lt_or_gt_of_ne hne with hlt | hgt
    · exact iface_not_end hI (x := e0) (by omega) hlt u11
    · have := u14 (e + 1) (by omega) (by omega)
      rcases hI.2.2.2 with h | h
      · exact h this.1
      · exact h this.2
  have hxb : xb = c.x1 + 1 := row_x1_eq hc (k := k) (by omega) (by omega) (by omega) u3
    (fun x a b' => (u7 x a b').1)
  have hc2k : k ≤ e → hc2 k = 0 := by
    intro hke
    have := D8.2 (iface_not_end hI (x := k - 1) (by omega) (by omega))
    rw [Int.sub_add_cancel, hk0] at this
    rw [u8]
    exact num_eq_zero.mp this.symm
  have sufzero : ∀ n : Nat, k + n ≤ e → hc2 (k + n) = 0 ∧ (ρ2 (k + n)).color v = 0 := by
    intro n
    induction n with
    | zero =>
      intro hn
      have hz : hc2 k = 0 := hc2k (by omega)
      have e1 : k + ((0 : Nat) : Int) = k := by omega
      rw [e1]
      obtain ⟨-, C2, C3, -, -⟩ := u7 k (Int.le_refl _) (by omega)
      have hP := hP0 _ C2 (by rw [C3, hz])
      refine ⟨hz, ?_⟩
      rcases hv with rfl | rfl
      · exact hP.1
      · exact hP.2.2
    | succ n ih =>
      intro hn
      have hz := (ih (by omega)).1
      obtain ⟨-, C2, C3, C4, -⟩ := u7 (k + n) (by omega) (by omega)
      have hw0 := hP0 _ C2 (by rw [C3, hz])
      have e1 : k + ((n + 1 : Nat) : Int) = k + (n : Int) + 1 := by omega
      rw [e1]
      have hz' : hc2 (k + n + 1) = 0 := by rw [← C4]; exact hw0.2.1
      obtain ⟨-, D2', D3', -, -⟩ := u7 (k + n + 1) (by omega) (by omega)
      have hP := hP0 _ D2' (by rw [D3', hz'])
      refine ⟨hz', ?_⟩
      rcases hv with rfl | rfl
      · exact hP.1
      · exact hP.2.2
  subst xa
  subst xb
  subst e0
  refine ⟨fun x => if x < s then ρ1 x else if x < k then (F x).2.2.2.1 else ρ2 x,
    fun x => if x ≤ s then hc1 x else if x < k then (F x).2.1 else hc2 x,
    fun u x => if x ≤ s then q1 u x else if x < k then (if u = v then 0 else (F x).1)
      else q2 u x, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only
    rw [ite_eq_left hs]
    exact p4
  · dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), u5, Int.add_sub_cancel]
  · intro u hu
    dsimp only
    rw [ite_eq_left hs]
    exact p5 u hu
  · intro u hu
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact u6 u hu
  · intro x hx0 hx1
    rcases Int.lt_or_le x s with hxs | hxs
    · exact (p6 x hx0 hxs).congr (by rw [ite_eq_left hxs]) (by rw [ite_eq_left (by omega)])
        (by rw [ite_eq_left (by omega)]) (fun u => by rw [ite_eq_left (by omega)])
        (fun u => by rw [ite_eq_left (by omega)])
        (fun u => by rw [freeOn_out (Or.inl hxs), freeOn_out (Or.inl (by omega))])
    · rcases Int.lt_or_le x k with hxk | hxk
      · obtain ⟨-, B2, B3, B4, B5, -, -, -, -⟩ := hF x hxs (by omega)
        have eρ : (if x < s then ρ1 x else if x < k then (F x).2.2.2.1 else ρ2 x) =
            (F x).2.2.2.1 := by
          rw [ite_eq_right (by omega), ite_eq_left hxk]
        have ehc : (if x ≤ s then hc1 x else if x < k then (F x).2.1 else hc2 x) =
            (F x).2.2.2.1.west := by
          rw [B3]
          by_cases hxe : x = s
          · rw [ite_eq_left (by omega), hxe, p7]
          · rw [ite_eq_right (by omega), ite_eq_left hxk]
        have ehc' : (if x + 1 ≤ s then hc1 (x + 1) else if x + 1 < k then (F (x + 1)).2.1
            else hc2 (x + 1)) = (F x).2.2.2.1.east := by
          rw [ite_eq_right (by omega)]
          by_cases hxk' : x + 1 < k
          · rw [ite_eq_left hxk']
            have := chain (x + 1) (by omega) hxk'
            rw [Int.add_sub_cancel] at this
            rw [this.1, this.2.1]
          · have hk' : x + 1 = k := by omega
            rw [ite_eq_right hxk', hk', u8]
            have hk'' : k - 1 = x := by omega
            rw [hk'']
        have eqv : (if x ≤ s then q1 v x else if x < k then (if v = v then 0 else (F x).1)
            else q2 v x) = 0 := by
          by_cases hxe : x = s
          · rw [ite_eq_left (by omega), hxe]; exact p8
          · rw [ite_eq_right (by omega), ite_eq_left hxk, ite_eq_left rfl]
        have eqv' : (if x + 1 ≤ s then q1 v (x + 1) else if x + 1 < k then
            (if v = v then 0 else (F (x + 1)).1) else q2 v (x + 1)) = 0 := by
          rw [ite_eq_right (by omega)]
          by_cases hxk' : x + 1 < k
          · rw [ite_eq_left hxk', ite_eq_left rfl]
          · have hk' : x + 1 = k := by omega
            rw [ite_eq_right hxk', hk']
            exact u9
        have eqw : (if x ≤ s then q1 v.opposite x else if x < k then
            (if v.opposite = v then 0 else (F x).1) else q2 v.opposite x) = (F x).1 := by
          by_cases hxe : x = s
          · rw [ite_eq_left (by omega), hxe]; exact p9
          · rw [ite_eq_right (by omega), ite_eq_left hxk, ite_eq_right (vert_opposite_ne hv)]
        have eqw' : (if x + 1 ≤ s then q1 v.opposite (x + 1) else if x + 1 < k then
            (if v.opposite = v then 0 else (F (x + 1)).1) else q2 v.opposite (x + 1)) =
              (F x).2.2.1 := by
          rw [ite_eq_right (by omega)]
          by_cases hxk' : x + 1 < k
          · rw [ite_eq_left hxk', ite_eq_right (vert_opposite_ne hv)]
            have := chain (x + 1) (by omega) hxk'
            rw [Int.add_sub_cancel] at this
            exact this.2.2
          · have hk' : x + 1 = k := by omega
            rw [ite_eq_right hxk', hk', u10]
            have hk'' : k - 1 = x := by omega
            rw [hk'']
        exact colA_free hv (hI.2.1 x hxs (by omega)).1 (hI.2.1 x hxs (by omega)).2 eρ B2 ehc
          ehc' (freeOn_in hxs (by omega)) (freeOn_opposite hv _ _ _) eqv eqv' eqw eqw' B4 B5
      · exact (u7 x hxk (by omega)).congr
          (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
          (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
          (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
          (fun u => by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
          (fun u => by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
          (fun u => freeOn_congr' (by omega) hxk)
  · intro x hx1 hx2
    dsimp only
    rcases Int.lt_or_le x k with hxk | hxk
    · rw [ite_eq_right (by omega), ite_eq_left hxk]
      exact ((hF x hx1 hx2).2.2.2.2.2.2.2.2).symm
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), bzero x hxk hx2]
      have := (sufzero (x - k).toNat (by omega)).2
      have e1 : k + (((x - k).toNat : Nat) : Int) = x := by omega
      rw [e1] at this
      exact this

end Path

end Tiling.Wang4
