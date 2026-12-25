module

public import Tiling.Rect2.ExtTwoRow
import Lean.Elab.Tactic.Omega

/-!
# The extraction lemma: finding a whole run

`GTiling.two_row_case`: for a stair whose two rows of cells next to the line are in `D`
throughout the union of the two intervals at every turn, with anchors at both ends, some run is
entirely present in the tiling, and the normalized values at its bottom and top are the
prescribed ones. See `Tiling.Rect2.ExtTwoRow` for the outline of the argument.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling FP

variable {m n r s : Nat} {D : Cell → Prop}

namespace GTiling

variable (T : GTiling m n r s D)

/-- The case of complete rows at every turn: some run is entirely present in the tiling, with the
prescribed normalized values at its bottom and its top. -/
theorem two_row_case (hgp : IsGenPair m n r s) {k : Nat} (hk : 0 < k)
    {A : Nat → Int} {L : Nat → Nat} {y₀ : Int} {B₀ : FP r n}
    (hL : ∀ i, i < k → 0 < L i ∧ L i < n)
    (hstep : ∀ i, i + 1 < k → (m : Int) ∣ A (i + 1) - A i ∧ A (i + 1) ≠ A i ∧
      A (i + 1) - A i < m * r ∧ A i - A (i + 1) < m * r)
    (hcells : ∀ i, i < k → ∀ x y, A i ≤ x → x < A i + m * r → ord s y₀ L i ≤ y →
      y < ord s y₀ L (i + 1) → D (x, y))
    (hbot : AnchorP T (A 0) y₀ B₀)
    (htop : AnchorP T (A (k - 1)) (ord s y₀ L k) (pval s B₀ A L k))
    (htwo : ∀ i, i + 1 < k → ∀ x, min (A i) (A (i + 1)) ≤ x →
      x < max (A i) (A (i + 1)) + m * r →
      D (x, ord s y₀ L (i + 1)) ∧ D (x, ord s y₀ L (i + 1) - 1)) :
    ∃ j, j < k ∧ (∀ c, c < m → Matched T A L y₀ j c) ∧
      T.norm₂ (A j) (ord s y₀ L j) = pval s B₀ A L j ∧
      T.norm₂ (A j) (ord s y₀ L (j + 1)) = pval s B₀ A L (j + 1) := by
  obtain ⟨hm2, hn2, hr2, hs2, hcop, hns⟩ := hgp
  have hm : 0 < m := by omega
  have hn : 0 < n := by omega
  have hr : 0 < r := by omega
  have hs : 0 < s := by omega
  have hmr : m ≠ r := by
    intro e
    subst e
    have : Nat.gcd m m = 1 := hcop
    rw [Nat.gcd_self] at this
    omega
  -- consecutive colors differ
  have hcol : ∀ i, i + 1 < k → A i % (r : Int) ≠ A (i + 1) % r := by
    intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := hstep i hi
    by_cases hlt : A i < A (i + 1)
    · exact colors_ne hcop h1 hlt (by omega)
    · have h1' : (m : Int) ∣ A i - A (i + 1) := by
        have := Int.dvd_neg.mpr h1
        rwa [show -(A (i + 1) - A i) = A i - A (i + 1) by omega] at this
      exact (colors_ne hcop h1' (by omega) (by omega)).symm
  -- the selected columns
  have hsel : ∀ i, ∃ t, t < m ∧ (∀ c, t < c → c < m → Matched T A L y₀ i c) ∧
      (Matched T A L y₀ i t → ∀ c, c < m → Matched T A L y₀ i c) :=
    fun i => exists_sel (Matched T A L y₀ i) hm
  obtain ⟨tsel, htsel⟩ := Classical.skolem.mp hsel
  obtain ⟨q, hq⟩ : ∃ q : Nat → Int, ∀ i, q i = A i + r * (tsel i + 1) - 1 := ⟨_, fun _ => rfl⟩
  have hqt : ∀ i, q i = A i + r * tsel i + r - 1 := by
    intro i; rw [hq, Int.mul_add, Int.mul_one]; omega
  have hqb : ∀ i, A i ≤ q i ∧ q i < A i + m * r := by
    intro i
    have h1 : (r : Int) * (tsel i + 1) ≤ r * m :=
      Int.mul_le_mul_of_nonneg_left (by have := (htsel i).1; omega) (by omega)
    have h2 : (r : Int) ≤ r * (tsel i + 1) := by
      have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ tsel i + 1 by omega)
        (show (0 : Int) ≤ r by omega)
      rwa [Int.mul_one] at this
    have h3 : (r : Int) * m = m * r := Int.mul_comm _ _
    rw [hq]; omega
  -- vertical travel in each run
  have htr : ∀ i, ∃ X : List (Int × Int) × List Int × List (Int × Int), i < k →
      T.pread (q i) (ord s y₀ L (i + 1)) =
        (((T.pread (q i) (ord s y₀ L i)).qw X.1).zw s X.2.1).qw X.2.2 ∧
      (∀ ℓ, ℓ ∈ X.1 → StraddleT T.placed r s (q i) (ord s y₀ L i) ℓ.1) ∧ X.1.length ≤ 1 ∧
      (∀ ℓ, ℓ ∈ X.2.2 → StraddleT T.placed r s (q i) (ord s y₀ L (i + 1)) ℓ.1) ∧
      X.2.2.length ≤ 1 ∧ X.2.1.length ≤ L i ∧
      (X.2.1.length = L i → X.1 = [] ∧ X.2.2 = [] ∧ ∀ l, l < L i → ∃ a, X.2.1[l]? = some a ∧
        (r, s, (a, ord s y₀ L i + (s : Int) * l)) ∈ T.placed ∧ a ≤ q i ∧ q i < a + r) := by
    intro i
    by_cases hi : i < k
    · obtain ⟨bp, W, tp, h1, h2, h3, h4, h5, h6, h7⟩ := T.vtravel hmr hm hn hr hs (q i)
        (ord s y₀ L i) (L i) (hL i hi).1
        (fun z hz1 hz2 => hcells i hi (q i) z (hqb i).1 (hqb i).2 hz1 hz2)
      exact ⟨(bp, W, tp), fun _ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩
    · exact ⟨([], [], []), fun h => absurd h hi⟩
  obtain ⟨tr, htr⟩ := Classical.skolem.mp htr
  -- the end words
  obtain ⟨H0, hH0a, hH0b, hH0c⟩ := T.end_word hmr hm hn hr hs hcop hbot (hqb 0).1 (hqb 0).2
  obtain ⟨Hk, hHka, hHkb, hHkc⟩ := T.end_word hmr hm hn hr hs hcop htop (hqb (k - 1)).1
    (hqb (k - 1)).2
  -- the turn words
  have hturn : ∀ i, ∃ H : List (Int × Int), 0 < i → i < k →
      T.pread (q i) (ord s y₀ L i) = (T.pread (q (i - 1)) (ord s y₀ L i)).qw H ∧
      ((tr (i - 1)).2.2 ++ H ++ (tr i).1).Pairwise
        (fun ℓ ℓ' => ¬ (ℓ.1 % (r : Int) = A (i - 1) % r ∧ ℓ'.1 % (r : Int) = A i % r)) := by
    intro i
    by_cases hi : 0 < i ∧ i < k
    · obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      obtain ⟨hs1, hs2, hs3, hs4⟩ := hstep a hi.2
      obtain ⟨_, _, _, ht4, ht5, _, _⟩ := htr a (by omega)
      obtain ⟨_, hb2, hb3, _, _, _, _⟩ := htr (a + 1) hi.2
      have hLa := (hL a (by omega)).1
      obtain ⟨H, hH1, hH2⟩ := T.turn_step hmr hcop hm hn hr hs (htsel a).1 (htsel (a + 1)).1
        hs1 hs2 hs3 hs4 (htwo a hi.2)
        (fun c h1 h2 => by
          have := (htsel a).2.1 c h1 h2 (L a - 1) (by omega)
          rwa [show ord s y₀ L a + (s : Int) * ((L a - 1 : Nat) : Int) =
            ord s y₀ L (a + 1) - s by
              rw [ord_succ, Int.natCast_sub hLa, Int.mul_sub, Int.natCast_one, Int.mul_one]
              omega] at this)
        (fun c h1 h2 => by
          have := (htsel (a + 1)).2.1 c h1 h2 0 (hL (a + 1) hi.2).1
          rwa [Int.natCast_zero, Int.mul_zero, Int.add_zero] at this)
        (tr a).2.2 (tr (a + 1)).1 (fun ℓ hℓ => by rw [← hq]; exact ht4 ℓ hℓ) ht5
        (fun ℓ hℓ => by rw [← hq]; exact hb2 ℓ hℓ) hb3
      rw [← hq, ← hq] at hH1
      exact ⟨H, fun _ _ => ⟨hH1, hH2⟩⟩
    · exact ⟨[], fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  obtain ⟨Hf, hHf⟩ := Classical.skolem.mp hturn
  -- positive words
  obtain ⟨s', hs'⟩ := exists_inv_mod (Nat.Coprime.symm hns)
  obtain ⟨Uz, hUz0, hUzi, hUzk, hUzc⟩ : ∃ Uz : Nat → List Int,
      Uz 0 = zexp r n s' (H0 ++ (tr 0).1) ∧
      (∀ i, 0 < i → i < k → Uz i = zexp r n s' ((tr (i - 1)).2.2 ++ Hf i ++ (tr i).1)) ∧
      Uz k = zexp r n s' ((tr (k - 1)).2.2 ++ qinv Hk) ∧ (∀ i, Canon r (Uz i)) := by
    refine ⟨fun i => if i = 0 then zexp r n s' (H0 ++ (tr 0).1) else if i < k then
        zexp r n s' ((tr (i - 1)).2.2 ++ Hf i ++ (tr i).1) else
        zexp r n s' ((tr (k - 1)).2.2 ++ qinv Hk), rfl, ?_, ?_, ?_⟩
    · intro i h1 h2
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_left h2]
    · dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · intro i
      dsimp only
      by_cases h1 : i = 0
      · rw [ite_eq_left h1]; exact canon_zexp hr n s' _
      · rw [ite_eq_right h1]
        by_cases h2 : i < k
        · rw [ite_eq_left h2]; exact canon_zexp hr n s' _
        · rw [ite_eq_right h2]; exact canon_zexp hr n s' _
  obtain ⟨Wz, hWz⟩ : ∃ Wz : Nat → List Int, ∀ i, Wz i = (tr i).2.1.map (· % (r : Int)) :=
    ⟨_, fun _ => rfl⟩
  -- the values along the travel
  have hval : ∀ i, i < k → B₀.zw s (pw Uz Wz i ++ Uz i) =
      (T.pread (q i) (ord s y₀ L i)).qw (tr i).1 := by
    intro i
    induction i with
    | zero =>
      intro _
      show B₀.zw s ([] ++ Uz 0) = _
      rw [List.nil_append, hUz0, ← qw_eq_zw_zexp hn hs', qw_append, ← hH0a]
      rfl
    | succ i ih =>
      intro hi
      show B₀.zw s ((pw Uz Wz i ++ Uz i ++ Wz i) ++ Uz (i + 1)) = _
      rw [zw_append, zw_append, ih (by omega), hWz, zw_mod, hUzi (i + 1) (by omega) hi,
        ← qw_eq_zw_zexp hn hs', Nat.add_sub_cancel, qw_append, qw_append]
      obtain ⟨htr1, _⟩ := htr i (by omega)
      rw [← htr1]
      obtain ⟨hHf1, _⟩ := hHf (i + 1) (by omega) hi
      rw [Nat.add_sub_cancel] at hHf1
      rw [← hHf1]
  have hglob : B₀.zw s (pw Uz Wz k ++ Uz k) = pval s B₀ A L k := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    show B₀.zw s ((pw Uz Wz k' ++ Uz k' ++ Wz k') ++ Uz (k' + 1)) = _
    rw [zw_append, zw_append, hval k' (by omega), hWz, zw_mod, hUzk, ← qw_eq_zw_zexp hn hs',
      Nat.add_sub_cancel, qw_append]
    obtain ⟨htr1, _⟩ := htr k' (by omega)
    rw [← htr1]
    rw [Nat.add_sub_cancel] at hHka
    rw [hHka, qw_qinv]
  -- the marking
  have hcanG : Canon r (pw Uz Wz k ++ Uz k) :=
    canon_append (canon_pw Uz Wz hUzc (fun i => by rw [hWz]; exact canon_map_mod hr _) k)
      (hUzc k)
  obtain ⟨mw, hmw1, hmw2, hmw3⟩ := exists_goodMark r n s hn _ (pw Uz Wz k ++ Uz k)
    (Nat.le_refl _)
  have hmarks : marksW mw = tword (fun j => A j % (r : Int)) L k := by
    apply zw_inj hr hn hns hmw2 (irred_tw hn _ L k hL hcol)
      (fun c hc => hcanG c (by rw [← hmw1]; exact (marksW_sublist mw).mem hc))
      (canon_tw hr A L k) (g := B₀)
    rw [← hmw3.value B₀, hmw1, hglob, pval_eq_zw]
  -- the counting argument
  obtain ⟨j, hj, hWj, hvj⟩ := select (r := r) (n := n) (s := s) k hk
    (fun i => A i % (r : Int)) L (fun i hi => (hL i hi).1) Uz Wz mw hmw1 hmarks hmw3
    (by
      rw [hUz0]
      apply not_mem_zexp
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hH0b x hx
      · exact hH0c x.1 ((htr 0 hk).2.1 x hx))
    (by
      rw [hUzk]
      apply not_mem_zexp
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · have := (htr (k - 1) (by omega)).2.2.2.1 x hx
        rw [show k - 1 + 1 = k by omega] at this
        exact hHkc x.1 this
      · unfold qinv at hx
        obtain ⟨x', hx', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
        exact hHkb x' hx')
    (by
      intro i h1 h2
      rw [hUzi i h1 h2]
      apply noPair_zexp
      · have := hcol (i - 1) (by omega)
        rwa [show i - 1 + 1 = i by omega] at this
      · exact (hHf i h1 h2).2)
    (fun i hi => by rw [hWz, List.length_map]; exact (htr i hi).2.2.2.2.2.1)
  -- the selected run
  obtain ⟨htr1, _, _, _, _, _, htr7⟩ := htr j hj
  have hWlen : (tr j).2.1.length = L j := by
    have := congrArg List.length hWj
    rwa [hWz, List.length_map, List.length_replicate] at this
  obtain ⟨hbp, htp, hstack⟩ := htr7 hWlen
  have hmatch : Matched T A L y₀ j (tsel j) := by
    intro l hl
    obtain ⟨a, ha1, ha2, ha3, ha4⟩ := hstack l hl
    have hac : a % (r : Int) = A j % r := by
      have : (Wz j)[l]? = some (A j % (r : Int)) := by
        rw [hWj, List.getElem?_replicate, ite_eq_left hl]
      rw [hWz, List.getElem?_map, ha1] at this
      exact Option.some.inj this
    have hqj := hqt j
    have hae : a = A j + r * tsel j :=
      eq_of_emod_eq (by rw [hac, Int.add_mul_emod_self_left]) (by omega) (by omega)
    rw [← hae]
    exact ha2
  have hall := (htsel j).2.2 hmatch
  have hpj : T.pread (q j) (ord s y₀ L j) = pval s B₀ A L j := by
    have := hvj B₀
    rw [hval j hj, hbp, ← pval_eq_zw] at this
    exact this
  have hpj1 : T.pread (q j) (ord s y₀ L (j + 1)) = pval s B₀ A L (j + 1) := by
    rw [htr1, hbp, htp]
    show ((T.pread (q j) (ord s y₀ L j)).zw s (tr j).2.1) = _
    rw [hpj, ← zw_mod, ← hWz, hWj, zw_replicate, pval_succ]
    exact qz_congr_c _ (Int.emod_emod _ _) _
  have hbotrow : ∀ c, c < m → (r, s, (A j + r * c, ord s y₀ L j)) ∈ T.placed := by
    intro c hc
    have := hall c hc 0 (hL j hj).1
    rwa [Int.natCast_zero, Int.mul_zero, Int.add_zero] at this
  have htoprow : ∀ c, c < m → (r, s, (A j + r * c, ord s y₀ L (j + 1) - s)) ∈ T.placed := by
    intro c hc
    have hLj := (hL j hj).1
    have := hall c hc (L j - 1) (by omega)
    rwa [show ord s y₀ L j + (s : Int) * ((L j - 1 : Nat) : Int) = ord s y₀ L (j + 1) - s by
      rw [ord_succ, Int.natCast_sub hLj, Int.mul_sub, Int.natCast_one, Int.mul_one]
      omega] at this
  have hqj := hqt j
  have hord : ord s y₀ L (j + 1) - s + s = ord s y₀ L (j + 1) := by omega
  have hord2 : ord s y₀ L j < ord s y₀ L j + s := by omega
  refine ⟨j, hj, hall, ?_, ?_⟩
  · have ht0 := hbotrow (tsel j) (htsel j).1
    rw [← T.norm₂_run_bottom hs hbotrow (tsel j) (by have := (htsel j).1; omega), ← hpj,
      T.pread_above ht0 (covers_mk (by omega) (by omega) (Int.le_refl _) hord2), tread_T,
      Int.sub_self, qz_zero]
  · have ht0 := htoprow (tsel j) (htsel j).1
    have h1 := T.norm₂_run_top hs htoprow (tsel j) (by have := (htsel j).1; omega)
    rw [hord] at h1
    rw [← h1, ← hpj1, T.pread_below hmr hm hn hr hs ht0 (covers_mk (by omega) (by omega)
      (by omega) (by omega)), tread_T, T.norm₂_left ht0 hr (by omega) (by omega)]

end GTiling

end Tiling.Rect2
