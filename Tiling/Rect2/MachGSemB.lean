module

public import Tiling.Rect2.MachGSemA
import Lean.Elab.Tactic.Omega

/-!
# The search of a copy on sets: bad and reachable left ends

`CopyH` collects the hypotheses on the relations of the first ten windows under which a copy of
the search is analyzed. Under them a bad left end is a left end that fails the local tests
(`bad_iff`), a reachable left end passes them (`reach_good`), the colors of the reachable left
ends of one run agree modulo `rr` (`reach_color`), and two reachable left ends of one run are
congruent modulo `W = mm rr` (`reach_cong`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-- **The hypotheses on the first ten windows** for the analysis of a copy of the search with the
virtual tiles `mm × nn` and `rr × ss`: the virtual cells lie in `[1, L)²`, the second walk is at
one point at a time, the codes of the window of the frame are `vk`, the chosen point is
`(xt, yt)`, the start abscissa is `X`, and the low exponent is `e₀ < mm`. -/
structure CopyH (mm nn rr ss : Nat) (F : FR) (vk : Nat → Nat → Option Nat)
    (yt L xt X e₀ : Nat) : Prop where
  mm_pos : 1 ≤ mm
  nn_pos : 1 ≤ nn
  rr_pos : 1 ≤ rr
  ss_pos : 1 ≤ ss
  cop : Nat.Coprime mm rr
  copns : Nat.Coprime nn ss
  vc_bd : ∀ x y, F.r6 0 x y 0 → 1 ≤ x ∧ x < L ∧ 1 ≤ y ∧ y < L
  p2_fun : ∀ t x y x' y', F.r6 2 t x y → F.r6 2 t x' y' → x = x' ∧ y = y'
  c4 : ∀ t j c, F.r6 4 t j c ↔ (t ≤ L ∧ j ≤ L ∧ c ≤ L ∧ vk t j = some c)
  k1 : ∀ a b, F.r9 1 a b 0 ↔ (a = xt ∧ b = yt)
  k2 : ∀ a, F.r9 2 a 0 0 ↔ a = X
  xt_le : xt ≤ L
  yt_le : yt ≤ L
  X_le : X ≤ L
  e₀_lt : e₀ < mm
  e₀_le : e₀ ≤ L
  lo : ∃ ℓ, ℓ ≤ L ∧ LoT mm nn F L 0 e₀ ℓ 0
  lo_fun : ∀ e ℓ, LoT mm nn F L 0 e ℓ 0 → e = e₀
  vk_bd : ∀ t j c, t ≤ L → vk t j = some c → j < L ∧ c ≤ L

variable {mm nn rr ss : Nat} {F : FR} {vk : Nat → Nat → Option Nat} {yt L xt X e₀ : Nat}

/-- A run has a code at its position. -/
theorem RunsC.code {v : Nat → Option Nat} {rr nn ss yt j y : Nat}
    (h : RunsC v rr nn ss yt j y) : ∃ cd, v j = some cd ∧ rr < cd := by
  cases h with
  | base0 cd _ h1 h2 _ => exact ⟨cd, h1, h2⟩
  | base1 _ cd _ _ _ h1 h2 _ => exact ⟨cd, h1, h2⟩
  | step _ _ _ cd _ _ _ _ h2 h2' _ => exact ⟨cd, h2, h2'⟩

theorem RunsC.pos_lt (H : CopyH mm nn rr ss F vk yt L xt X e₀) {t j y : Nat} (ht : t ≤ L)
    (h : RunsC (vk t) rr nn ss yt j y) : j < L := by
  obtain ⟨cd, e, _⟩ := h.code
  exact (H.vk_bd _ _ _ ht e).1

/-- The top of the run at the position `j`. -/
def TopP (rr nn ss : Nat) (vk : Nat → Option Nat) (yt j yT : Nat) : Prop :=
  (j ≤ 1 ∧ yT = yt) ∨ (2 ≤ j ∧ RunsC vk rr nn ss yt (j - 2) yT)

theorem topOf_iff (H : CopyH mm nn rr ss F vk yt L xt X e₀) {t₀ j yT : Nat} (ht : t₀ ≤ L) :
    TopOfR F.r9 (Bnd L (RuT rr nn ss vk yt)) L t₀ j yT ↔ TopP rr nn ss (vk t₀) yt j yT := by
  unfold TopOfR TopP Bnd RuT
  constructor
  · rintro (⟨hj, xt', _, h⟩ | ⟨hj, _, _, _, _, _, h⟩)
    · exact Or.inl ⟨hj, ((H.k1 _ _).mp h).2⟩
    · exact Or.inr ⟨hj, h⟩
  · rintro (⟨hj, rfl⟩ | ⟨hj, h⟩)
    · exact Or.inl ⟨hj, xt, by have := H.xt_le; omega, (H.k1 _ _).mpr ⟨rfl, rfl⟩⟩
    · have := h.le_yt
      have := H.yt_le
      have := RunsC.pos_lt H ht h
      exact Or.inr ⟨hj, by omega, ht, by omega, by omega, rfl, h⟩

theorem topP_unique (H : CopyH mm nn rr ss F vk yt L xt X e₀) {v : Nat → Option Nat}
    {j yT yT' : Nat} (h : TopP rr nn ss v yt j yT) (h' : TopP rr nn ss v yt j yT') : yT = yT' := by
  rcases h with ⟨hj, rfl⟩ | ⟨hj, h⟩ <;> rcases h' with ⟨hj', rfl⟩ | ⟨hj', h'⟩
  · rfl
  · omega
  · omega
  · exact RunsC.unique H.copns h h'

theorem topP_exists (hss : 1 ≤ ss) {v : Nat → Option Nat} {j yB : Nat}
    (h : RunsC v rr nn ss yt j yB) : ∃ yT, TopP rr nn ss v yt j yT ∧ yB < yT ∧ yT ≤ yt := by
  by_cases hj : j ≤ 1
  · obtain ⟨cd, _, _, hR, _⟩ := h.first hj
    exact ⟨yt, Or.inl ⟨hj, rfl⟩, runLy_lt hss hR, Nat.le_refl _⟩
  · obtain ⟨y', c1, cd, hp, _, _, _, _, hR⟩ := h.prev (by omega)
    exact ⟨y', Or.inr ⟨by omega, hp⟩, runLy_lt hss hR, hp.le_yt⟩

/-! ## Arithmetic -/

theorem dvdN_trans_sub {q a b c : Nat} (h1 : DvdN q a c) (h2 : DvdN q b c) : DvdN q a b := by
  unfold DvdN at *
  have := Int.dvd_sub h1 h2
  rwa [show (a : Int) - c - ((b : Int) - c) = (a : Int) - b by omega] at this

theorem dvdN_add_sub {q a b c d : Nat} (h1 : DvdN q a (b + c)) (h2 : DvdN q d (b' + c))
    (h3 : DvdN q b b') : DvdN q a d := by
  unfold DvdN at *
  have := Int.dvd_add (Int.dvd_sub h1 h2) h3
  rw [Int.natCast_add, Int.natCast_add] at this
  rwa [show (a : Int) - ((b : Int) + c) - ((d : Int) - ((b' : Int) + c)) + ((b : Int) - b') =
    (a : Int) - d by omega] at this

/-- Coprime divisors divide the product. -/
theorem dvdN_mul {m r a b : Nat} (hmr : Nat.Coprime m r) (h1 : DvdN m a b) (h2 : DvdN r a b) :
    DvdN (m * r) a b := by
  unfold DvdN at *
  obtain ⟨u, hu⟩ := h1
  have h3 : (r : Int) ∣ (m : Int) * u := by rw [← hu]; exact h2
  obtain ⟨v, hv⟩ := dvd_of_coprime_mul hmr h3
  refine ⟨v, ?_⟩
  rw [hu, hv, Int.natCast_mul, Int.mul_assoc]

/-- Two numbers that are congruent modulo `W` and closer than `W` are equal. -/
theorem eq_of_dvdN {W a b : Nat} (h : DvdN W a b) (h1 : a < b + W) (h2 : b < a + W) : a = b := by
  unfold DvdN at h
  apply Classical.byContradiction
  intro hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hd : (W : Int) ∣ (b : Int) - a := by
      have := Int.dvd_neg.mpr h
      rwa [show -((a : Int) - b) = (b : Int) - a by omega] at this
    have := Int.le_of_dvd (by omega) hd
    omega
  · have := Int.le_of_dvd (by omega) h
    omega

/-! ## Bad left ends -/

/-- **A bad left end fails a local test** of its run, with the constants of the round. -/
theorem bad_iff (H : CopyH mm nn rr ss F vk yt L xt X e₀) {t₀ j A yB yT : Nat} (ht : t₀ ≤ L)
    (hj : j ≤ L) (_hA : A ≤ L) (hB : RunsC (vk t₀) rr nn ss yt j yB)
    (hT : TopP rr nn ss (vk t₀) yt j yT) :
    BadT mm nn rr ss F vk yt L 0 t₀ j A ↔
      BadCore mm rr F.r5 F.r6 F.r7 (Bnd L (G1T mm nn F L)) L t₀ j A yB yT xt X e₀ := by
  have hyB : yB ≤ L := by have := hB.le_yt; have := H.yt_le; omega
  have hyT : yT ≤ L := by
    rcases hT with ⟨_, rfl⟩ | ⟨_, h⟩
    · exact H.yt_le
    · have := h.le_yt; have := H.yt_le; omega
  obtain ⟨ℓ₀, hℓ₀, hlo⟩ := H.lo
  unfold BadT BadR
  constructor
  · rintro ⟨_, yB', _, ⟨_, _, _, _, _, hB'⟩, yT', _, hT', xt', _, yt', _, h1, X', _, h2, e, _,
      ℓ, _, ⟨_, _, _, _, hl⟩, hc⟩
    have e1 := RunsC.unique H.copns hB hB'
    have e2 := topP_unique H hT ((topOf_iff H ht).mp hT')
    obtain ⟨e3, _⟩ := (H.k1 _ _).mp h1
    have e4 := (H.k2 _).mp h2
    have e5 := H.lo_fun e ℓ hl
    subst e1 e2 e3 e4 e5
    exact hc
  · intro hc
    exact ⟨rfl, yB, by omega, ⟨by omega, ht, hj, hyB, rfl, hB⟩, yT, by omega,
      (topOf_iff H ht).mpr hT, xt, by have := H.xt_le; omega, yt, by have := H.yt_le; omega,
      (H.k1 _ _).mpr ⟨rfl, rfl⟩, X, by have := H.X_le; omega, (H.k2 _).mpr rfl, e₀,
      by have := H.e₀_le; omega, ℓ₀, by omega,
      ⟨by omega, by have := H.e₀_le; omega, hℓ₀, by omega, hlo⟩, hc⟩

/-! ## Reachable left ends -/

/-- **Inversion of reachability.** -/
theorem reach_inv (H : CopyH mm nn rr ss F vk yt L xt X e₀) {t₀ j A : Nat}
    (h : ReT mm nn rr ss F vk yt L 0 t₀ j A) :
    t₀ ≤ L ∧ j ≤ L ∧ A ≤ L ∧ (∃ yB, RunsC (vk t₀) rr nn ss yt j yB) ∧
      ¬ BadT mm nn rr ss F vk yt L 0 t₀ j A ∧
      ((j ≤ 1 ∧ A ≤ xt ∧ xt < A + mm * rr ∧ ((j = 0 ∧ DvdN rr A X) ∨
          (j = 1 ∧ ∃ c0, vk t₀ 0 = some c0 ∧ c0 < rr ∧ DvdN rr A (X + c0)))) ∨
        (2 ≤ j ∧ ∃ A₀ c1, ReT mm nn rr ss F vk yt L 0 t₀ (j - 2) A₀ ∧ vk t₀ (j - 1) = some c1 ∧
          c1 < rr ∧ DvdN rr A (A₀ + c1) ∧ A ≠ A₀ ∧ A < A₀ + mm * rr ∧ A₀ < A + mm * rr)) := by
  obtain ⟨_, ht, hj, hA⟩ := h.bound
  have hu := LFP.unfold (monoR_reach mm rr F.r6 F.r9 _ _ L) h
  obtain ⟨_, hs | hs⟩ := hu
  · obtain ⟨hj1, ⟨yB, _, ⟨_, _, _, _, _, hB⟩⟩, xt', _, yt', _, h1, h2, h3, X', _, h4, hc, hbad⟩ :=
      hs
    obtain ⟨rfl, _⟩ := (H.k1 _ _).mp h1
    obtain rfl := (H.k2 _).mp h4
    refine ⟨ht, hj, hA, ⟨yB, hB⟩, fun hb => hbad ⟨by omega, ht, hj, hA, hb⟩,
      Or.inl ⟨hj1, h2, h3, ?_⟩⟩
    rcases hc with hc | ⟨hj', c0, _, hc0, hc0', hd⟩
    · exact Or.inl hc
    · exact Or.inr ⟨hj', c0, ((H.c4 _ _ _).mp hc0).2.2.2, hc0', hd⟩
  · obtain ⟨hj2, A₀, _, ⟨_, _, _, _, hR⟩, c1, _, hc1, hc1', ⟨yB, _, ⟨_, _, _, _, _, hB⟩⟩, hd,
      hne, hl1, hl2, hbad⟩ := hs
    exact ⟨ht, hj, hA, ⟨yB, hB⟩, fun hb => hbad ⟨by omega, ht, hj, hA, hb⟩,
      Or.inr ⟨hj2, A₀, c1, hR, ((H.c4 _ _ _).mp hc1).2.2.2, hc1', hd, hne, hl1, hl2⟩⟩

/-- **A reachable left end passes the local tests**: it is low, its run fits below `L`, and the
run lies in the virtual cells. -/
theorem reach_good (H : CopyH mm nn rr ss F vk yt L xt X e₀) {t₀ j A yB yT : Nat}
    (h : ReT mm nn rr ss F vk yt L 0 t₀ j A) (hB : RunsC (vk t₀) rr nn ss yt j yB)
    (hT : TopP rr nn ss (vk t₀) yt j yT) :
    DvdN mm (A + e₀) xt ∧ A + mm * rr ≤ L ∧
      ∀ x y, A ≤ x → x < A + mm * rr → yB ≤ y → y < yT → F.r6 0 x y 0 := by
  obtain ⟨ht, hj, hA', _, hbad, _⟩ := reach_inv H h
  rw [bad_iff H ht hj hA' hB hT] at hbad
  have hyT : yT ≤ L := by
    rcases hT with ⟨_, rfl⟩ | ⟨_, h'⟩
    · exact H.yt_le
    · have := h'.le_yt; have := H.yt_le; omega
  unfold BadCore at hbad
  refine ⟨Classical.byContradiction (fun hn => hbad (Or.inl hn)), ?_, ?_⟩
  · apply Classical.byContradiction
    intro hn
    exact hbad (Or.inr (Or.inl (by omega)))
  · intro x y h1 h2 h3 h4
    apply Classical.byContradiction
    intro hn
    have hW : A + mm * rr ≤ L := by
      apply Classical.byContradiction
      intro hn'
      exact hbad (Or.inr (Or.inl (by omega)))
    exact hbad (Or.inr (Or.inr ⟨x, by omega, h1, h2, Or.inl ⟨y, by omega, h3, h4, hn⟩⟩))

theorem reach_color_step (H : CopyH mm nn rr ss F vk yt L xt X e₀) {t₀ : Nat} (j : Nat)
    (ih : ∀ j', j' < j → ∀ A A', ReT mm nn rr ss F vk yt L 0 t₀ j' A →
      ReT mm nn rr ss F vk yt L 0 t₀ j' A' → DvdN rr A A')
    (A A' : Nat) (h : ReT mm nn rr ss F vk yt L 0 t₀ j A)
    (h' : ReT mm nn rr ss F vk yt L 0 t₀ j A') : DvdN rr A A' := by
  obtain ⟨_, _, _, _, _, hc⟩ := reach_inv H h
  obtain ⟨_, _, _, _, _, hc'⟩ := reach_inv H h'
  rcases hc with ⟨hj, _, _, ⟨rfl, hd⟩ | ⟨rfl, c0, e0, _, hd⟩⟩ |
    ⟨hj, A₀, c1, hR, e1, _, hd, _⟩ <;>
    rcases hc' with ⟨hj', _, _, ⟨he', hd'⟩ | ⟨he', c0', e0', _, hd'⟩⟩ |
      ⟨hj', A₀', c1', hR', e1', _, hd', _⟩
  · exact dvdN_trans_sub hd hd'
  · omega
  · omega
  · omega
  · rw [e0] at e0'
    cases e0'
    exact dvdN_add_sub hd hd' (b' := X) (by unfold DvdN; rw [Int.sub_self]; exact Int.dvd_zero _)
  · omega
  · omega
  · omega
  · rw [e1] at e1'
    cases e1'
    exact dvdN_add_sub hd hd' (ih (j - 2) (by omega) A₀ A₀' hR hR')

/-- **The colors of the reachable left ends of a run agree.** -/
theorem reach_color (H : CopyH mm nn rr ss F vk yt L xt X e₀) {t₀ : Nat} (j A A' : Nat)
    (h : ReT mm nn rr ss F vk yt L 0 t₀ j A) (h' : ReT mm nn rr ss F vk yt L 0 t₀ j A') :
    DvdN rr A A' := by
  have key : ∀ n j, j ≤ n → ∀ A A', ReT mm nn rr ss F vk yt L 0 t₀ j A →
      ReT mm nn rr ss F vk yt L 0 t₀ j A' → DvdN rr A A' := by
    intro n
    induction n with
    | zero => intro j hj; exact reach_color_step H j (fun j' hj' => absurd hj' (by omega))
    | succ n ih => intro j hj; exact reach_color_step H j (fun j' hj' => ih j' (by omega))
  exact key j j (Nat.le_refl j) A A' h h'

/-- **Two reachable left ends of a run are congruent modulo `W`.** -/
theorem reach_cong (H : CopyH mm nn rr ss F vk yt L xt X e₀) {t₀ j A A' : Nat}
    (h : ReT mm nn rr ss F vk yt L 0 t₀ j A) (h' : ReT mm nn rr ss F vk yt L 0 t₀ j A') :
    DvdN (mm * rr) A A' := by
  obtain ⟨_, _, _, ⟨yB, hB⟩, _, _⟩ := reach_inv H h
  obtain ⟨yT, hT, _, _⟩ := topP_exists H.ss_pos hB
  have g := (reach_good H h hB hT).1
  have g' := (reach_good H h' hB hT).1
  have hm : DvdN mm A A' := by
    have := dvdN_trans_sub g g'
    unfold DvdN at this ⊢
    rwa [Int.natCast_add, Int.natCast_add,
      show (A : Int) + e₀ - ((A' : Int) + e₀) = (A : Int) - A' by omega] at this
  exact dvdN_mul H.cop hm (reach_color H j A A' h h')

end Tiling.Rect2
