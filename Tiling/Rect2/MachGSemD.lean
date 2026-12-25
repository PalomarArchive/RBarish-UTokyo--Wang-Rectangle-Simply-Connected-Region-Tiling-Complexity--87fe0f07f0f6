module

public import Tiling.Rect2.MachGSemC
import Lean.Elab.Tactic.Omega

/-!
# The search of a copy on sets: the chosen path is one stair

The chosen path has exactly one left end at every position of a run (`path_fun`,
`path_exists`), and consecutive left ends are compatible (`path_step`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

variable {mm nn rr ss : Nat} {F : FR} {vk : Nat → Nat → Option Nat} {yt L xt X e₀ : Nat}
  {t₀ xl yl jb Ab : Nat}

/-- **The chosen path has one left end at every position.** -/
theorem path_fun (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (D : ChosenD mm nn rr ss F vk yt L t₀ xl yl jb Ab) {j A A' : Nat}
    (h : PaT mm nn rr ss F vk yt L 0 j A 0) (h' : PaT mm nn rr ss F vk yt L 0 j A' 0) :
    A = A' := by
  have key : ∀ n j A A', jb - j ≤ n → PaT mm nn rr ss F vk yt L 0 j A 0 →
      PaT mm nn rr ss F vk yt L 0 j A' 0 → A = A' := by
    intro n
    induction n with
    | zero =>
      intro j A A' hn h h'
      obtain ⟨_, _, _, _, t₁, hc1, hR1, hb1 | ⟨Ab1, _, hP1, _⟩⟩ := path_inv H h
      · obtain ⟨_, _, _, _, t₂, hc2, hR2, hb2 | ⟨Ab2, _, hP2, _⟩⟩ := path_inv H h'
        · obtain rfl := pchosen_unique H hc1 D.chosen
          obtain rfl := pchosen_unique H hc2 D.chosen
          obtain ⟨x1, y1, p1, _, l1, l2⟩ := hb1
          obtain ⟨x2, y2, p2, _, l3, l4⟩ := hb2
          obtain ⟨rfl, rfl⟩ := H.p2_fun _ _ _ _ _ p1 p2
          exact eq_of_dvdN (reach_cong H hR1 hR2) (by omega) (by omega)
        · have := (path_le H D hP2).1; omega
      · have := (path_le H D hP1).1; omega
    | succ n ih =>
      intro j A A' hn h h'
      obtain ⟨_, _, _, _, t₁, hc1, hR1, hb1 | ⟨Ab1, c1, hP1, e1, hc1', hd1, hne1, hl1, hm1,
        hmin1⟩⟩ := path_inv H h <;>
      obtain ⟨_, _, _, _, t₂, hc2, hR2, hb2 | ⟨Ab2, c2, hP2, e2, hc2', hd2, hne2, hl2, hm2,
        hmin2⟩⟩ := path_inv H h' <;>
      obtain rfl := pchosen_unique H hc1 D.chosen <;>
      obtain rfl := pchosen_unique H hc2 D.chosen
      · obtain ⟨x1, y1, p1, _, l1, l2⟩ := hb1
        obtain ⟨x2, y2, p2, _, l3, l4⟩ := hb2
        obtain ⟨rfl, rfl⟩ := H.p2_fun _ _ _ _ _ p1 p2
        exact eq_of_dvdN (reach_cong H hR1 hR2) (by omega) (by omega)
      · obtain ⟨x1, y1, p1, r1, _, _⟩ := hb1
        obtain ⟨rfl, rfl⟩ := H.p2_fun _ _ _ _ _ p1 D.pt
        obtain rfl := RunsC.pos_unique H.copns H.ss_pos r1 D.runs
        have := (path_le H D hP2).1; omega
      · obtain ⟨x2, y2, p2, r2, _, _⟩ := hb2
        obtain ⟨rfl, rfl⟩ := H.p2_fun _ _ _ _ _ p2 D.pt
        obtain rfl := RunsC.pos_unique H.copns H.ss_pos r2 D.runs
        have := (path_le H D hP1).1; omega
      · have hle := (path_le H D hP1).1
        obtain rfl := ih (j + 2) Ab1 Ab2 (by omega) hP1 hP2
        rw [e1] at e2
        cases e2
        have hW : 1 ≤ mm * rr := Nat.mul_pos H.mm_pos H.rr_pos
        rcases dvdN_cases hW (reach_cong H hR1 hR2) (by omega) (by omega) with he | he | he
        · exact he
        · rcases hmin1 with h1 | h1
          · omega
          · exact absurd (by rw [show A - mm * rr = A' by omega]; exact hR2) h1
        · rcases hmin2 with h2 | h2
          · omega
          · exact absurd (by rw [show A' - mm * rr = A by omega]; exact hR1) h2
  exact key (jb - j) j A A' (Nat.le_refl _) h h'

theorem dvdN_sub_W {rr a b c W : Nat} (hW : (rr : Int) ∣ W) (hbW : W ≤ b)
    (h : DvdN rr a (b + c)) : DvdN rr a (b - W + c) := by
  unfold DvdN at *
  have := Int.dvd_add h hW
  rw [Int.natCast_add] at this
  rw [Int.natCast_add, Int.natCast_sub hbW]
  rwa [show (a : Int) - ((b : Int) + c) + W = (a : Int) - ((b : Int) - W + c) by omega] at this

/-- **The chosen path reaches every position of a run above the base.** -/
theorem path_exists (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (D : ChosenD mm nn rr ss F vk yt L t₀ xl yl jb Ab) :
    ∀ i, 2 * i ≤ jb → ∃ A, PaT mm nn rr ss F vk yt L 0 (jb - 2 * i) A 0 := by
  have ht : t₀ ≤ L := ((pchosen_iff H).mp D.chosen).1
  have hR : MonoR (PathR mm rr F.r6 (Bnd L (RuT rr nn ss vk yt))
      (Bnd L (ReT mm nn rr ss F vk yt L)) (Bnd L (DoT mm nn rr ss F vk yt L)) L) :=
    monoR_path mm rr F.r6 _ _ _ L
  intro i
  induction i with
  | zero =>
    intro _
    have hjb := RunsC.pos_lt H ht D.runs
    obtain ⟨_, _, _, hAb⟩ := D.reach.bound
    have hb := H.vc_bd xl yl D.cell
    refine ⟨Ab, LFP.closed hR (by omega) (by omega) hAb (by omega) ⟨rfl, rfl, t₀, by omega,
      D.chosen, Or.inl ⟨xl, by omega, yl, by omega, D.pt, ?_, ?_, D.lo1, D.lo2⟩⟩⟩
    · rw [Nat.mul_zero, Nat.sub_zero]
      exact ⟨by omega, ht, by omega, by omega, rfl, D.runs⟩
    · rw [Nat.mul_zero, Nat.sub_zero]
      exact ⟨by omega, ht, by omega, hAb, D.reach⟩
  | succ i ih =>
    intro hi
    obtain ⟨Ab', hP⟩ := ih (by omega)
    have hRe := (path_le H D hP).2.2
    obtain ⟨_, _, _, _, _, hc⟩ := reach_inv H hRe
    rcases hc with ⟨hj, _⟩ | ⟨_, A₀, c1, hR0, hc1, hc1', hd, hne, hl1, hl2⟩
    · omega
    have hj2 : jb - 2 * (i + 1) = jb - 2 * i - 2 := by omega
    obtain ⟨_, _, _, hA₀L⟩ := hR0.bound
    have hc1L := (H.vk_bd _ _ _ ht hc1).2
    have hW : ((rr : Nat) : Int) ∣ ((mm * rr : Nat) : Int) :=
      ⟨mm, by rw [Int.natCast_mul, Int.mul_comm]⟩
    have hstep : ∀ A, ReT mm nn rr ss F vk yt L 0 t₀ (jb - 2 * i - 2) A →
        DvdN rr Ab' (A + c1) → A ≠ Ab' → A < Ab' + mm * rr → Ab' < A + mm * rr →
        (A < Ab' ∨ ¬ ReT mm nn rr ss F vk yt L 0 t₀ (jb - 2 * i - 2) (A - mm * rr)) →
        ∃ A, PaT mm nn rr ss F vk yt L 0 (jb - 2 * (i + 1)) A 0 := by
      intro A hRA hdA hneA hlA hmA hminA
      obtain ⟨_, _, hjL, hAL⟩ := hRA.bound
      obtain ⟨_, hj0L, hAb'L, _⟩ := hP.bound
      refine ⟨A, LFP.closed hR (by omega) (by omega) hAL (by omega) ⟨rfl, rfl, t₀, by omega,
        D.chosen, Or.inr ⟨Ab', by omega, ?_, ?_, c1, by omega, ?_, hc1', hdA, hneA, hlA, hmA,
        ?_⟩⟩⟩
      · rw [hj2, show jb - 2 * i - 2 + 2 = jb - 2 * i by omega]
        exact ⟨by omega, hj0L, hAb'L, by omega, hP⟩
      · rw [hj2]; exact ⟨by omega, ht, hjL, hAL, hRA⟩
      · rw [hj2, show jb - 2 * i - 2 + 1 = jb - 2 * i - 1 by omega]
        exact (H.c4 _ _ _).mpr ⟨ht, by omega, hc1L, hc1⟩
      · rw [hj2]
        rcases hminA with h | h
        · exact Or.inl h
        · exact Or.inr (fun h' => h h'.2.2.2.2)
    by_cases hlt : A₀ < Ab'
    · exact hstep A₀ hR0 hd (Ne.symm hne) (by omega) (by omega) (Or.inl hlt)
    · by_cases hr : ReT mm nn rr ss F vk yt L 0 t₀ (jb - 2 * i - 2) (A₀ - mm * rr)
      · have hpos := reach_pos H hr
        exact hstep (A₀ - mm * rr) hr (dvdN_sub_W hW (by omega) hd) (by omega) (by omega)
          (by omega) (Or.inl (by omega))
      · exact hstep A₀ hR0 hd (Ne.symm hne) (by omega) (by omega) (Or.inr hr)

/-- **Consecutive left ends of the chosen path are compatible.** -/
theorem path_step (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (D : ChosenD mm nn rr ss F vk yt L t₀ xl yl jb Ab) {j A : Nat}
    (h : PaT mm nn rr ss F vk yt L 0 j A 0) (hj : j < jb) :
    ∃ Ab' c1, PaT mm nn rr ss F vk yt L 0 (j + 2) Ab' 0 ∧ vk t₀ (j + 1) = some c1 ∧
      c1 < rr ∧ DvdN rr Ab' (A + c1) ∧ A ≠ Ab' ∧ A < Ab' + mm * rr ∧ Ab' < A + mm * rr := by
  obtain ⟨_, _, _, _, t₁, hc, _, hb | ⟨Ab', c1, hP, e1, hc1, hd, hne, hl1, hl2, _⟩⟩ :=
    path_inv H h
  · obtain rfl := pchosen_unique H hc D.chosen
    obtain ⟨x1, y1, p1, r1, _, _⟩ := hb
    obtain ⟨rfl, rfl⟩ := H.p2_fun _ _ _ _ _ p1 D.pt
    obtain rfl := RunsC.pos_unique H.copns H.ss_pos r1 D.runs
    omega
  · obtain rfl := pchosen_unique H hc D.chosen
    exact ⟨Ab', c1, hP, e1, hc1, hd, hne, hl1, hl2⟩

/-- **The left end of the first run of the chosen path lies under the chosen edge.** -/
theorem path_top (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (D : ChosenD mm nn rr ss F vk yt L t₀ xl yl jb Ab) {j A : Nat}
    (h : PaT mm nn rr ss F vk yt L 0 j A 0) (hj : j ≤ 1) : A ≤ xt ∧ xt < A + mm * rr := by
  obtain ⟨_, _, _, _, _, hc⟩ := reach_inv H (path_le H D h).2.2
  rcases hc with ⟨_, h1, h2, _⟩ | ⟨h2, _⟩
  · exact ⟨h1, h2⟩
  · omega

end Tiling.Rect2
