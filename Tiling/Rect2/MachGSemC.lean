module

public import Tiling.Rect2.MachGSemB
import Lean.Elab.Tactic.Omega

/-!
# The search of a copy on sets: the chosen lower edge and the chosen path

The found lower edges are the times `t₀` of the second walk at a point `(xl, yl)` of a lower
exterior edge whose run (the run with the bottom `yl`, at the position `jb`) has a reachable
left end `A` with `A ≤ xl < A + W` (`found_iff`). The chosen time is the least found time
(`pchosen_iff`, `pchosen_unique`). The chosen path has exactly one left end at every position
`jb - 2 i` of a run (`path_le`, `path_fun`, `path_exists`), consecutive left ends differ by less
than `W` (`path_step`), and the left end of the first run lies under the chosen edge
(`path_top`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

variable {mm nn rr ss : Nat} {F : FR} {vk : Nat → Nat → Option Nat} {yt L xt X e₀ : Nat}

/-- A reachable left end is positive. -/
theorem reach_pos (H : CopyH mm nn rr ss F vk yt L xt X e₀) {t₀ j A : Nat}
    (h : ReT mm nn rr ss F vk yt L 0 t₀ j A) : 1 ≤ A := by
  obtain ⟨_, _, _, ⟨yB, hB⟩, _, _⟩ := reach_inv H h
  obtain ⟨yT, hT, hlt, _⟩ := topP_exists H.ss_pos hB
  have hW : 1 ≤ mm * rr := Nat.mul_pos H.mm_pos H.rr_pos
  have := H.vc_bd A yB ((reach_good H h hB hT).2.2 A yB (Nat.le_refl _) (by omega)
    (Nat.le_refl _) hlt)
  omega

/-- The time `t₀` is a found lower edge. -/
def FoundT (mm nn rr ss : Nat) (F : FR) (vk : Nat → Nat → Option Nat) (yt L t₀ : Nat) : Prop :=
  DoneAt mm rr F.r6 (Bnd L (RuT rr nn ss vk yt)) (Bnd L (ReT mm nn rr ss F vk yt L)) L t₀

theorem found_iff (H : CopyH mm nn rr ss F vk yt L xt X e₀) {t₀ : Nat} (ht : t₀ ≤ L) :
    FoundT mm nn rr ss F vk yt L t₀ ↔ ∃ xl yl, F.r6 2 t₀ xl yl ∧ F.r6 0 xl yl 0 ∧ 1 ≤ yl ∧
      ¬ F.r6 0 xl (yl - 1) 0 ∧ ∃ j A, RunsC (vk t₀) rr nn ss yt j yl ∧
        ReT mm nn rr ss F vk yt L 0 t₀ j A ∧ A ≤ xl ∧ xl < A + mm * rr := by
  unfold FoundT DoneAt
  constructor
  · rintro ⟨xl, _, yl, _, h1, h2, h3, h4, j, _, ⟨_, _, _, _, _, hB⟩, A, _, ⟨_, _, _, _, hR⟩,
      h5, h6⟩
    exact ⟨xl, yl, h1, h2, h3, h4, j, A, hB, hR, h5, h6⟩
  · rintro ⟨xl, yl, h1, h2, h3, h4, j, A, hB, hR, h5, h6⟩
    have hb := H.vc_bd xl yl h2
    have hj := RunsC.pos_lt H ht hB
    obtain ⟨_, _, _, hA⟩ := hR.bound
    exact ⟨xl, by omega, yl, by omega, h1, h2, h3, h4, j, by omega,
      ⟨by omega, ht, by omega, by omega, rfl, hB⟩, A, by omega,
      ⟨by omega, ht, by omega, hA, hR⟩, h5, h6⟩

theorem pchosen_iff (_H : CopyH mm nn rr ss F vk yt L xt X e₀) {t₀ : Nat} :
    Chosen (Bnd L (DoT mm nn rr ss F vk yt L)) t₀ ↔
      t₀ ≤ L ∧ FoundT mm nn rr ss F vk yt L t₀ ∧
        ∀ t, t < t₀ → ¬ FoundT mm nn rr ss F vk yt L t := by
  unfold Chosen Bnd DoT DoneR
  constructor
  · rintro ⟨⟨_, ht, _, _, ⟨_, _, _, hd⟩ | ⟨h, _⟩⟩, hc⟩
    · refine ⟨ht, hd, fun t htt hf => ?_⟩
      rcases hc with h0 | hn
      · omega
      · exact hn ⟨by omega, by omega, by omega, by omega,
          Or.inr ⟨rfl, rfl, rfl, t, by omega, hf⟩⟩
    · omega
  · rintro ⟨ht, hd, hmin⟩
    refine ⟨⟨by omega, ht, by omega, by omega, Or.inl ⟨rfl, rfl, rfl, hd⟩⟩, ?_⟩
    by_cases h0 : t₀ = 0
    · exact Or.inl h0
    · refine Or.inr (fun hb => ?_)
      obtain ⟨_, _, _, _, ⟨h, _⟩ | ⟨_, _, _, t, ht', hf⟩⟩ := hb
      · omega
      · exact hmin t (by omega) hf

theorem pchosen_unique (H : CopyH mm nn rr ss F vk yt L xt X e₀) {t t' : Nat}
    (h : Chosen (Bnd L (DoT mm nn rr ss F vk yt L)) t)
    (h' : Chosen (Bnd L (DoT mm nn rr ss F vk yt L)) t') : t = t' := by
  obtain ⟨_, hf, hmin⟩ := (pchosen_iff H).mp h
  obtain ⟨_, hf', hmin'⟩ := (pchosen_iff H).mp h'
  rcases Nat.lt_trichotomy t t' with hl | he | hg
  · exact absurd hf (hmin' t hl)
  · exact he
  · exact absurd hf' (hmin t' hg)

/-- **Inversion of the chosen path.** -/
theorem path_inv (H : CopyH mm nn rr ss F vk yt L xt X e₀) {a j A d : Nat}
    (h : PaT mm nn rr ss F vk yt L a j A d) :
    a = 0 ∧ d = 0 ∧ j ≤ L ∧ A ≤ L ∧ ∃ t₀, Chosen (Bnd L (DoT mm nn rr ss F vk yt L)) t₀ ∧
      ReT mm nn rr ss F vk yt L 0 t₀ j A ∧
      ((∃ xl yl, F.r6 2 t₀ xl yl ∧ RunsC (vk t₀) rr nn ss yt j yl ∧ A ≤ xl ∧
          xl < A + mm * rr) ∨
        (∃ Ab c1, PaT mm nn rr ss F vk yt L 0 (j + 2) Ab 0 ∧ vk t₀ (j + 1) = some c1 ∧
          c1 < rr ∧ DvdN rr Ab (A + c1) ∧ A ≠ Ab ∧ A < Ab + mm * rr ∧ Ab < A + mm * rr ∧
          (A < Ab ∨ ¬ ReT mm nn rr ss F vk yt L 0 t₀ j (A - mm * rr)))) := by
  obtain ⟨_, hj, hA, _⟩ := h.bound
  obtain ⟨ha, hd, t₀, _, hch, hc⟩ := LFP.unfold (monoR_path mm rr F.r6 _ _ _ L) h
  refine ⟨ha, hd, hj, hA, t₀, hch, ?_⟩
  rcases hc with ⟨xl, _, yl, _, h1, ⟨_, _, _, _, _, hB⟩, ⟨_, _, _, _, hR⟩, h2, h3⟩ |
    ⟨Ab, _, ⟨_, _, _, _, hP⟩, ⟨_, _, _, _, hR⟩, c1, _, hc1, hc1', hdv, hne, hl1, hl2, hmin⟩
  · exact ⟨hR, Or.inl ⟨xl, yl, h1, hB, h2, h3⟩⟩
  · refine ⟨hR, Or.inr ⟨Ab, c1, hP, ((H.c4 _ _ _).mp hc1).2.2.2, hc1', hdv, hne, hl1, hl2, ?_⟩⟩
    rcases hmin with hm | hm
    · exact Or.inl hm
    · exact Or.inr (fun hr => hm ⟨by omega, by omega, by omega, by omega, hr⟩)

/-- The data of the chosen lower edge. -/
structure ChosenD (mm nn rr ss : Nat) (F : FR) (vk : Nat → Nat → Option Nat) (yt L : Nat)
    (t₀ xl yl jb Ab : Nat) : Prop where
  chosen : Chosen (Bnd L (DoT mm nn rr ss F vk yt L)) t₀
  pt : F.r6 2 t₀ xl yl
  cell : F.r6 0 xl yl 0
  yl_pos : 1 ≤ yl
  below : ¬ F.r6 0 xl (yl - 1) 0
  runs : RunsC (vk t₀) rr nn ss yt jb yl
  reach : ReT mm nn rr ss F vk yt L 0 t₀ jb Ab
  lo1 : Ab ≤ xl
  lo2 : xl < Ab + mm * rr

theorem exists_chosenD (H : CopyH mm nn rr ss F vk yt L xt X e₀) {t₀ : Nat}
    (h : Chosen (Bnd L (DoT mm nn rr ss F vk yt L)) t₀) :
    ∃ xl yl jb Ab, ChosenD mm nn rr ss F vk yt L t₀ xl yl jb Ab := by
  obtain ⟨ht, hf, _⟩ := (pchosen_iff H).mp h
  obtain ⟨xl, yl, h1, h2, h3, h4, j, A, hB, hR, h5, h6⟩ := (found_iff H ht).mp hf
  exact ⟨xl, yl, j, A, h, h1, h2, h3, h4, hB, hR, h5, h6⟩

variable {t₀ xl yl jb Ab : Nat}

/-- **The chosen path stays at the positions of the runs up to the base.** -/
theorem path_le (H : CopyH mm nn rr ss F vk yt L xt X e₀)
    (D : ChosenD mm nn rr ss F vk yt L t₀ xl yl jb Ab) {j A : Nat}
    (h : PaT mm nn rr ss F vk yt L 0 j A 0) :
    j ≤ jb ∧ j % 2 = jb % 2 ∧ ReT mm nn rr ss F vk yt L 0 t₀ j A := by
  let S : Rel4 := fun a b c d => a = 0 → d = 0 →
    b ≤ jb ∧ b % 2 = jb % 2 ∧ ReT mm nn rr ss F vk yt L 0 t₀ b c
  have hS : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
      PathR mm rr F.r6 (Bnd L (RuT rr nn ss vk yt)) (Bnd L (ReT mm nn rr ss F vk yt L))
        (Bnd L (DoT mm nn rr ss F vk yt L)) L (Bnd L S) a b c d → S a b c d := by
    intro a b c d _ _ _ _ hR _ _
    obtain ⟨_, _, t', _, hch, hc⟩ := hR
    obtain rfl := pchosen_unique H hch D.chosen
    rcases hc with ⟨xl', _, yl', _, h1, ⟨_, _, _, _, _, hB⟩, ⟨_, _, _, _, hRe⟩, _, _⟩ |
      ⟨Ab', _, ⟨_, _, _, _, hS'⟩, ⟨_, _, _, _, hRe⟩, _⟩
    · obtain ⟨rfl, rfl⟩ := H.p2_fun _ _ _ _ _ h1 D.pt
      obtain rfl := RunsC.pos_unique H.copns H.ss_pos hB D.runs
      exact ⟨Nat.le_refl _, rfl, hRe⟩
    · obtain ⟨h1, h2, _⟩ := hS' rfl rfl
      exact ⟨by omega, by omega, hRe⟩
  exact LFP.induct (S := S) hS h rfl rfl

theorem dvdN_cases {W a b : Nat} (_hW : 1 ≤ W) (h : DvdN W a b) (h1 : a < b + 2 * W)
    (h2 : b < a + 2 * W) : a = b ∨ a = b + W ∨ b = a + W := by
  rcases Nat.lt_trichotomy a b with hl | he | hg
  · right; right
    apply eq_of_dvdN (W := W) _ (by omega) (by omega)
    unfold DvdN at h ⊢
    have := Int.dvd_sub (Int.dvd_neg.mpr h) (Int.dvd_refl (W : Int))
    rw [Int.natCast_add]
    rw [show -((a : Int) - b) - W = (b : Int) - ((a : Int) + W) by omega] at this
    exact this
  · exact Or.inl he
  · right; left
    apply eq_of_dvdN (W := W) _ (by omega) (by omega)
    unfold DvdN at h ⊢
    have := Int.dvd_sub h (Int.dvd_refl (W : Int))
    rw [Int.natCast_add]
    rw [show (a : Int) - b - W = (a : Int) - ((b : Int) + W) by omega] at this
    exact this

end Tiling.Rect2
