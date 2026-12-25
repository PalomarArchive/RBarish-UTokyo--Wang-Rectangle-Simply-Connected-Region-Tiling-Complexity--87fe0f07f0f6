module

public import Tiling.Rect2.MachGSemE
public import Tiling.Rect2.ProcRound
import Lean.Elab.Tactic.Omega

/-!
# Shape soundness of a copy of the search

If a copy does not reject, its removed virtual cells form a set inside the virtual cells that
has a tiling by the virtual tiles, is nonempty and connected, and has a cell next to a cell
outside the virtual cells (`copy_remOK`): either the cells of the stair of the chosen path, or
the cells of the virtual `R` at the chosen edge.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

variable {mm nn rr ss : Nat} {F : FR} {vk : Nat → Nat → Option Nat} {yt L xt X e₀ : Nat}

/-- Some found time gives a chosen time. -/
theorem exists_pchosen (H : CopyH mm nn rr ss F vk yt L xt X e₀) {t : Nat} (ht : t ≤ L)
    (hf : FoundT mm nn rr ss F vk yt L t) :
    ∃ t₀, Chosen (Bnd L (DoT mm nn rr ss F vk yt L)) t₀ := by
  apply Classical.byContradiction
  intro hno
  have key : ∀ n t, t ≤ n → t ≤ L → ¬ FoundT mm nn rr ss F vk yt L t := by
    intro n
    induction n with
    | zero =>
      intro t ht0 htL hf
      exact hno ⟨t, (pchosen_iff H).mpr ⟨htL, hf, fun t' ht' => absurd ht' (by omega)⟩⟩
    | succ n ih =>
      intro t htn htL hf
      exact hno ⟨t, (pchosen_iff H).mpr ⟨htL, hf, fun t' ht' hf' =>
        ih t' (by omega) (by omega) hf'⟩⟩
  exact key t t (Nat.le_refl _) ht hf

theorem doT1_iff (hL : 1 ≤ L) :
    Bnd L (DoT mm nn rr ss F vk yt L) 1 L 0 0 ↔
      ∃ t, t ≤ L ∧ FoundT mm nn rr ss F vk yt L t := by
  unfold Bnd DoT DoneR FoundT
  constructor
  · rintro ⟨_, _, _, _, ⟨h, _⟩ | ⟨_, _, _, t, ht, hf⟩⟩
    · omega
    · exact ⟨t, by omega, hf⟩
  · rintro ⟨t, ht, hf⟩
    exact ⟨hL, Nat.le_refl _, by omega, by omega, Or.inr ⟨rfl, rfl, rfl, t, by omega, hf⟩⟩

/-- The virtual cells as a set of cells. -/
def VCset (F : FR) (c : Cell) : Prop := ∃ x y : Nat, c = ((x : Int), (y : Int)) ∧ F.r6 0 x y 0

/-- The removed virtual cells of a copy as a set of cells. -/
def RemSet (mm nn rr ss : Nat) (F : FR) (vk : Nat → Nat → Option Nat) (yt L : Nat)
    (c : Cell) : Prop :=
  ∃ x y : Nat, c = ((x : Int), (y : Int)) ∧ RemT mm nn rr ss F vk yt L 0 x y 0

theorem natCell_eq {x y : Nat} {c : Cell} (h : c = ((x : Int), (y : Int))) :
    c.1 = (x : Int) ∧ c.2 = (y : Int) := by subst h; exact ⟨rfl, rfl⟩

/-- **The removed virtual cells of a copy that does not reject.** -/
theorem copy_remOK (H : CopyH mm nn rr ss F vk yt L xt X e₀) (hL : 1 ≤ L)
    (hin : F.r6 0 xt (yt - 1) 0) (hout : ¬ F.r6 0 xt yt 0) (hyt : 1 ≤ yt)
    (hnrej : ¬ RemT mm nn rr ss F vk yt L 1 0 0 0) :
    RemOK (genSizes mm nn rr ss) (VCset F) (RemSet mm nn rr ss F vk yt L) := by
  have hW : 0 < mm * rr := Nat.mul_pos H.mm_pos H.rr_pos
  by_cases hc : ∃ t₀, Chosen (Bnd L (DoT mm nn rr ss F vk yt L)) t₀
  · -- a found lower edge: the stair of the chosen path
    obtain ⟨t₀, hch⟩ := hc
    obtain ⟨xl, yl, jb, Ab, D⟩ := exists_chosenD H hch
    obtain ⟨A', Ls, hP, hB, hT, hLs, _⟩ := stair_extract H D
    have hfound : Bnd L (DoT mm nn rr ss F vk yt L) 1 L 0 0 :=
      (doT1_iff hL).mpr ⟨t₀, ((pchosen_iff H).mp hch).1, ((pchosen_iff H).mp hch).2.1⟩
    have hrem : ∀ x y : Nat, RemT mm nn rr ss F vk yt L 0 x y 0 ↔
        ∃ i, i < jb / 2 + 1 ∧ A' i ≤ x ∧ x < A' i + mm * rr ∧ ordN ss yl Ls i ≤ y ∧
          y < ordN ss yl Ls (i + 1) := by
      intro x y
      rw [← remStair_iff H D hP hB hT x y]
      unfold RemT RemR RemRect
      constructor
      · rintro (⟨_, _, h | ⟨h, _⟩⟩ | ⟨h, _⟩)
        · exact h
        · exact absurd hfound h
        · omega
      · intro h; exact Or.inl ⟨rfl, rfl, Or.inl h⟩
    have hX : ∀ c, RemSet mm nn rr ss F vk yt L c ↔
        StairCell mm rr ss (jb / 2 + 1) (fun i => (A' i : Int)) Ls (yl : Int) c := by
      intro c
      unfold RemSet StairCell RunCell
      simp only [ord_natCast]
      constructor
      · rintro ⟨x, y, rfl, hr⟩
        obtain ⟨i, hi, h1, h2, h3, h4⟩ := (hrem x y).mp hr
        exact ⟨i, hi, by omega, by rw [← Int.natCast_mul]; omega, by omega, by omega⟩
      · rintro ⟨i, hi, h1, h2, h3, h4⟩
        rw [← Int.natCast_mul] at h2
        refine ⟨c.1.toNat, c.2.toNat, Prod.ext (by dsimp only; omega) (by dsimp only; omega),
          (hrem _ _).mpr ⟨i, hi, by omega, by omega, by omega, by omega⟩⟩
    -- the left end of the lowest run
    have hA0 : A' 0 ≤ xl ∧ xl < A' 0 + mm * rr := by
      obtain ⟨_, _, _, _, t₁, hc1, _, hb | ⟨Ab1, _, hP1, _⟩⟩ := path_inv H (hP 0 (by omega))
      · obtain rfl := pchosen_unique H hc1 D.chosen
        obtain ⟨x1, y1, p1, _, l1, l2⟩ := hb
        obtain ⟨rfl, rfl⟩ := H.p2_fun _ _ _ _ _ p1 D.pt
        exact ⟨l1, l2⟩
      · have := (path_le H D hP1).1; omega
    have hss := H.ss_pos
    have hrr := H.rr_pos
    have hlow : RemSet mm nn rr ss F vk yt L ((xl : Int), (yl : Int)) := by
      refine ⟨xl, yl, rfl, (hrem xl yl).mpr ⟨0, by omega, hA0.1, hA0.2, Nat.le_refl _, ?_⟩⟩
      show yl < yl + ss * Ls 0
      have := Nat.mul_pos (by omega : 0 < ss) (hLs 0 (by omega)).1
      omega
    refine ⟨fun c hc => ?_, ?_, ⟨_, hlow⟩, ?_, ⟨_, ((xl : Int), (yl : Int) - 1), hlow, ?_, ?_⟩⟩
    · obtain ⟨x, y, rfl, hr⟩ := hc
      obtain ⟨i, hi, h1, h2, h3, h4⟩ := (hrem x y).mp hr
      have hRe := (path_le H D (hP i hi)).2.2
      exact ⟨x, y, rfl, (reach_good H hRe (hB i hi) (hT i hi)).2.2 x y h1 h2 h3 h4⟩
    · exact ((tileable_stair (m := mm) (by omega) (by omega) _ Ls _ (jb / 2 + 1)).mono_sizes
        (fun z hz => by
          rw [List.mem_singleton.mp hz]
          exact List.mem_cons_of_mem _ List.mem_cons_self)).congr (fun c => (hX c).symm)
    · have hcon := connected_stair (m := mm) (r := rr) (s := ss) (A := fun i => (A' i : Int))
        (L := Ls) (y₀ := (yl : Int)) (by omega) hW (jb / 2 + 1) (fun i hi => (hLs i hi).1)
        (fun i hi => by
          obtain ⟨Ab', _, hPb, _, _, _, _, hl1, hl2⟩ := path_step H D (hP (i + 1) hi) (by omega)
          rw [show jb - 2 * (i + 1) + 2 = jb - 2 * i by omega] at hPb
          obtain rfl := path_fun H D hPb (hP i (by omega))
          constructor
          · rw [← Int.natCast_mul]; omega
          · rw [← Int.natCast_mul]; omega)
      intro c d hc hd
      exact (hcon c d ((hX c).mp hc) ((hX d).mp hd)).mono (fun z hz => (hX z).mpr hz)
    · rintro ⟨x, y, e, hv⟩
      obtain ⟨e1, e2⟩ := natCell_eq e
      dsimp only at e1 e2
      have ex : x = xl := by omega
      have ey : y = yl - 1 := by omega
      subst ex ey
      exact D.below hv
    · unfold Adjacent; dsimp only; omega
  · -- no lower edge is found: the virtual `R` at the chosen edge
    have hnf : ¬ Bnd L (DoT mm nn rr ss F vk yt L) 1 L 0 0 := by
      intro h
      obtain ⟨t, ht, hf⟩ := (doT1_iff hL).mp h
      exact hc (exists_pchosen H ht hf)
    obtain ⟨ℓ₀, hℓ₀, hlo⟩ := H.lo
    have hlow : LowER F.r2 F.r6 F.r9 mm L e₀ ℓ₀ := by
      rcases hlo with ⟨_, _, h⟩ | ⟨h, _⟩
      · exact h
      · omega
    have hnf2 : ¬ RFailR F.r2 F.r6 F.r9 mm nn L := by
      intro hf
      exact hnrej (Or.inr ⟨rfl, rfl, rfl, rfl, hnf, ⟨hL, by omega, by omega, by omega,
        Or.inr ⟨rfl, rfl, rfl, rfl, hf⟩⟩⟩)
    have hxt := H.xt_le
    have hR : e₀ ≤ xt ∧ nn ≤ yt ∧ xt + mm ≤ L + e₀ ∧ ∀ x y, x ≤ L → y ≤ L → xt ≤ x + e₀ →
        x + e₀ < xt + mm → yt ≤ y + nn → y < yt → F.r6 0 x y 0 := by
      have k := fun h => hnf2 ⟨e₀, by have := H.e₀_le; omega, ℓ₀, by omega, hlow, xt, by omega,
        yt, by have := H.yt_le; omega, (H.k1 _ _).mpr ⟨rfl, rfl⟩, h⟩
      refine ⟨Nat.le_of_not_lt (fun h => k (Or.inl h)),
        Nat.le_of_not_lt (fun h => k (Or.inr (Or.inl h))),
        Nat.le_of_not_lt (fun h => k (Or.inr (Or.inr (Or.inl h)))),
        fun x y hx hy h1 h2 h3 h4 => ?_⟩
      · exact Classical.byContradiction (fun hn => k (Or.inr (Or.inr (Or.inr
          ⟨x, by omega, y, by omega, h1, h2, h3, h4, hn⟩))))
    have hrem : ∀ x y : Nat, RemT mm nn rr ss F vk yt L 0 x y 0 ↔
        xt ≤ x + e₀ ∧ x + e₀ < xt + mm ∧ yt ≤ y + nn ∧ y < yt := by
      intro x y
      unfold RemT RemR RemRect RemStair
      constructor
      · rintro (⟨_, _, ⟨t₀, _, hch, _⟩ | ⟨_, _, xt', _, yt', _, h9, e, _, ℓ, _, hl, h1, h2, h3,
          h4⟩⟩ | ⟨h, _⟩)
        · exact absurd ⟨t₀, hch⟩ hc
        · obtain ⟨rfl, rfl⟩ := (H.k1 _ _).mp h9
          obtain rfl := H.lo_fun e ℓ hl.2.2.2.2
          exact ⟨h1, h2, h3, h4⟩
        · omega
      · rintro ⟨h1, h2, h3, h4⟩
        exact Or.inl ⟨rfl, rfl, Or.inr ⟨hnf, fun h => hnf2 (by
          obtain ⟨_, _, _, _, ⟨h, _⟩ | ⟨_, _, _, _, hf⟩⟩ := h
          · omega
          · exact hf), xt, by omega, yt, by have := H.yt_le; omega,
          (H.k1 _ _).mpr ⟨rfl, rfl⟩, e₀, by have := H.e₀_le; omega, ℓ₀, by omega,
          ⟨by omega, by have := H.e₀_le; omega, hℓ₀, by omega, hlo⟩, h1, h2, h3, h4⟩⟩
    have hX : ∀ c, RemSet mm nn rr ss F vk yt L c ↔
        InRect mm nn ((xt : Int) - e₀, (yt : Int) - nn) c := by
      intro c
      unfold RemSet InRect
      constructor
      · rintro ⟨x, y, rfl, hr⟩
        obtain ⟨h1, h2, h3, h4⟩ := (hrem x y).mp hr
        dsimp only
        omega
      · rintro ⟨h1, h2, h3, h4⟩
        dsimp only at h1 h2 h3 h4
        exact ⟨c.1.toNat, c.2.toNat, Prod.ext (by dsimp only; omega) (by dsimp only; omega),
          (hrem _ _).mpr ⟨by omega, by omega, by omega, by omega⟩⟩
    have he := H.e₀_lt
    have hn := H.nn_pos
    have hin' : InRect mm nn ((xt : Int) - e₀, (yt : Int) - nn) ((xt : Int), (yt : Int) - 1) := by
      unfold InRect; dsimp only; omega
    refine ⟨fun c hc => ?_, ?_, ⟨_, (hX _).mpr hin'⟩, ?_, ⟨_, ((xt : Int), (yt : Int)),
      (hX _).mpr hin', ?_, ?_⟩⟩
    · obtain ⟨x, y, rfl, hr⟩ := hc
      obtain ⟨h1, h2, h3, h4⟩ := (hrem x y).mp hr
      have := hR.2.2.1
      have := H.yt_le
      exact ⟨x, y, rfl, hR.2.2.2 x y (by omega) (by omega) h1 h2 h3 h4⟩
    · refine ⟨[(mm, nn, ((xt : Int) - e₀, (yt : Int) - nn))], tiling_cons
        (isRectTiling_nil _ _ (fun c hc => hc)) List.mem_cons_self (fun c _ h => h)
        (fun c => ⟨fun hc => Or.inl ((hX c).mp hc), fun hc => ?_⟩)⟩
      rcases hc with hc | hc
      · exact (hX c).mpr hc
      · exact hc.elim
    · intro c d hc hd
      exact (joined_rect _ _ _ c d ((hX c).mp hc) ((hX d).mp hd)).mono
        (fun z hz => (hX z).mpr hz)
    · rintro ⟨x, y, e, hv⟩
      obtain ⟨e1, e2⟩ := natCell_eq e
      dsimp only at e1 e2
      have ex : x = xt := by omega
      have ey : y = yt := by omega
      subst ex ey
      exact hout hv
    · unfold Adjacent; dsimp only; omega

end Tiling.Rect2
