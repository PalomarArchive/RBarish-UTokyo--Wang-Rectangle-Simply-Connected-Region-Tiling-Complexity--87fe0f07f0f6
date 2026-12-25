module

public import Tiling.Rect2.ExtGroup
import Lean.Elab.Tactic.Omega

/-!
# Markings of positive words and the selection of a run

Positive words in the letters `Z_c` (lists of colors, see `Tiling.Rect2.ExtGroup`) are reduced by
deleting `n` consecutive copies of one letter, which does not change the value since `Z_c^n = 1`.
A *marked word* is a list of pairs `(color, marked)`; its *plain word* forgets the marks and its
*marks* are the marked letters in order. A marking is *good* (`GoodMark`) if at every place just
before a marked letter, and at the end, the plain prefix and its marks have the same value.

* `exists_goodMark`: every positive word has a good marking whose marks form an irreducible
  word. One deletes `n` consecutive copies of a letter as long as possible and marks the letters
  that survive; deleted letters lie between two consecutive survivors, so the deletions never
  cross a marked letter.
* `select`: the counting argument. Let a positive word be cut into pieces
  `U₀ W₀ U₁ W₁ ⋯ W_{k-1} U_k`, and let a good marking have the marks
  `c₀^{L₀} c₁^{L₁} ⋯ c_{k-1}^{L_{k-1}}` (blocks of equal letters, `L_j ≥ 1`). Suppose that `U₀`
  contains no letter `c₀`, `U_k` no letter `c_{k-1}`, no `U_j` contains a letter `c_{j-1}` before
  a letter `c_j`, and `W_j` has at most `L_j` letters. Then some `W_j` consists of exactly `L_j`
  letters `c_j`, all marked, and the prefix before it has the value of the first `j` blocks.
  Indeed, the number of marked letters up to the end of `U_j` never exceeds `L₀ + ⋯ + L_{j-1}`:
  otherwise `U_j` would contain the last marked letter of block `j - 1` and the first one of block
  `j`, in this order.

Finally, `zexp` turns a word in the `Q_c` into a positive word with the same value: `Q_c^e` is
`Z_c^{e s'}` for an inverse `s'` of `s` modulo `n`.
-/

@[expose] public section

namespace Tiling.Rect2

open FP

/-! ### Marked words -/

/-- The plain word of a marked word. -/
def plainW (mw : List (Int × Bool)) : List Int := mw.map (·.1)

/-- The marked letters of a marked word, in order. -/
def marksW (mw : List (Int × Bool)) : List Int := (mw.filter (·.2)).map (·.1)

theorem plainW_append (a b : List (Int × Bool)) : plainW (a ++ b) = plainW a ++ plainW b :=
  List.map_append

theorem marksW_append (a b : List (Int × Bool)) : marksW (a ++ b) = marksW a ++ marksW b := by
  unfold marksW
  rw [List.filter_append, List.map_append]

theorem marksW_sublist (a : List (Int × Bool)) : (marksW a).Sublist (plainW a) :=
  List.filter_sublist.map _

/-- A marking is good: whenever the marked word is split as `a ++ b` with `b` empty or starting
with a marked letter, the plain word of `a` and its marks have the same value. -/
def GoodMark (r n s : Nat) (mw : List (Int × Bool)) : Prop :=
  ∀ a b : List (Int × Bool), mw = a ++ b → (b = [] ∨ ∃ c b', b = (c, true) :: b') →
    ∀ g : FP r n, g.zw s (plainW a) = g.zw s (marksW a)

theorem GoodMark.value {r n s : Nat} {mw : List (Int × Bool)} (h : GoodMark r n s mw)
    (g : FP r n) : g.zw s (plainW mw) = g.zw s (marksW mw) :=
  h mw [] (List.append_nil mw).symm (Or.inl rfl) g

theorem zw_replicate_n {r n : Nat} (g : FP r n) (s : Nat) (c : Int) :
    g.zw s (List.replicate n c) = g := by
  rw [zw_replicate, qz_of_dvd g c ⟨(s : Int), Int.mul_comm _ _⟩]

/-- The marking of a word in which every letter is marked. -/
theorem goodMark_all (r n s : Nat) (u : List Int) :
    GoodMark r n s (u.map (·, true)) := by
  intro a b e _ g
  have : marksW a = plainW a := by
    unfold marksW plainW
    rw [List.filter_eq_self.mpr]
    intro x hx
    have hx' : x ∈ u.map (·, true) := by rw [e]; exact List.mem_append_left _ hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx'
    rfl
  rw [this]

theorem plainW_all (u : List Int) : plainW (u.map (·, true)) = u := by
  unfold plainW
  rw [List.map_map]
  exact List.map_id' u

theorem marksW_all (u : List Int) : marksW (u.map (·, true)) = u := by
  unfold marksW
  rw [List.filter_eq_self.mpr (by intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; rfl),
    List.map_map]
  exact List.map_id' u

/-- Inserting `n` unmarked copies of a letter keeps a marking good. -/
theorem goodMark_insert {r n s : Nat} (hn : 0 < n) {mx my : List (Int × Bool)} (c : Int)
    (h : GoodMark r n s (mx ++ my)) :
    GoodMark r n s (mx ++ List.replicate n (c, false) ++ my) := by
  intro a b e hb g
  have hR : ∀ z, z ∈ List.replicate n (c, false) → z.2 = false := by
    intro z hz
    rw [(List.mem_replicate.mp hz).2]
  -- a letter of the inserted block cannot start `b`
  have hstart : ∀ d : List (Int × Bool), d ≠ [] → (∀ z, z ∈ d → z.2 = false) →
      ∀ my', b ≠ d ++ my' := by
    intro d hd hdz my' eb
    rcases hb with hb | ⟨c', b', hb⟩
    · rw [hb] at eb
      cases d with
      | nil => exact hd rfl
      | cons z d => cases eb
    · rw [hb] at eb
      cases d with
      | nil => exact hd rfl
      | cons z d =>
        simp only [List.cons_append, List.cons.injEq] at eb
        have := hdz z List.mem_cons_self
        rw [← eb.1] at this
        cases this
  have e' : a ++ b = mx ++ (List.replicate n (c, false) ++ my) := by
    rw [← List.append_assoc]; exact e.symm
  have hmarks : marksW (List.replicate n (c, false)) = [] := by
    unfold marksW
    rw [List.filter_replicate]
    simp
  have hplain : ∀ g' : FP r n, g'.zw s (plainW (List.replicate n (c, false))) = g' := by
    intro g'
    unfold plainW
    rw [List.map_replicate, zw_replicate_n]
  rcases List.append_eq_append_iff.mp e' with ⟨a', h1, h2⟩ | ⟨bs, h1, h2⟩
  · -- `a` is a prefix of `mx`
    cases a' with
    | nil =>
      exfalso
      rw [List.nil_append] at h2
      exact hstart (List.replicate n (c, false)) (by cases n <;> simp_all) hR my h2
    | cons z a'' =>
      have h3 : mx ++ my = a ++ (z :: a'' ++ my) := by rw [h1, List.append_assoc]
      apply h a _ h3 _ g
      right
      rcases hb with hb | ⟨c'', b', hb⟩
      · rw [hb] at h2; cases h2
      · rw [hb] at h2
        simp only [List.cons_append, List.cons.injEq] at h2
        exact ⟨c'', a'' ++ my, by rw [h2.1]; rfl⟩
  · -- `a` extends `mx`
    rcases List.append_eq_append_iff.mp h2 with ⟨a', h3, h4⟩ | ⟨c'', h3, h4⟩
    · -- `a = mx ++ replicate ++ a'`
      have h5 : mx ++ my = (mx ++ a') ++ b := by rw [h4, List.append_assoc]
      have := h (mx ++ a') b h5 hb g
      rw [h1, h3, plainW_append, plainW_append, zw_append, zw_append, hplain, ← zw_append,
        ← plainW_append, this, marksW_append, marksW_append, marksW_append, hmarks,
        List.nil_append]
    · -- `b` starts inside the inserted block or right after it
      cases c'' with
      | nil =>
        rw [List.append_nil] at h3
        rw [List.nil_append] at h4
        have := h mx b (by rw [h4]) hb g
        rw [h1, ← h3, plainW_append, marksW_append, zw_append, hplain, hmarks, List.append_nil]
        exact this
      | cons z c3 =>
        exfalso
        have hz : ∀ w, w ∈ z :: c3 → w.2 = false := by
          intro w hw
          apply hR
          rw [h3]
          exact List.mem_append_right _ hw
        exact hstart (z :: c3) (List.cons_ne_nil _ _) hz my h4

/-- Every positive word has a good marking whose marks form an irreducible word. -/
theorem exists_goodMark (r n s : Nat) (hn : 0 < n) :
    ∀ (N : Nat) (u : List Int), u.length ≤ N →
      ∃ mw, plainW mw = u ∧ Irred n (marksW mw) ∧ GoodMark r n s mw := by
  intro N
  induction N with
  | zero =>
    intro u hu
    have h0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0
    refine ⟨[], rfl, ?_, goodMark_all r n s []⟩
    intro x y c e
    have e2 : ([] : List Int) = x ++ List.replicate n c ++ y := e
    have := congrArg List.length e2
    simp at this
    omega
  | succ N ih =>
    intro u hu
    by_cases hred : ∃ x y c, u = x ++ List.replicate n c ++ y
    · obtain ⟨x, y, c, e⟩ := hred
      have hlen : (x ++ y).length ≤ N := by
        have := congrArg List.length e
        simp only [List.length_append, List.length_replicate] at this
        simp only [List.length_append]
        omega
      obtain ⟨mw, h1, h2, h3⟩ := ih (x ++ y) hlen
      obtain ⟨mx, my, h4, h5, h6⟩ := List.map_eq_append_iff.mp h1
      subst h4
      refine ⟨mx ++ List.replicate n (c, false) ++ my, ?_, ?_, goodMark_insert hn c h3⟩
      · rw [e, plainW_append, plainW_append]
        simp only [plainW]
        rw [h5, h6, List.map_replicate]
      · rw [marksW_append, marksW_append]
        rw [marksW_append] at h2
        have : marksW (List.replicate n (c, false)) = [] := by
          unfold marksW
          rw [List.filter_replicate]
          simp
        rw [this, List.append_nil]
        exact h2
    · refine ⟨u.map (·, true), plainW_all u, ?_, goodMark_all r n s u⟩
      rw [marksW_all]
      intro x y c e
      exact hred ⟨x, y, c, e⟩

/-! ### Ordered pairs of colors -/

/-- The word contains no letter `a` before a letter `b`. -/
def NoPair (a b : Int) (u : List Int) : Prop := u.Pairwise (fun x y => ¬ (x = a ∧ y = b))

theorem NoPair.sublist {a b : Int} {u v : List Int} (h : NoPair a b u) (hs : v.Sublist u) :
    NoPair a b v :=
  List.Pairwise.sublist hs h

theorem not_noPair_of_get {a b : Int} {u : List Int} {i : Nat} (h1 : u[i]? = some a)
    (h2 : u[i + 1]? = some b) : ¬ NoPair a b u := by
  intro h
  obtain ⟨hi, e1⟩ := List.getElem?_eq_some_iff.mp h1
  obtain ⟨hj, e2⟩ := List.getElem?_eq_some_iff.mp h2
  have := List.pairwise_iff_getElem.mp h i (i + 1) hi hj (by omega)
  rw [e1, e2] at this
  exact this ⟨rfl, rfl⟩

/-! ### The words of the counting argument -/

/-- The concatenation `U 0 ++ W 0 ++ ⋯ ++ U (i-1) ++ W (i-1)`. -/
def pw (U W : Nat → List Int) : Nat → List Int
  | 0 => []
  | i + 1 => pw U W i ++ U i ++ W i

/-- The target word: blocks `c 0` repeated `L 0` times, …, `c (i-1)` repeated `L (i-1)`
times. -/
def tword (c : Nat → Int) (L : Nat → Nat) : Nat → List Int
  | 0 => []
  | i + 1 => tword c L i ++ List.replicate (L i) (c i)

theorem pw_prefix (U W : Nat → List Int) {i k : Nat} (h : i ≤ k) :
    ∃ rest, pw U W k = pw U W i ++ rest := by
  induction k with
  | zero => exact ⟨[], by rw [Nat.le_zero.mp h]; rfl⟩
  | succ k ih =>
    by_cases hik : i = k + 1
    · exact ⟨[], by rw [hik, List.append_nil]⟩
    · obtain ⟨rest, e⟩ := ih (by omega)
      exact ⟨rest ++ U k ++ W k, by
        show pw U W k ++ U k ++ W k = _
        rw [e]; simp only [List.append_assoc]⟩

theorem tword_prefix (c : Nat → Int) (L : Nat → Nat) {i k : Nat} (h : i ≤ k) :
    ∃ rest, tword c L k = tword c L i ++ rest := by
  induction k with
  | zero => exact ⟨[], by rw [Nat.le_zero.mp h]; rfl⟩
  | succ k ih =>
    by_cases hik : i = k + 1
    · exact ⟨[], by rw [hik, List.append_nil]⟩
    · obtain ⟨rest, e⟩ := ih (by omega)
      exact ⟨rest ++ List.replicate (L k) (c k), by
        show tword c L k ++ List.replicate (L k) (c k) = _
        rw [e, List.append_assoc]⟩

theorem tword_length_succ (c : Nat → Int) (L : Nat → Nat) (i : Nat) :
    (tword c L (i + 1)).length = (tword c L i).length + L i := by
  show (tword c L i ++ List.replicate (L i) (c i)).length = _
  rw [List.length_append, List.length_replicate]

theorem tword_get (c : Nat → Int) (L : Nat → Nat) {i k l : Nat} (hi : i < k) (hl : l < L i) :
    (tword c L k)[(tword c L i).length + l]? = some (c i) := by
  obtain ⟨rest, e⟩ := tword_prefix c L (show i + 1 ≤ k by omega)
  rw [e, List.getElem?_append_left (by rw [tword_length_succ]; omega)]
  show (tword c L i ++ List.replicate (L i) (c i))[(tword c L i).length + l]? = some (c i)
  rw [List.getElem?_append_right (by omega), List.getElem?_replicate,
    ite_eq_left (by omega)]

/-! ### Counting marked letters -/

theorem marksW_take_add (mw : List (Int × Bool)) (p d : Nat) :
    marksW (mw.take (p + d)) = marksW (mw.take p) ++ marksW ((mw.drop p).take d) := by
  rw [List.take_add, marksW_append]

theorem marksW_take_prefix (mw : List (Int × Bool)) (p : Nat) :
    ∃ t, marksW mw = marksW (mw.take p) ++ t :=
  ⟨marksW (mw.drop p), by rw [← marksW_append, List.take_append_drop]⟩

theorem marksW_take_eq (mw : List (Int × Bool)) (p : Nat) :
    marksW (mw.take p) = (marksW mw).take (marksW (mw.take p)).length := by
  obtain ⟨t, e⟩ := marksW_take_prefix mw p
  conv => rhs; rw [e]
  rw [List.take_left' rfl]

theorem plainW_seg (mw : List (Int × Bool)) (p d : Nat) :
    plainW ((mw.drop p).take d) = ((plainW mw).drop p).take d := by
  unfold plainW
  rw [List.map_take, List.map_drop]

/-- A letter of the marks whose index lies between the counts at the two ends of a segment is a
marked letter of the segment. -/
theorem seg_get (mw : List (Int × Bool)) (p d x : Nat)
    (h1 : (marksW (mw.take p)).length ≤ x) (h2 : x < (marksW (mw.take (p + d))).length) :
    (marksW ((mw.drop p).take d))[x - (marksW (mw.take p)).length]? = (marksW mw)[x]? := by
  have e := marksW_take_add mw p d
  obtain ⟨t, e2⟩ := marksW_take_prefix mw (p + d)
  rw [e2, List.getElem?_append_left h2, e, List.getElem?_append_right h1]

theorem seg_count (mw : List (Int × Bool)) (p d : Nat) :
    (marksW (mw.take (p + d))).length ≤ (marksW (mw.take p)).length + d := by
  rw [marksW_take_add, List.length_append]
  have := (marksW_sublist ((mw.drop p).take d)).length_le
  unfold plainW at this
  rw [List.length_map, List.length_take] at this
  omega

/-- The selection of a run: the counting argument. -/
theorem select {r n s : Nat} (k : Nat) (hk : 0 < k) (c : Nat → Int) (L : Nat → Nat)
    (hL : ∀ i, i < k → 0 < L i) (U W : Nat → List Int) (mw : List (Int × Bool))
    (hp : plainW mw = pw U W k ++ U k) (hm : marksW mw = tword c L k) (hg : GoodMark r n s mw)
    (hU0 : c 0 ∉ U 0) (hUk : c (k - 1) ∉ U k)
    (hUi : ∀ i, 0 < i → i < k → NoPair (c (i - 1)) (c i) (U i))
    (hW : ∀ i, i < k → (W i).length ≤ L i) :
    ∃ j, j < k ∧ W j = List.replicate (L j) (c j) ∧
      ∀ g : FP r n, g.zw s (pw U W j ++ U j) = g.zw s (tword c L j) := by
  obtain ⟨cnt, hcnt⟩ : ∃ f : Nat → Nat, ∀ p, f p = (marksW (mw.take p)).length :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ f : Nat → Nat, ∀ i, f i = (pw U W i).length := ⟨_, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ f : Nat → Nat, ∀ i, f i = (tword c L i).length := ⟨_, fun _ => rfl⟩
  have hPs : ∀ i, P (i + 1) = P i + (U i).length + (W i).length := by
    intro i
    rw [hP, hP]
    show (pw U W i ++ U i ++ W i).length = _
    simp only [List.length_append]
  have hNs : ∀ i, N (i + 1) = N i + L i := by
    intro i; rw [hN, hN]; exact tword_length_succ c L i
  have hcount : ∀ p d, cnt (p + d) ≤ cnt p + d := by
    intro p d; rw [hcnt, hcnt]; exact seg_count mw p d
  have hcnt0 : cnt 0 = 0 := by rw [hcnt]; rfl
  -- the global word around the pieces
  have eG : ∀ i, i < k → ∃ rest, plainW mw = (pw U W i ++ U i) ++ (W i ++ rest) := by
    intro i hi
    obtain ⟨rest, e⟩ := pw_prefix U W (show i + 1 ≤ k by omega)
    refine ⟨rest ++ U k, ?_⟩
    rw [hp, e]
    show pw U W i ++ U i ++ W i ++ rest ++ U k = _
    simp only [List.append_assoc]
  have segU : ∀ i, i ≤ k → ((plainW mw).drop (P i)).take (U i).length = U i := by
    intro i hi
    rw [hP]
    by_cases hik : i = k
    · rw [hp, hik, List.drop_left' rfl, List.take_of_length_le (Nat.le_refl _)]
    · obtain ⟨rest, e⟩ := eG i (by omega)
      rw [e, List.append_assoc, List.drop_left' rfl, List.take_left' rfl]
  have segW : ∀ i, i < k →
      ((plainW mw).drop (P i + (U i).length)).take (W i).length = W i := by
    intro i hi
    obtain ⟨rest, e⟩ := eG i hi
    rw [hP, e, ← List.length_append, List.drop_left' rfl, List.take_left' rfl]
  have takeE : ∀ i, i < k → (plainW mw).take (P i + (U i).length) = pw U W i ++ U i := by
    intro i hi
    obtain ⟨rest, e⟩ := eG i hi
    rw [hP, e, ← List.length_append, List.take_left' rfl]
  have hcnt_tot : cnt (P k + (U k).length) = N k := by
    have hl : mw.length = (plainW mw).length := by unfold plainW; rw [List.length_map]
    rw [hcnt, hN, List.take_of_length_le, hm]
    rw [hl, hp, hP, List.length_append]
    exact Nat.le_refl _
  -- a marked letter in a segment lies in the plain segment
  have mem_seg : ∀ p d x y, cnt p ≤ x → x < cnt (p + d) → (tword c L k)[x]? = some y →
      y ∈ ((plainW mw).drop p).take d := by
    intro p d x y h1 h2 h3
    rw [hcnt] at h1 h2
    have := seg_get mw p d x h1 h2
    rw [hm, h3] at this
    rw [← plainW_seg]
    exact (marksW_sublist _).mem (List.mem_of_getElem? this)
  have pair_seg : ∀ p d x a b, cnt p ≤ x → x + 1 < cnt (p + d) → (tword c L k)[x]? = some a →
      (tword c L k)[x + 1]? = some b → ¬ NoPair a b (((plainW mw).drop p).take d) := by
    intro p d x a b h1 h2 h3 h4 hnp
    rw [hcnt] at h1 h2
    have g1 := seg_get mw p d x h1 (by omega)
    have g2 := seg_get mw p d (x + 1) (by omega) h2
    rw [hm, h3] at g1
    rw [hm, h4, show x + 1 - (marksW (mw.take p)).length =
      x - (marksW (mw.take p)).length + 1 by omega] at g2
    rw [← plainW_seg] at hnp
    exact not_noPair_of_get g1 g2 (hnp.sublist (marksW_sublist _))
  have tget : ∀ i l, i < k → l < L i → (tword c L k)[N i + l]? = some (c i) := by
    intro i l hi hl; rw [hN]; exact tword_get c L hi hl
  -- a run is found when the count reaches the end of a block at the end of its `W`
  have found : ∀ i, i < k → cnt (P i + (U i).length) ≤ N i → cnt (P (i + 1)) = N (i + 1) →
      ∃ j, j < k ∧ W j = List.replicate (L j) (c j) ∧
        ∀ g : FP r n, g.zw s (pw U W j ++ U j) = g.zw s (tword c L j) := by
    intro i hi h1 h2
    have hseg := hcount (P i + (U i).length) (W i).length
    rw [← hPs, h2, hNs] at hseg
    have hWi := hW i hi
    have hcE : cnt (P i + (U i).length) = N i := by omega
    have hWL : (W i).length = L i := by omega
    have hms := marksW_take_add mw (P i + (U i).length) (W i).length
    rw [← hPs] at hms
    have hmsl : (marksW ((mw.drop (P i + (U i).length)).take (W i).length)).length = L i := by
      have := congrArg List.length hms
      rw [List.length_append, ← hcnt, ← hcnt, h2, hcE, hNs] at this
      omega
    have hsegW := segW i hi
    rw [← plainW_seg] at hsegW
    have hsub := marksW_sublist ((mw.drop (P i + (U i).length)).take (W i).length)
    rw [hsegW] at hsub
    have hmsW := hsub.eq_of_length (by rw [hmsl, hWL])
    refine ⟨i, hi, ?_, ?_⟩
    · rw [← hmsW, List.eq_replicate_iff]
      refine ⟨hmsl, ?_⟩
      intro b hb
      obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp hb
      have hl' : l < L i := by
        have := (List.getElem?_eq_some_iff.mp hl).1
        omega
      have g1 := seg_get mw (P i + (U i).length) (W i).length (N i + l)
        (by rw [← hcnt, hcE]; omega)
        (by rw [← hPs, ← hcnt, h2, hNs]; omega)
      rw [← hcnt, hcE, show N i + l - N i = l by omega, hm, tget i l hi hl', hl] at g1
      exact Option.some.inj g1
    · intro g
      have hall : ∀ z, z ∈ (mw.drop (P i + (U i).length)).take (W i).length → z.2 = true := by
        have e1 : ((mw.drop (P i + (U i).length)).take (W i).length).length = (W i).length := by
          have := congrArg List.length hsegW
          unfold plainW at this
          rw [List.length_map] at this
          exact this
        have e2 : (((mw.drop (P i + (U i).length)).take (W i).length).filter
            (fun x : Int × Bool => x.2)).length =
            ((mw.drop (P i + (U i).length)).take (W i).length).length := by
          have := hmsl
          unfold marksW at this
          rw [List.length_map] at this
          rw [this, e1, hWL]
        exact List.length_filter_eq_length_iff.mp e2
      have hne : (mw.drop (P i + (U i).length)).take (W i).length ≠ [] := by
        intro e
        have := congrArg List.length hsegW
        rw [e] at this
        simp only [plainW, List.map_nil, List.length_nil] at this
        have := hL i hi
        omega
      obtain ⟨z, zs, hz⟩ := List.exists_cons_of_ne_nil hne
      have hzt := hall z (by rw [hz]; exact List.mem_cons_self)
      have hb : ∃ c' b', mw.drop (P i + (U i).length) = (c', true) :: b' := by
        have e4 := List.take_append_drop (W i).length (mw.drop (P i + (U i).length))
        rw [hz] at e4
        refine ⟨z.1, zs ++ ((mw.drop (P i + (U i).length)).drop (W i).length), ?_⟩
        refine e4.symm.trans ?_
        obtain ⟨z1, z2⟩ := z
        dsimp only at hzt ⊢
        rw [hzt]
        rfl
      have := hg (mw.take (P i + (U i).length)) (mw.drop (P i + (U i).length))
        (List.take_append_drop _ _).symm (Or.inr hb) g
      have e5 : plainW (mw.take (P i + (U i).length)) = pw U W i ++ U i := by
        unfold plainW
        rw [List.map_take]
        exact takeE i hi
      have e6 : marksW (mw.take (P i + (U i).length)) = tword c L i := by
        rw [marksW_take_eq, ← hcnt, hcE, hm, hN]
        obtain ⟨rest, e⟩ := tword_prefix c L (show i ≤ k by omega)
        rw [e, List.take_left' rfl]
      rw [← e5, ← e6]
      exact this
  -- the main induction
  have key : ∀ d i, i + d + 1 = k → cnt (P i + (U i).length) ≤ N i →
      ∃ j, j < k ∧ W j = List.replicate (L j) (c j) ∧
        ∀ g : FP r n, g.zw s (pw U W j ++ U j) = g.zw s (tword c L j) := by
    intro d
    induction d with
    | zero =>
      intro i hi h1
      have hstep := hcount (P i + (U i).length) (W i).length
      rw [← hPs] at hstep
      have hWi := hW i (by omega)
      have hNi := hNs i
      by_cases h2 : cnt (P (i + 1)) = N (i + 1)
      · exact found i (by omega) h1 h2
      · exfalso
        have hik : i + 1 = k := by omega
        have hlt : cnt (P (i + 1)) < N (i + 1) := by omega
        rw [hik] at hlt
        have hLk := hL (k - 1) (by omega)
        have hx := tget (k - 1) (L (k - 1) - 1) (by omega) (by omega)
        have hNk : N (k - 1) + (L (k - 1) - 1) = N k - 1 := by
          have := hNs (k - 1)
          rw [show k - 1 + 1 = k by omega] at this
          omega
        rw [hNk] at hx
        have hm1 := mem_seg (P k) (U k).length (N k - 1) (c (k - 1)) (by omega)
          (by rw [hcnt_tot]; omega) hx
        rw [segU k (Nat.le_refl _)] at hm1
        exact hUk hm1
    | succ d ih =>
      intro i hi h1
      have hstep := hcount (P i + (U i).length) (W i).length
      rw [← hPs] at hstep
      have hWi := hW i (by omega)
      have hNi := hNs i
      by_cases h2 : cnt (P (i + 1)) = N (i + 1)
      · exact found i (by omega) h1 h2
      · have hlt : cnt (P (i + 1)) < N (i + 1) := by omega
        apply ih (i + 1) (by omega)
        apply Classical.byContradiction
        intro hc
        have hLi := hL i (by omega)
        have hx1 := tget i (L i - 1) (by omega) (by omega)
        have hx2 := tget (i + 1) 0 (by omega) (hL (i + 1) (by omega))
        rw [show N i + (L i - 1) = N (i + 1) - 1 by omega] at hx1
        rw [show N (i + 1) + 0 = N (i + 1) - 1 + 1 by omega] at hx2
        have hp2 := pair_seg (P (i + 1)) (U (i + 1)).length (N (i + 1) - 1) (c i) (c (i + 1))
          (by omega) (by omega) hx1 hx2
        rw [segU (i + 1) (by omega)] at hp2
        have := hUi (i + 1) (by omega) (by omega)
        rw [Nat.add_sub_cancel] at this
        exact hp2 this
  apply key (k - 1) 0 (by omega)
  apply Classical.byContradiction
  intro hc
  have hx := tget 0 0 hk (hL 0 hk)
  have hN0 : N 0 = 0 := by rw [hN]; rfl
  have hP0 : P 0 = 0 := by rw [hP]; rfl
  rw [hN0, Nat.add_zero] at hx
  rw [hN0] at hc
  have := mem_seg (P 0) (U 0).length 0 (c 0) (Nat.le_of_eq (by rw [hP0, hcnt0])) (by omega) hx
  rw [segU 0 (by omega)] at this
  exact hU0 this

/-! ### Words in the `Q_c` as positive words -/

/-- The positive word of a word in the `Q_c`: the letter `Q_c^e` becomes `(e s') mod n` copies of
the color `c mod r`, where `s'` is an inverse of `s` modulo `n`. -/
def zexp (r n : Nat) (s' : Int) (w : List (Int × Int)) : List Int :=
  w.flatMap (fun x => List.replicate ((x.2 * s') % (n : Int)).toNat (x.1 % (r : Int)))

/-- A word in the `Q_c` and its positive word have the same value. -/
theorem qw_eq_zw_zexp {r n s : Nat} (hn : 0 < n) {s' : Int} (hs : (n : Int) ∣ s * s' - 1)
    (g : FP r n) (w : List (Int × Int)) : g.qw w = g.zw s (zexp r n s' w) := by
  induction w generalizing g with
  | nil => rfl
  | cons x w ih =>
    rw [qw_cons, ih]
    unfold zexp
    rw [List.flatMap_cons, zw_append, zw_replicate]
    congr 1
    rw [qz_congr_c g (c := x.1) (c' := x.1 % (r : Int)) (by rw [Int.emod_emod])]
    apply qz_congr_e
    have ht : ((((x.2 * s') % (n : Int)).toNat : Nat) : Int) = (x.2 * s') % (n : Int) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    rw [ht]
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    obtain ⟨a, ha⟩ := hs
    refine ⟨(s : Int) * ((x.2 * s') / n) - x.2 * a, ?_⟩
    rw [Int.emod_def]
    have e1 : (s : Int) * (x.2 * s') = x.2 * (s * s') := Int.mul_left_comm _ _ _
    have e2 : (s : Int) * s' = n * a + 1 := by omega
    rw [e2, Int.mul_add, Int.mul_one, Int.mul_left_comm x.2 (n : Int) a] at e1
    have e3 : (s : Int) * ((n : Int) * (x.2 * s' / n)) = n * (s * (x.2 * s' / n)) :=
      Int.mul_left_comm _ _ _
    rw [Int.mul_sub, e1, e3, Int.mul_sub]
    omega

theorem mem_zexp {r n : Nat} {s' : Int} {w : List (Int × Int)} {c : Int}
    (h : c ∈ zexp r n s' w) : ∃ x, x ∈ w ∧ c = x.1 % (r : Int) := by
  unfold zexp at h
  obtain ⟨x, hx, hc⟩ := List.mem_flatMap.mp h
  exact ⟨x, hx, (List.mem_replicate.mp hc).2⟩

/-- A word in the `Q_c` none of whose letters has the color `c` gives a positive word without the
letter `c`. -/
theorem not_mem_zexp {r n : Nat} {s' : Int} {w : List (Int × Int)} {c : Int}
    (h : ∀ x, x ∈ w → x.1 % (r : Int) ≠ c) : c ∉ zexp r n s' w := by
  intro hc
  obtain ⟨x, hx, e⟩ := mem_zexp hc
  exact h x hx e.symm

/-- A word in the `Q_c` without a letter of the color `a` before a letter of the color `b` gives
a positive word without the letter `a` before the letter `b`. -/
theorem noPair_zexp {r n : Nat} {s' : Int} {w : List (Int × Int)} {a b : Int} (hab : a ≠ b)
    (h : w.Pairwise (fun x y => ¬ (x.1 % (r : Int) = a ∧ y.1 % (r : Int) = b))) :
    NoPair a b (zexp r n s' w) := by
  unfold NoPair zexp
  rw [List.pairwise_flatMap]
  refine ⟨fun x _ => List.pairwise_replicate.mpr (Or.inr (fun h' => hab (h'.1.symm.trans h'.2))),
    ?_⟩
  apply h.imp
  intro x y hxy u hu v hv
  rw [(List.mem_replicate.mp hu).2, (List.mem_replicate.mp hv).2]
  exact hxy

end Tiling.Rect2
