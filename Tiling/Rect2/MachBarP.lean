module

public import Tiling.Rect2.MachBarRound
public import Tiling.Rect2.MachBarStep
import Lean.Elab.Tactic.Omega

/-!
# A bar and a second rectangle in polynomial time

The machine for the bar `m × 1` and the slab `r × s` (`m, s ≥ 2`, `r ≥ 1`, `gcd(m, r) = 1`)
copies the cells of the input `u` of length `n` into a data part of length
`L = (n + 1)² + m + s + 2`, followed by five empty windows (`initW`), and applies the round
`barStepW` exactly `(n + 1)² + 1` times. It rejects if the flag of the final word is set or a
cell is left (`BarRej`).

The rounds are analyzed on sets (`barSet`, `barFlag`): a round replaces the set by its rest
(`RestS`) and sets the flag if it rejects (`RejectS`). By induction on the number of rounds:

* the sets stay inside the set of the input (`barSet_sub`);
* if the flag is not set, a tiling of the current set gives a tiling of the input
  (`barSet_sound`);
* if the complement of the input is connected and the input has a tiling, the flag stays
  unset, the current set has a tiling, and its complement stays connected
  (`barSet_complete`); the number `L` bounds the number of points of every current set;
* if the flag is not set and the current set is not empty, every earlier round has removed a
  cell (`barSet_progress`).

Since the input has at most `(n + 1)²` cells, no cell is left after the last round unless the
flag is set. Hence the machine decides the tiling language under the promise that the
complement of the set of cells is connected (`barInP`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Counting cells -/

/-- Strengthening a test on a list at one element increases the number of hits. -/
theorem countP_lt_countP {α : Type} {p q : α → Bool} (l : List α)
    (hpq : ∀ x ∈ l, p x = true → q x = true) (hex : ∃ x ∈ l, q x = true ∧ p x = false) :
    l.countP p < l.countP q := by
  induction l with
  | nil =>
    obtain ⟨x, hx, _⟩ := hex
    simp at hx
  | cons a l ih =>
    have hpq' : ∀ y ∈ l, p y = true → q y = true :=
      fun y hy => hpq y (List.mem_cons_of_mem _ hy)
    have hmono : l.countP p ≤ l.countP q := List.countP_mono_left hpq'
    rw [List.countP_cons, List.countP_cons]
    obtain ⟨x, hx, hqx, hpx⟩ := hex
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [ite_eq_left hqx, ite_eq_right (by rw [hpx]; decide)]
      omega
    · have hlt := ih hpq' ⟨x, hx', hqx, hpx⟩
      have ha : (if p a = true then 1 else 0) ≤ (if q a = true then 1 else 0) := by
        by_cases hp : p a = true
        · rw [ite_eq_left hp, ite_eq_left (hpq a List.mem_cons_self hp)]
          exact Nat.le_refl _
        · rw [ite_eq_right hp]
          exact Nat.zero_le _
      omega

/-- The number of cells of `D` in the box `[0, N]²`. -/
noncomputable def boxCount (N : Nat) (D : Cell → Prop) : Nat :=
  (boxCells N).countP (fun c => @decide (D c) (Classical.propDecidable _))

theorem boxCount_le (N : Nat) (D : Cell → Prop) : boxCount N D ≤ (N + 1) * (N + 1) := by
  unfold boxCount
  rw [← length_boxCells N]
  exact List.countP_le_length

/-- Removing a cell of the box decreases the number of cells. -/
theorem boxCount_lt {N : Nat} {D D' : Cell → Prop} (hsub : ∀ c, D' c → D c) {c : Cell}
    (hc : InBox N c) (hD : D c) (hD' : ¬ D' c) : boxCount N D' < boxCount N D := by
  unfold boxCount
  apply countP_lt_countP
  · intro x _ hx
    exact @decide_eq_true _ (Classical.propDecidable _)
      (hsub x (@of_decide_eq_true _ (Classical.propDecidable _) hx))
  · exact ⟨c, (mem_boxCells N c).mpr hc, @decide_eq_true _ (Classical.propDecidable _) hD,
      @decide_eq_false _ (Classical.propDecidable _) hD'⟩

/-- A list of distinct points of a set inside `[1, n)²` has at most `(n + 1)²` elements. -/
theorem length_points_le {D : Cell → Prop} {n : Nat}
    (hD : ∀ c, D c → 1 ≤ c.1 ∧ c.1 < n ∧ 1 ≤ c.2 ∧ c.2 < n) (γ : List Cell) (hnd : γ.Nodup)
    (hγ : ∀ p ∈ γ, IsPoint D p.1 p.2) : γ.length ≤ (n + 1) * (n + 1) := by
  rw [← length_boxCells n]
  apply Topo.length_le_of_nodup hnd
  intro p hp
  rw [mem_boxCells]
  unfold InBox
  rcases hγ p hp with h | h | h | h <;> have := hD _ h <;> dsimp only at this <;> omega

/-! ## One round on the data part -/

/-- **One round on sets.** The data part of the result shows the rest of the data part, and the
flag is set if it was set or the round rejects. -/
theorem barStepW_rest {m r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r) {v : Word}
    {L : Nat} (hlaid : Laid 5 L v) (hL : 2 ≤ L) (hmsL : m + s ≤ L) :
    Laid 5 L (barStepW m r s v) ∧
    (∀ c, dataCells (barStepW m r s v) L c ↔ RestS m r s (dataCells v L) L c) ∧
    ((barStepW m r s v)[1]? = some true ↔
      v[1]? = some true ∨ RejectS m r s (dataCells v L) L) := by
  obtain ⟨hl', hcells, hflag⟩ := barStepW_spec hm hs hr hlaid hL hmsL
  refine ⟨hl', fun c => ?_, hflag⟩
  by_cases hc : 1 ≤ c.1 ∧ 1 ≤ c.2
  · obtain ⟨x, y, rfl⟩ : ∃ x y : Nat, c = ((x : Int), (y : Int)) :=
      ⟨c.1.toNat, c.2.toNat, Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩
    have e1 := inSW_data (w := barStepW m r s v) (L := L) (by rw [hl'.1]; omega) x y
    have e2 := inSW_data (w := v) (L := L) (by rw [hlaid.1]; omega) x y
    show _ ↔ dataCells v L ((x : Int), (y : Int)) ∧ ¬ T4 m r s (dataCells v L) L 0 x y 0
    rw [← e1, ← e2, hcells x y]
  · constructor
    · intro h
      exact absurd (posCells_wordCells _ c h) hc
    · intro h
      exact absurd (posCells_wordCells _ c h.1) hc

/-! ## The rounds -/

/-- The length of the data part for an input of length `n`: `(n + 1)² + m + s + 2`. -/
def barM (m s : Nat) : NumExpr 1 :=
  .add (.mul (.add (.var 0) (.const 1)) (.add (.var 0) (.const 1))) (.const (m + s + 2))

/-- The number of rounds for an input of length `n`: `(n + 1)² + 1`. -/
def barR : NumExpr 1 :=
  .add (.mul (.add (.var 0) (.const 1)) (.add (.var 0) (.const 1))) (.const 1)

/-- The length of the data part for the input `u`. -/
def barL (m s : Nat) (u : Word) : Nat := (barM m s).eval (fun _ => u.length)

theorem barL_eq (m s : Nat) (u : Word) :
    barL m s u = (u.length + 1) * (u.length + 1) + (m + s + 2) := rfl

theorem barR_eval (u : Word) :
    barR.eval (fun _ => u.length) = (u.length + 1) * (u.length + 1) + 1 := rfl

theorem two_le_barL (m s : Nat) (u : Word) : 2 ≤ barL m s u := by
  rw [barL_eq]
  omega

theorem le_barL (m s : Nat) (u : Word) : m + s ≤ barL m s u := by
  rw [barL_eq]
  omega

/-- The word after `k` rounds on the input `u`. -/
def barState (m r s : Nat) (u : Word) (k : Nat) : Word :=
  iter (barStepW m r s) k (initW 5 (barM m s) u)

/-- The set of cells after `k` rounds. -/
def barSet (m r s : Nat) (u : Word) (k : Nat) : Cell → Prop :=
  dataCells (barState m r s u k) (barL m s u)

/-- The flag after `k` rounds: some round has rejected. -/
def barFlag (m r s : Nat) (u : Word) (k : Nat) : Prop := (barState m r s u k)[1]? = some true

theorem barState_succ (m r s : Nat) (u : Word) (k : Nat) :
    barState m r s u (k + 1) = barStepW m r s (barState m r s u k) := iter_succ' _ _ _

theorem isFinite_barSet (m r s : Nat) (u : Word) (k : Nat) : IsFinite (barSet m r s u k) :=
  isFinite_wordCells _

theorem posCells_barSet (m r s : Nat) (u : Word) (k : Nat) : PosCells (barSet m r s u k) :=
  posCells_wordCells _

theorem barSet_zero (m r s : Nat) (u : Word) : barSet m r s u 0 = wordCells u :=
  dataCells_initW 5 (barM m s) u (by
    show u.length ≤ (u.length + 1) * (u.length + 1) + (m + s + 2)
    have := Nat.le_mul_self (u.length + 1)
    omega)

theorem barFlag_zero (m r s : Nat) (u : Word) : ¬ barFlag m r s u 0 :=
  initW_flag 5 (barM m s) u

theorem laid_barState {m r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r) (u : Word)
    (k : Nat) : Laid 5 (barL m s u) (barState m r s u k) := by
  induction k with
  | zero => exact laid_initW 5 (barM m s) u
  | succ k ih =>
    rw [barState_succ]
    exact (barStepW_rest hm hs hr ih (two_le_barL m s u) (le_barL m s u)).1

/-- **One round.** -/
theorem barStep_facts {m r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r) (u : Word)
    (k : Nat) :
    (∀ c, barSet m r s u (k + 1) c ↔ RestS m r s (barSet m r s u k) (barL m s u) c) ∧
    (barFlag m r s u (k + 1) ↔
      barFlag m r s u k ∨ RejectS m r s (barSet m r s u k) (barL m s u)) := by
  have h := barStepW_rest hm hs hr (laid_barState hm hs hr u k) (two_le_barL m s u)
    (le_barL m s u)
  unfold barSet barFlag
  rw [barState_succ]
  exact ⟨h.2.1, h.2.2⟩

/-- The sets stay inside the set of the input. -/
theorem barSet_sub {m r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r) (u : Word) (k : Nat) :
    ∀ c, barSet m r s u k c → wordCells u c := by
  induction k with
  | zero =>
    intro c h
    rwa [barSet_zero] at h
  | succ k ih =>
    intro c h
    exact ih c (((barStep_facts hm hs hr u k).1 c).mp h).1

/-- The number `L` bounds the number of points of every current set. -/
theorem barSet_points {m r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r) (u : Word)
    (k : Nat) (γ : List Cell) (hnd : γ.Nodup)
    (hγ : ∀ p ∈ γ, IsPoint (barSet m r s u k) p.1 p.2) : γ.length ≤ barL m s u := by
  have h := length_points_le (n := u.length)
    (fun c hc => wordCells_bound u c (barSet_sub hm hs hr u k c hc)) γ hnd hγ
  rw [barL_eq]
  omega

/-- **Soundness of the rounds.** If the flag is not set, a tiling of the current set gives a
tiling of the input. -/
theorem barSet_sound {m r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r)
    (hmr : Nat.Coprime m r) (u : Word) (k : Nat) :
    ¬ barFlag m r s u k → Tileable (barSizes m r s) (barSet m r s u k) →
      TileLang (barSizes m r s) u := by
  induction k with
  | zero =>
    intro _ h
    rw [barSet_zero] at h
    exact h
  | succ k ih =>
    intro hf h
    obtain ⟨hc, hfl⟩ := barStep_facts hm hs hr u k
    have hf' : ¬ barFlag m r s u k := fun h' => hf (hfl.mpr (Or.inl h'))
    have hrej : ¬ RejectS m r s (barSet m r s u k) (barL m s u) :=
      fun h' => hf (hfl.mpr (Or.inr h'))
    exact ih hf' (tileable_of_restS hm hs hr hmr (isFinite_barSet m r s u k)
      (posCells_barSet m r s u k) hrej (h.congr hc))

/-- **Completeness of the rounds.** If the complement of the input is connected and the input
has a tiling, the flag is not set, the current set has a tiling, and its complement is
connected. -/
theorem barSet_complete {m r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r)
    (hmr : Nat.Coprime m r) {u : Word} (hu : ComplConn u) (ht : TileLang (barSizes m r s) u)
    (k : Nat) :
    ¬ barFlag m r s u k ∧ Tileable (barSizes m r s) (barSet m r s u k) ∧
      Connected (fun c => ¬ barSet m r s u k c) := by
  induction k with
  | zero =>
    rw [barSet_zero]
    exact ⟨barFlag_zero m r s u, ht, hu⟩
  | succ k ih =>
    obtain ⟨hf, htk, hck⟩ := ih
    obtain ⟨hc, hfl⟩ := barStep_facts hm hs hr u k
    obtain ⟨hrej, ht', hc'⟩ := restS_facts hm hs hr hmr (isFinite_barSet m r s u k)
      (posCells_barSet m r s u k) hck (barSet_points hm hs hr u k) htk
    exact ⟨fun h => (hfl.mp h).elim hf hrej, ht'.congr (fun c => (hc c).symm),
      Topo.connected_congr (fun c => not_congr (hc c).symm) hc'⟩

/-- **Progress of the rounds.** If the flag is not set and the current set is not empty, every
earlier round has removed a cell. -/
theorem barSet_progress {m r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r) (u : Word)
    (k : Nat) :
    ¬ barFlag m r s u k → (∃ c, barSet m r s u k c) →
      boxCount u.length (barSet m r s u k) + k ≤ boxCount u.length (wordCells u) := by
  induction k with
  | zero =>
    intro _ _
    rw [barSet_zero]
    omega
  | succ k ih =>
    intro hf hne
    obtain ⟨hc, hfl⟩ := barStep_facts hm hs hr u k
    have hf' : ¬ barFlag m r s u k := fun h => hf (hfl.mpr (Or.inl h))
    have hrej : ¬ RejectS m r s (barSet m r s u k) (barL m s u) :=
      fun h => hf (hfl.mpr (Or.inr h))
    have hsub : ∀ c, barSet m r s u (k + 1) c → barSet m r s u k c :=
      fun c h => ((hc c).mp h).1
    have hne' : ∃ c, barSet m r s u k c := by
      obtain ⟨c, h⟩ := hne
      exact ⟨c, hsub c h⟩
    obtain ⟨c, hck, hnot⟩ := exists_removed hm hs hr (isFinite_barSet m r s u k)
      (posCells_barSet m r s u k) hrej hne'
    have hle := ih hf' hne'
    have hbox : InBox u.length c := by
      have := wordCells_bound u c (barSet_sub hm hs hr u k c hck)
      unfold InBox
      omega
    have hlt := boxCount_lt hsub hbox hck (fun h => hnot ((hc c).mp h))
    omega

/-! ## The decision -/

/-- The test of the final word, in the variables `0` and the length: the flag is set, or the
data part has a cell. -/
def barRejF : Fm 2 :=
  Fm.exLen (winM 5) (.var 1)
    (.or (Fm.one (.const 1))
      (Fm.ex2 (.add (.var 0) (.const 1)) (inSF (.var 2) (.var 1) (.var 0))))

theorem eval_barRejF {w : Word} {L : Nat} (hlen : w.length = L + 5 * quads L) :
    barRejF.eval w (extend 0 (fun _ => w.length)) ↔
      w[1]? = some true ∨ ∃ x, x < L + 1 ∧ ∃ y, y < L + 1 ∧ InSW w L x y := by
  unfold barRejF
  rw [Fm.eval_exLen (monoSize_winM 5) _ _ _ _
    (by simp only [NumExpr.eval, extend_at_one]; exact hlen)]
  simp only [Fm.eval_or, Fm.eval_one, Fm.eval_ex2, eval_inSF, NumExpr.eval, extend_zero,
    extend_at_one, extend_at_two]

/-- The word after the last round. -/
def barFinal (m r s : Nat) (u : Word) : Word := barState m r s u (barR.eval (fun _ => u.length))

theorem polyTime_barFinal (m r s : Nat) : PolyTime (barFinal m r s) :=
  polyTime_iter_initW 5 (barM m s) barR (polyTime_barStepW m r s) (length_barStepW m r s)

/-- The machine rejects the input `u`: after the last round the flag is set or a cell is
left. -/
def BarRej (m r s : Nat) (u : Word) : Prop :=
  barRejF.eval (barFinal m r s u) (extend 0 (fun _ => (barFinal m r s u).length))

theorem inP_barRej (m r s : Nat) : InP (BarRej m r s) :=
  inP_of_formula_comp (polyTime_barFinal m r s) barRejF (fun _ => Iff.rfl)

theorem barRej_iff {m r s : Nat} (hm : 2 ≤ m) (hs : 2 ≤ s) (hr : 1 ≤ r) (u : Word) :
    BarRej m r s u ↔ barFlag m r s u (barR.eval (fun _ => u.length)) ∨
      ∃ c, barSet m r s u (barR.eval (fun _ => u.length)) c := by
  have hlaid := laid_barState hm hs hr u (barR.eval (fun _ => u.length))
  have hlen : (barFinal m r s u).length = barL m s u + 5 * quads (barL m s u) := hlaid.1
  have hle : barL m s u ≤ (barState m r s u (barR.eval (fun _ => u.length))).length := by
    rw [hlaid.1]
    omega
  unfold BarRej
  rw [eval_barRejF hlen]
  constructor
  · rintro (h | ⟨x, _, y, _, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, (inSW_data hle x y).mp h⟩
  · rintro (h | ⟨c, hc⟩)
    · exact Or.inl h
    · obtain ⟨x, y, rfl, _, _, hx, hy⟩ :=
        (readsSet_data hle).bound (posCells_barSet m r s u _) hc
      exact Or.inr ⟨x, by omega, y, by omega, (inSW_data hle x y).mpr hc⟩

/-- **The bar case in polynomial time.** For the bar `m × 1` and the rectangle `r × s` with
`m, s ≥ 2`, `r ≥ 1` and `gcd(m, r) = 1`, the tiling language is decided in polynomial time
under the promise that the complement of the set of cells is connected. -/
theorem barInP : BarInP := by
  intro m r s hm hs hr hmr
  refine ⟨fun u => ¬ BarRej m r s u, InP.compl (inP_barRej m r s), fun u hu => ?_⟩
  show ¬ BarRej m r s u ↔ TileLang (barSizes m r s) u
  rw [barRej_iff hm hs hr u]
  constructor
  · intro h
    exact barSet_sound hm hs hr hmr u _ (fun hf => h (Or.inl hf))
      (tileable_of_empty _ _ (fun c hc => h (Or.inr ⟨c, hc⟩)))
  · intro ht
    obtain ⟨hf, _, _⟩ := barSet_complete hm hs hr hmr hu ht (barR.eval (fun _ => u.length))
    rintro (h | hne)
    · exact hf h
    · have h1 := barSet_progress hm hs hr u _ hf hne
      have h2 := boxCount_le u.length (wordCells u)
      rw [barR_eval] at h1
      omega

end Tiling.Rect2
