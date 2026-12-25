module

public import Tiling.Machines.RegionCheck
public import Tiling.Wang.Cert
import Lean.Elab.Tactic.Omega

/-!
# The check for tilings by Wang tiles

The field `4` of a cell holds the index of its tile. At every side of every cell of the set
the check compares the tile with the tile of the neighbor, or, on a boundary edge, with the
marks of the word.
-/

@[expose] public section

namespace Tiling

open Complexity Complexity.Planar Complexity.Planar.Chk

namespace CellV

/-- The mark of the color `c` on the side `d` of the cell `(x, y)`, in a paired word whose
first component has the length `L`. -/
def markV (u : List Bool) (L x y : Nat) (d : Side) (c : Nat) : Bool :=
  decide (2 * pair (pair x y) (pair d.index c) + 1 < L ∧
    u[L + 1 + (2 * pair (pair x y) (pair d.index c) + 1)]? = some true)

/-- The position of the mark of the color `c` on the side `d` of the current cell. -/
def markPosE (d : Side) (c : X) : X :=
  .add (.mul (k 2) (pairE (pairE (E sx) (E sy)) (pairE (k d.index) c))) (k 1)

/-- A case distinction on a mark of the current cell. -/
def caseMark (d : Side) (c : X) (f : Bool → C) : C :=
  .le (.add (markPosE d c) (k 1)) (E sL)
    (.bit (.add (.add (E sL) (k 1)) (markPosE d c)) (f false) (f false) (f true))
    (f false)

theorem holds_caseMark (u : List Bool) (d : Side) (c : X) (f : Bool → C) (ρ : Fin 16 → Nat) :
    Holds u (caseMark d c f) ρ ↔
      Holds u (f (markV u (ρ sL) (ρ sx) (ρ sy) d (c.eval ρ))) ρ := by
  have e1 : (Ex.add (markPosE d c) (k 1)).eval ρ =
      2 * pair (pair (ρ sx) (ρ sy)) (pair d.index (c.eval ρ)) + 1 + 1 := rfl
  have e2 : (Ex.add (.add (E sL) (k 1)) (markPosE d c)).eval ρ =
      ρ sL + 1 + (2 * pair (pair (ρ sx) (ρ sy)) (pair d.index (c.eval ρ)) + 1) := rfl
  have e3 : (E sL).eval ρ = ρ sL := rfl
  simp only [caseMark, Holds, e1, e2, e3]
  unfold markV
  by_cases h : 2 * pair (pair (ρ sx) (ρ sy)) (pair d.index (c.eval ρ)) + 1 + 1 ≤ ρ sL
  · have h' : 2 * pair (pair (ρ sx) (ρ sy)) (pair d.index (c.eval ρ)) + 1 < ρ sL := by omega
    rcases hb : u[ρ sL + 1 + (2 * pair (pair (ρ sx) (ρ sy)) (pair d.index (c.eval ρ)) + 1)]?
      with _ | _ | _ <;> simp [h, h']
  · have h' : ¬ 2 * pair (pair (ρ sx) (ρ sy)) (pair d.index (c.eval ρ)) + 1 < ρ sL := by omega
    simp [h, h']

/-- In a paired word the marks are the marks of the first component. -/
theorem markV_pair (x w : List Bool) (a b : Nat) (d : Side) (c : Nat) :
    markV (pairWords x w) x.length a b d c = true ↔
      wordMarks x ((a : Int), (b : Int)) d c := by
  unfold markV wordMarks
  simp only [Int.toNat_natCast, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    rw [Vf.pw_x x w h1] at h2
    exact h2
  · intro h
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨hlt, by rw [Vf.pw_x x w hlt]; exact h⟩

/-- The word marks exactly the color `col` on the side `d` of the current cell. -/
def frameC (d : Side) (col : Nat) : C :=
  .both (reqLt (k col) (E sL))
    (.all s11 (E sL) (caseMark d (E s11)
      (fun m => Chk.eq (E s11) (k col) (if m then .ok else .fail) (if m then .fail else .ok))))

theorem holds_frameC (u : List Bool) (ρ : Fin 16 → Nat) (d : Side) (col L x y : Nat)
    (hL : ρ sL = L) (hx : ρ sx = x) (hy : ρ sy = y) :
    Holds u (frameC d col) ρ ↔
      col < L ∧ ∀ c, c < L → (markV u L x y d c = true ↔ c = col) := by
  subst hL hx hy
  have key : ∀ c, Holds u (caseMark d (E s11)
      (fun m => Chk.eq (E s11) (k col) (if m then .ok else .fail) (if m then .fail else .ok)))
      (setSlot ρ s11 c) ↔ (markV u (ρ sL) (ρ sx) (ρ sy) d c = true ↔ c = col) := by
    intro c
    have eL : (setSlot ρ s11 c) sL = ρ sL := setSlot_other ρ (by decide) c
    have ex : (setSlot ρ s11 c) sx = ρ sx := setSlot_other ρ (by decide) c
    have ey : (setSlot ρ s11 c) sy = ρ sy := setSlot_other ρ (by decide) c
    have ec : (E s11).eval (setSlot ρ s11 c) = c := setSlot_same ρ s11 c
    have ek : (k col : X).eval (setSlot ρ s11 c) = col := rfl
    rw [holds_caseMark, eL, ex, ey, ec, holds_eq, ec, ek]
    cases markV u (ρ sL) (ρ sx) (ρ sy) d c <;> by_cases h : c = col <;> simp [h]
  unfold frameC
  rw [holds_both, holds_reqLt, holds_all]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun c hc => (key c).mp (h2 c hc)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun c hc => (key c).mpr (h2 c hc)⟩

/-- The tiles with the indices in the slots `s9` and `s10` agree on the side `d` of the
first. -/
def agreeC (T : List WangTile) (d : Side) : C :=
  listCases s9 T 0 (fun t => listCases s10 T 0
    (fun t' => if t.color d = t'.color d.opposite then .ok else .fail))

theorem holds_agreeC (T : List WangTile) (u : List Bool) (ρ : Fin 16 → Nat) (d : Side)
    (i j : Nat) (h9 : ρ s9 = i) (h10 : ρ s10 = j) :
    Holds u (agreeC T d) ρ ↔
      ∀ t t', T[i]? = some t → T[j]? = some t' → t.color d = t'.color d.opposite := by
  subst h9 h10
  unfold agreeC
  rw [holds_listCases]
  constructor
  · intro h t t' ht ht'
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ht
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp ht'
    have h1 := h (ρ s9) hi (by omega)
    simp only [holds_listCases] at h1
    have h2 := h1 (ρ s10) hj (by omega)
    by_cases hc : T[ρ s9].color d = T[ρ s10].color d.opposite
    · exact hc
    · rw [ite_eq_right hc] at h2
      exact absurd h2 (holds_fail _ _)
  · intro h i' hi' heq
    simp only [holds_listCases]
    intro j' hj' heq'
    have e1 : i' = ρ s9 := by omega
    have e2 : j' = ρ s10 := by omega
    subst e1 e2
    rw [ite_eq_left (h _ _ (List.getElem?_eq_getElem hi') (List.getElem?_eq_getElem hj'))]
    exact holds_ok _ _

/-- The neighbor of the current cell on the side `d`, as expressions. -/
def nbrE : Side → X × X
  | .north => (E sx, .sub (E sy) (k 1))
  | .east => (.add (E sx) (k 1), E sy)
  | .south => (E sx, .add (E sy) (k 1))
  | .west => (.sub (E sx) (k 1), E sy)

variable (K : Nat)

/-- The condition that the check tests at the side `d` of the cell `(x, y)` whose tile has the
index `i`. -/
def WangSideV (T : List WangTile) (u : List Bool) (L x y i : Nat) (d : Side) : Prop :=
  (cellBitV u L (nbrN x y d).1 (nbrN x y d).2 = true →
    (nbrN x y d).1 ≤ L ∧ (nbrN x y d).2 ≤ L ∧
      ∀ t t', T[i]? = some t → T[fieldU K u L (nbrN x y d).1 (nbrN x y d).2 4]? = some t' →
        t.color d = t'.color d.opposite) ∧
  (¬ cellBitV u L (nbrN x y d).1 (nbrN x y d).2 = true →
    ∀ t, T[i]? = some t →
      t.color d < L ∧ ∀ c, c < L → (markV u L x y d c = true ↔ c = t.color d))

/-- The check at the side `d` of the current cell, whose tile has the index in the slot
`s9`. -/
def sideC (T : List WangTile) (d : Side) : C :=
  caseCell (nbrE d).1 (nbrE d).2 (fun b =>
    if b then readG K (nbrE d).1 (nbrE d).2 4 s10 (agreeC T d)
    else listCases s9 T 0 (fun t => frameC d (t.color d)))

theorem holds_sideC (T : List WangTile) (u : List Bool) (ρ : Fin 16 → Nat) (d : Side)
    (L x y i : Nat) (hL : ρ sL = L) (hx : ρ sx = x) (hy : ρ sy = y) (h9 : ρ s9 = i)
    (hwf : AllWF K u L) :
    Holds u (sideC K T d) ρ ↔ WangSideV K T u L x y i d := by
  subst hL hx hy h9
  have hfr : (nbrE d).1.fresh s10 = true ∧ (nbrE d).2.fresh s10 = true := by
    cases d <;> exact ⟨rfl, rfl⟩
  have hev : (nbrE d).1.eval ρ = (nbrN (ρ sx) (ρ sy) d).1 ∧
      (nbrE d).2.eval ρ = (nbrN (ρ sx) (ρ sy) d).2 := by
    cases d <;> exact ⟨rfl, rfl⟩
  unfold sideC WangSideV
  rw [holds_caseCell, hev.1, hev.2]
  by_cases hc : cellBitV u (ρ sL) (nbrN (ρ sx) (ρ sy) d).1 (nbrN (ρ sx) (ρ sy) d).2 = true
  · have key : ∀ v, Holds u (agreeC T d) (setSlot ρ s10 v) ↔ _ := fun v =>
      holds_agreeC T u (setSlot ρ s10 v) d (ρ s9) v (setSlot_other ρ (by decide) v)
        (setSlot_same ρ s10 v)
    rw [hc, ite_eq_left rfl,
      holds_readG K u (nbrE d).1 (nbrE d).2 4 s10 _ ρ (ρ sL) _ _ rfl hev.1 hev.2 hfr.1 hfr.2
        (by decide) (by omega) hwf, key]
    constructor
    · intro h; exact ⟨fun _ => h, fun hn => absurd rfl hn⟩
    · intro h; exact h.1 rfl
  · have hc' : cellBitV u (ρ sL) (nbrN (ρ sx) (ρ sy) d).1 (nbrN (ρ sx) (ρ sy) d).2 = false := by
      cases h : cellBitV u (ρ sL) (nbrN (ρ sx) (ρ sy) d).1 (nbrN (ρ sx) (ρ sy) d).2
      · rfl
      · exact absurd h hc
    rw [hc', ite_eq_right (show ¬ (false = true) by decide), holds_listCases]
    constructor
    · intro h
      refine ⟨fun h' => absurd h' (by decide), fun _ t ht => ?_⟩
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ht
      exact (holds_frameC u ρ d _ (ρ sL) (ρ sx) (ρ sy) rfl rfl rfl).mp (h (ρ s9) hi (by omega))
    · rintro ⟨_, h⟩ i' hi' heq
      have hi : i' = ρ s9 := by omega
      subst hi
      exact (holds_frameC u ρ d _ (ρ sL) (ρ sx) (ρ sy) rfl rfl rfl).mpr
        (h (by decide) _ (List.getElem?_eq_getElem hi'))

theorem forall_side (P : Side → Prop) :
    (∀ d, P d) ↔ P .north ∧ P .east ∧ P .south ∧ P .west := by
  constructor
  · intro h; exact ⟨h _, h _, h _, h _⟩
  · rintro ⟨h1, h2, h3, h4⟩ d; cases d <;> assumption

/-- The checks at the current cell: its tile is a tile of the list, and the four sides are in
order. -/
def wangCellC (T : List WangTile) : C :=
  readG K (E sx) (E sy) 4 s9
    (.both (reqLt (E s9) (k T.length))
      (.both (sideC K T .north) (.both (sideC K T .east)
        (.both (sideC K T .south) (sideC K T .west)))))

theorem holds_wangCellC (T : List WangTile) (u : List Bool) (ρ : Fin 16 → Nat) (L x y : Nat)
    (hL : ρ sL = L) (hx : ρ sx = x) (hy : ρ sy = y) (hwf : AllWF K u L) :
    Holds u (wangCellC K T) ρ ↔ x ≤ L ∧ y ≤ L ∧ fieldU K u L x y 4 < T.length ∧
      ∀ d, WangSideV K T u L x y (fieldU K u L x y 4) d := by
  subst hL hx hy
  have key : ∀ v d, Holds u (sideC K T d) (setSlot ρ s9 v) ↔
      WangSideV K T u (ρ sL) (ρ sx) (ρ sy) v d := fun v d =>
    holds_sideC K T u (setSlot ρ s9 v) d (ρ sL) (ρ sx) (ρ sy) v (setSlot_other ρ (by decide) v)
      (setSlot_other ρ (by decide) v) (setSlot_other ρ (by decide) v) (setSlot_same ρ s9 v) hwf
  have e : ∀ v, (E s9).eval (setSlot ρ s9 v) = v := fun v => setSlot_same ρ s9 v
  unfold wangCellC
  rw [holds_readG K u (E sx) (E sy) 4 s9 _ ρ (ρ sL) (ρ sx) (ρ sy) rfl rfl rfl rfl rfl
      (by decide) (by omega) hwf, forall_side]
  simp only [holds_both, key, holds_reqLt, e]
  exact Iff.rfl

/-- **The check for tilings by Wang tiles.** -/
def wangC (T : List WangTile) : C :=
  allCells (caseCell (E sx) (E sy) (fun c => if c then wangCellC K T else .ok))

theorem holds_wangC (T : List WangTile) (u : List Bool) (ρ : Fin 16 → Nat) (L : Nat)
    (hL : ρ sL = L) (hwf : AllWF K u L) :
    Holds u (wangC K T) ρ ↔
      ∀ x y, x ≤ L → y ≤ L → cellBitV u L x y = true →
        fieldU K u L x y 4 < T.length ∧ ∀ d, WangSideV K T u L x y (fieldU K u L x y 4) d := by
  subst hL
  have key : ∀ a b, Holds u (caseCell (E sx) (E sy)
      (fun c => if c then wangCellC K T else .ok)) (setSlot (setSlot ρ sx a) sy b) ↔
      (cellBitV u (ρ sL) a b = true → a ≤ ρ sL ∧ b ≤ ρ sL ∧
        fieldU K u (ρ sL) a b 4 < T.length ∧
          ∀ d, WangSideV K T u (ρ sL) a b (fieldU K u (ρ sL) a b 4) d) := by
    intro a b
    have eL := cellEnv_other ρ a b sL (by decide) (by decide)
    have ex : (E sx).eval (setSlot (setSlot ρ sx a) sy b) = a := cellEnv_x ρ a b
    have ey : (E sy).eval (setSlot (setSlot ρ sx a) sy b) = b := cellEnv_y ρ a b
    rw [holds_caseCell, eL, ex, ey]
    cases hc : cellBitV u (ρ sL) a b
    · simp
    · rw [ite_eq_left rfl,
        holds_wangCellC K T u _ (ρ sL) a b eL (cellEnv_x ρ a b) (cellEnv_y ρ a b) hwf]
      simp
  unfold wangC
  rw [holds_allCells]
  constructor
  · intro h x y hx hy hc; exact ((key x y).mp (h x y hx hy) hc).2.2
  · intro h a b ha hb; exact (key a b).mpr (fun hc => ⟨ha, hb, h a b ha hb hc⟩)

end CellV

end Tiling
