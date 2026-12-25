module

public import Tiling.Rect2.MachGWalkE
public import Tiling.Rect2.GenCoset
import Lean.Elab.Tactic.Omega

/-!
# Heights of the edges of a boundary walk, read from codes

The height of the node of the kind `k` of an element `g` of `FP m s` (its distance from the
root of the kind `ρ` in the tree of cosets) depends only on the number `e` of syllables of `g`,
the code `cl` of its last syllable and the code `c0` of its first syllable (`height_codes`):
the shortest element of the coset drops the last syllable if it has the kind `k`, and the
height is its length plus one if it is empty and `k ≠ ρ`, or if it starts with a syllable of
the kind `!ρ`. The kind of a syllable is read from its code (`codeAt_kind`): codes below `m`
are powers of `H`, codes above `m` powers of `V`.

A step of the walk at the time `t` runs along an edge of the boundary; its node is the node of
the kind of the step (horizontal for east and west) of the label at the time `t`, and its
height is `walkEdgeHt`. On words whose window `kW` holds a walk with its labels, the formula
`edgeHtF` reads this height (`edgeHtW_iff`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-! ## Kinds of codes -/

/-- The code `c` has the kind `k`: below `m` for `k = true`, above `m` for `k = false`. -/
def CodeKind (m : Nat) (k : Bool) (c : Nat) : Prop := if k then c < m else m < c

/-- The syllables of a reduced word have exponents between `1` and the period minus one. -/
theorem red_mem {m s : Nat} : ∀ {l : List (Bool × Nat)}, Red m s l → ∀ y, y ∈ l →
    0 < y.2 ∧ y.2 < per m s y.1
  | [], _, y, hy => by cases hy
  | z :: w, hr, y, hy => by
    obtain ⟨h1, h2, _, h4⟩ := hr
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨h1, h2⟩
    · exact red_mem h4 y hy

/-- The syllable number `j` of `g` exists and has the kind given by its code. -/
theorem codeAt_kind {m s : Nat} {g : FP m s} {j c : Nat} (h : codeAt g j = some c) :
    ∃ x, g.word.reverse[j]? = some x ∧ sylCode m x = c ∧ ∀ k, (x.1 = k ↔ CodeKind m k c) := by
  unfold codeAt at h
  cases hj : g.word.reverse[j]? with
  | none => rw [hj] at h; cases h
  | some x =>
    rw [hj] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hx : x ∈ g.word := List.mem_reverse.mp (List.mem_of_getElem? hj)
    obtain ⟨h1, h2⟩ := red_mem g.red x hx
    refine ⟨x, rfl, h, fun k => ?_⟩
    obtain ⟨b, e⟩ := x
    unfold sylCode at h
    unfold CodeKind
    cases b <;> cases k <;> simp only [per] at h2 <;> simp_all <;> omega

/-! ## Heights from codes -/

instance (m : Nat) (k : Bool) (c : Nat) : Decidable (CodeKind m k c) := by
  unfold CodeKind; split <;> infer_instance

/-- The height of the node of the kind `k` with root kind `ρ`, from the number `e ≥ 1` of
syllables, the code `cl` of the last syllable and the code `c0` of the first syllable. -/
def htVal (m : Nat) (ρ k : Bool) (e cl c0 : Nat) : Nat :=
  if CodeKind m k cl then
    (if e = 1 then (if k = ρ then 0 else 1) else e - 1 + (if CodeKind m (!ρ) c0 then 1 else 0))
  else e + (if CodeKind m (!ρ) c0 then 1 else 0)

theorem getLast?_eq_reverse_getElem? {α : Type} (l : List α) : l.getLast? = l.reverse[0]? := by
  rw [← List.head?_reverse, List.head?_eq_getElem?]

/-- **The height of a node from codes.** -/
theorem height_codes {m s : Nat} (ρ k : Bool) (g : FP m s) {e cl c0 : Nat} (he : g.len = e)
    (he1 : 1 ≤ e) (hcl : codeAt g (e - 1) = some cl) (hc0 : codeAt g 0 = some c0) :
    height ρ (nodeOf k g) = htVal m ρ k e cl c0 := by
  obtain ⟨xl, hxl, _, hkl⟩ := codeAt_kind hcl
  obtain ⟨x0, hx0, _, hk0⟩ := codeAt_kind hc0
  obtain ⟨w, hw⟩ := g
  unfold FP.len at he
  dsimp only at he hxl hx0
  cases w with
  | nil => simp at he; omega
  | cons x rest =>
    simp only [List.length_cons] at he
    have hx : xl = x := by
      rw [List.reverse_cons, List.getElem?_append_right (by rw [List.length_reverse]; omega),
        List.length_reverse, show e - 1 - rest.length = 0 by omega] at hxl
      simp at hxl
      exact hxl.symm
    subst hx
    have hf : rest ≠ [] → rest.getLast?.map (·.1) = some x0.1 := by
      intro hne
      have hlt : 0 < rest.reverse.length := by
        rw [List.length_reverse]; exact List.length_pos_iff.mpr hne
      rw [List.reverse_cons, List.getElem?_append_left hlt] at hx0
      rw [getLast?_eq_reverse_getElem?, hx0]; rfl
    have hf' : (xl :: rest).getLast?.map (·.1) = some x0.1 := by
      rw [getLast?_eq_reverse_getElem?, hx0]; rfl
    rw [height_nodeOf]
    unfold htf FP.strip FP.firstKind FP.len htVal
    dsimp only
    by_cases hk : xl.1 = k
    · have hs : FP.stripW k (xl :: rest) = rest := by rw [FP.stripW_cons, ite_eq_left hk]
      simp only [hs]
      rw [ite_eq_left ((hkl k).mp hk)]
      by_cases he' : e = 1
      · have hr : rest = [] := List.length_eq_zero_iff.mp (by omega)
        subst hr
        rw [ite_eq_left he']
        cases k <;> cases ρ <;> simp
      · have hne : rest ≠ [] := fun h' => by rw [h'] at he; simp at he; omega
        rw [ite_eq_right he', hf hne]
        by_cases h0 : x0.1 = !ρ
        · rw [ite_eq_left (Or.inr (by rw [h0])), ite_eq_left ((hk0 _).mp h0)]; omega
        · rw [ite_eq_right (fun h' => h'.elim (fun h1 => by omega)
            (fun h2 => h0 (Option.some.inj h2))), ite_eq_right (fun h' => h0 ((hk0 _).mpr h'))]
          omega
    · have hs : FP.stripW k (xl :: rest) = xl :: rest := by rw [FP.stripW_cons, ite_eq_right hk]
      simp only [hs]
      rw [ite_eq_right (fun h' => hk ((hkl k).mpr h'))]
      simp only [List.length_cons]
      rw [hf']
      by_cases h0 : x0.1 = !ρ
      · rw [ite_eq_left (Or.inr (by rw [h0])), ite_eq_left ((hk0 _).mp h0)]; omega
      · rw [ite_eq_right (fun h' => h'.elim (fun h1 => by omega)
          (fun h2 => h0 (Option.some.inj h2))), ite_eq_right (fun h' => h0 ((hk0 _).mpr h'))]
        omega

/-- The height of a node from codes, as a relation (`h = htVal m ρ k e cl c0` for `e ≥ 1`). -/
def HtValP (m : Nat) (ρ k : Bool) (e cl c0 h : Nat) : Prop :=
  (CodeKind m k cl ∧ e = 1 ∧ h = (if k = ρ then 0 else 1)) ∨
  (CodeKind m k cl ∧ 2 ≤ e ∧ CodeKind m (!ρ) c0 ∧ h = e) ∨
  (CodeKind m k cl ∧ 2 ≤ e ∧ ¬ CodeKind m (!ρ) c0 ∧ h + 1 = e) ∨
  (¬ CodeKind m k cl ∧ CodeKind m (!ρ) c0 ∧ h = e + 1) ∨
  (¬ CodeKind m k cl ∧ ¬ CodeKind m (!ρ) c0 ∧ h = e)

theorem htValP_iff {m : Nat} {ρ k : Bool} {e cl c0 h : Nat} (he : 1 ≤ e) :
    HtValP m ρ k e cl c0 h ↔ h = htVal m ρ k e cl c0 := by
  unfold HtValP htVal
  by_cases h1 : CodeKind m k cl <;> by_cases h2 : CodeKind m (!ρ) c0 <;>
    by_cases h3 : e = 1 <;> simp [h1, h2, h3] <;> omega

/-- The node of the kind `k` of the label at the time `t` of the walk in the window `kW` has the
height `h` (root of the kind `ρ`, codes of `FP m s`). -/
def NodeHtW (kW m : Nat) (ρ k : Bool) (w : Word) (L t h : Nat) : Prop :=
  (WBit w L kW 1 t 0 0 ∧ h = (if k = ρ then 0 else 1)) ∨
  (∃ e, e < L + 1 ∧ 1 ≤ e ∧ WBit w L kW 1 t e 0 ∧ ∃ cl, cl < L + 1 ∧
    WBit w L kW 2 t (e - 1) cl ∧ ∃ c0, c0 < L + 1 ∧ WBit w L kW 2 t 0 c0 ∧
      HtValP m ρ k e cl c0 h)

/-- The kind of a step between two points: horizontal (`true`) if the ordinates agree. -/
def stepKind (p q : Cell) : Bool := decide (q.2 = p.2)

theorem stepKind_of_dirP {dir : Nat} {p q : Cell} (h : DirP dir p q) :
    stepKind p q = dKind dir := by
  unfold stepKind dKind
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega

/-- The height of the edge run along by the walk from `o` at the time `t`: the height of the
node of the kind of the step of the label at the time `t`. -/
noncomputable def walkEdgeHt (m s : Nat) (ρ : Bool) (C : Cell → Prop) (o : Cell) (t : Nat) : Nat :=
  height ρ (nodeOf (stepKind (bwalk C o t) (bwalk C o (t + 1))) (blab m s C o t))

/-- The walk in the window `kW` runs along an edge of the height `h` at the time `t`. -/
def EdgeHtW (kW m : Nat) (ρ : Bool) (w : Word) (L t h : Nat) : Prop :=
  ∃ dir, dir < 4 ∧ MoveG kW w L dir t ∧ NodeHtW kW m ρ (dKind dir) w L t h

section formulas

variable {n : Nat}

/-- The formula of `CodeKind`. -/
def kindF (m : Nat) (k : Bool) (c : NumExpr n) : Fm n :=
  if k then Fm.lt c (.const m) else Fm.lt (.const m) c

/-- The formula of `¬ CodeKind`. -/
def notKindF (m : Nat) (k : Bool) (c : NumExpr n) : Fm n :=
  if k then .le (.const m) c else .le c (.const m)

theorem eval_kindF (m : Nat) (k : Bool) (w : Word) (c : NumExpr n) (env : Env n) :
    (kindF m k c).eval w env ↔ CodeKind m k (c.eval env) := by
  unfold kindF CodeKind; cases k <;> simp [NumExpr.eval]

theorem eval_notKindF (m : Nat) (k : Bool) (w : Word) (c : NumExpr n) (env : Env n) :
    (notKindF m k c).eval w env ↔ ¬ CodeKind m k (c.eval env) := by
  unfold notKindF CodeKind; cases k <;> simp [NumExpr.eval]

/-- The formula of `HtValP`. -/
def htValF (m : Nat) (ρ k : Bool) (e cl c0 h : NumExpr n) : Fm n :=
  .or (.and (kindF m k cl) (.and (Fm.eq e (.const 1))
      (Fm.eq h (.const (if k = ρ then 0 else 1)))))
    (.or (.and (kindF m k cl) (.and (.le (.const 2) e) (.and (kindF m (!ρ) c0) (Fm.eq h e))))
      (.or (.and (kindF m k cl) (.and (.le (.const 2) e) (.and (notKindF m (!ρ) c0)
          (Fm.eq (.add h (.const 1)) e))))
        (.or (.and (notKindF m k cl) (.and (kindF m (!ρ) c0) (Fm.eq h (.add e (.const 1)))))
          (.and (notKindF m k cl) (.and (notKindF m (!ρ) c0) (Fm.eq h e))))))

theorem eval_htValF (m : Nat) (ρ k : Bool) (w : Word) (e cl c0 h : NumExpr n) (env : Env n) :
    (htValF m ρ k e cl c0 h).eval w env ↔
      HtValP m ρ k (e.eval env) (cl.eval env) (c0.eval env) (h.eval env) := by
  unfold htValF HtValP
  simp only [Fm.eval_or, Fm.eval_and, Fm.eval_eq, Fm.eval_le, eval_kindF, eval_notKindF,
    NumExpr.eval]

/-- The formula of `NodeHtW`. -/
def nodeHtF (kW m : Nat) (ρ k : Bool) (L t h : NumExpr n) : Fm n :=
  .or (.and (winF kW L (.const 1) t (.const 0) (.const 0))
      (Fm.eq h (.const (if k = ρ then 0 else 1))))
    (.ex (.add L (.const 1)) (.and (.le (.const 1) (.var 0))
      (.and (winF kW L.lift (.const 1) t.lift (.var 0) (.const 0))
        (.ex (.add L.lift (.const 1))
          (.and (winF kW L.lift.lift (.const 2) t.lift.lift (.sub (.var 1) (.const 1)) (.var 0))
            (.ex (.add L.lift.lift (.const 1))
              (.and (winF kW L.lift.lift.lift (.const 2) t.lift.lift.lift (.const 0) (.var 0))
                (htValF m ρ k (.var 2) (.var 1) (.var 0) h.lift.lift.lift))))))))

theorem eval_nodeHtF (kW m : Nat) (ρ k : Bool) (w : Word) (L t h : NumExpr n) (env : Env n) :
    (nodeHtF kW m ρ k L t h).eval w env ↔
      NodeHtW kW m ρ k w (L.eval env) (t.eval env) (h.eval env) := by
  simp only [nodeHtF, NodeHtW, Fm.eval_or, Fm.eval_and, Fm.eval_eq, Fm.eval_le, Fm.eval_ex,
    eval_winF, eval_htValF, NumExpr.eval, NumExpr.eval_lift, extend_zero, extend_at_one,
    extend_at_two]

/-- The formula of `EdgeHtW`. -/
def edgeHtF (kW m : Nat) (ρ : Bool) (L t h : NumExpr n) : Fm n :=
  Fm.anyOf ((List.range 4).map fun dir =>
    .and (moveGF kW dir L t) (nodeHtF kW m ρ (dKind dir) L t h))

theorem eval_edgeHtF (kW m : Nat) (ρ : Bool) (w : Word) (L t h : NumExpr n) (env : Env n) :
    (edgeHtF kW m ρ L t h).eval w env ↔
      EdgeHtW kW m ρ w (L.eval env) (t.eval env) (h.eval env) := by
  simp only [edgeHtF, EdgeHtW, eval_anyOf_range, Fm.eval_and, eval_moveGF, eval_nodeHtF]

end formulas

/-! ## Reading heights on words -/

section reading

variable {kW m s : Nat} {w : Word} {L : Nat} {C : Cell → Prop} {o : Cell}

/-- **Heights of nodes on words.** -/
theorem nodeHtW_iff (hL : 2 ≤ L) (hmsL : m + s ≤ L)
    (hW : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit w L kW a b c d ↔ TWk m s C o a b c d))
    (ρ k : Bool) {t h : Nat} (ht : t ≤ L) :
    NodeHtW kW m ρ k w L t h ↔ height ρ (nodeOf k (blab m s C o t)) = h := by
  have hlen : (blab m s C o t).len ≤ L := Nat.le_trans (len_blab_le C o t) ht
  have rdD : ∀ e, e ≤ L → (WBit w L kW 1 t e 0 ↔ (blab m s C o t).len = e) := by
    intro e he
    rw [hW 1 t e 0 (by omega) ht he (by omega)]
    unfold TWk
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, _, h2⟩ | ⟨h3, _⟩)
      · omega
      · exact h2
      · omega
    · intro h2; exact Or.inr (Or.inl ⟨rfl, rfl, h2⟩)
  have rdL : ∀ j c, j ≤ L → c ≤ L → (WBit w L kW 2 t j c ↔ codeAt (blab m s C o t) j = some c) := by
    intro j c hj hc
    rw [hW 2 t j c (by omega) ht hj hc]
    unfold TWk
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
      · omega
      · omega
      · exact h2
    · intro h2; exact Or.inr (Or.inr ⟨rfl, h2⟩)
  have h1 : ∀ g : FP m s, g.len = 0 → height ρ (nodeOf k g) = if k = ρ then 0 else 1 := by
    intro g hg
    rw [FP.eq_one_of_len g hg]
    by_cases hk : k = ρ
    · rw [ite_eq_left hk, hk]; exact height_root ρ
    · rw [ite_eq_right hk, show k = !ρ by cases k <;> cases ρ <;> simp_all]
      exact heigheight_root_other ρ
  constructor
  · rintro (⟨hb, rfl⟩ | ⟨e, he, he1, hb, cl, hcl, hbl, c0, hc0, hb0, hv⟩)
    · exact h1 _ ((rdD 0 (by omega)).mp hb)
    · have hle := (rdD e (by omega)).mp hb
      rw [height_codes ρ k _ hle he1 ((rdL _ _ (by omega) (by omega)).mp hbl)
        ((rdL _ _ (by omega) (by omega)).mp hb0), ← (htValP_iff he1).mp hv]
  · intro hh
    by_cases h0 : (blab m s C o t).len = 0
    · exact Or.inl ⟨(rdD 0 (by omega)).mpr h0, by rw [← hh]; exact h1 _ h0⟩
    · have hget : ∀ j, j < (blab m s C o t).len → ∃ c, codeAt (blab m s C o t) j = some c := by
        intro j hj
        unfold codeAt
        have : j < (blab m s C o t).word.reverse.length := by
          rw [List.length_reverse]; unfold FP.len at hj; exact hj
        rw [List.getElem?_eq_getElem this]
        exact ⟨_, rfl⟩
      obtain ⟨cl, hcl⟩ := hget ((blab m s C o t).len - 1) (by omega)
      obtain ⟨c0, hc0⟩ := hget 0 (by omega)
      have b1 := codeAt_bound hcl
      have b0 := codeAt_bound hc0
      refine Or.inr ⟨_, by omega, by omega, (rdD _ hlen).mpr rfl, cl, by omega,
        (rdL _ _ (by omega) (by omega)).mpr hcl, c0, by omega,
        (rdL _ _ (by omega) (by omega)).mpr hc0, (htValP_iff (by omega)).mpr ?_⟩
      rw [← hh]
      exact height_codes ρ k _ rfl (by omega) hcl hc0

/-- **Heights of edges on words.** -/
theorem edgeHtW_iff (hL : 2 ≤ L) (hmsL : m + s ≤ L)
    (hW : ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → (WBit w L kW a b c d ↔ TWk m s C o a b c d))
    (hbd : ∀ c, C c → 1 ≤ c.1 ∧ c.1 < L ∧ 1 ≤ c.2 ∧ c.2 < L) (ho : Topo.BoundaryPoint C o)
    (ρ : Bool) {t h : Nat} (ht : t < L) :
    EdgeHtW kW m ρ w L t h ↔ walkEdgeHt m s ρ C o t = h := by
  have rdW : ∀ i x y, i ≤ L → x ≤ L → y ≤ L →
      (WBit w L kW 0 i x y ↔ bwalk C o i = ((x : Int), (y : Int))) := by
    intro i x y hi hx hy
    rw [hW 0 i x y (by omega) hi hx hy]
    unfold TWk
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
      · exact h2
      · omega
      · omega
    · intro h2; exact Or.inl ⟨rfl, h2⟩
  unfold walkEdgeHt
  constructor
  · rintro ⟨dir, hd4, ⟨_, px, hpx, py, hpy, qx, hqx, qy, hqy, h1, h2, hdir⟩, hn⟩
    have e1 := (rdW _ _ _ (by omega) (by omega) (by omega)).mp h1
    have e2 := (rdW _ _ _ (by omega) (by omega) (by omega)).mp h2
    have hdp := (dirW_iff hd4 px py qx qy).mp hdir
    rw [← e1, ← e2] at hdp
    rw [stepKind_of_dirP hdp]
    exact (nodeHtW_iff hL hmsL hW ρ (dKind dir) (by omega)).mp hn
  · intro hh
    obtain ⟨dir, hdir⟩ := exists_dirP (bwalk_bEdge ho t).2
    have hd4 := hdir.lt
    obtain ⟨x₁, y₁, e₁, _, hx₁, _, hy₁⟩ := bwalk_coords_of hbd ho t
    obtain ⟨x₂, y₂, e₂, _, hx₂, _, hy₂⟩ := bwalk_coords_of hbd ho (t + 1)
    rw [stepKind_of_dirP hdir] at hh
    refine ⟨dir, hd4, ⟨by omega, x₁, by omega, y₁, by omega, x₂, by omega, y₂, by omega,
      (rdW _ _ _ (by omega) hx₁ hy₁).mpr e₁, (rdW _ _ _ (by omega) hx₂ hy₂).mpr e₂, ?_⟩,
      (nodeHtW_iff hL hmsL hW ρ (dKind dir) (by omega)).mpr hh⟩
    rw [e₁, e₂] at hdir
    exact (dirW_iff hd4 _ _ _ _).mpr hdir

end reading

end Tiling.Rect2
