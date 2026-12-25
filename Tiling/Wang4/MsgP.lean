module

public import Tiling.Wang4.MsgRules
public import Tiling.Poly.RegionTest
import Lean.Elab.Tactic.Omega

/-!
# Messages of special-column words: the tiling problem is in P

The facts of the algorithm are computed by one stage of the rule `msgBody` on the input word,
padded with `12` zeros so that the kinds of facts are admissible coordinates. The relation of
the stage is exactly the set of facts (`msg_exact`). A word is a yes-instance exactly if its
set of cells is a region, its frame is well formed, and at the west end of every row the fact
`suf` holds with the color of the frame (`msg_check_iff`, `exists_tiling_iff_accept`).

Hence, **if the rows of tiles of a list of binary tiles show special-column words on their
north sides, the tiling problem is in P** (`wangTiling_inP_of_rowShape`).
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo Tiling.Poly Complexity Complexity.StackTableauEmitter

/-- The facts of the algorithm for the quadruple `(x, y, a, kind)`. -/
def MsgSem (T : List WangTile) (γ : Nat) (u : Word) (x y a k : Nat) : Prop :=
  (∃ fN fS, k = kPre fN fS ∧
    Holds T γ (wordCells u) (frameOfWord u) (.pre ((x : Int), (y : Int)) a fN fS)) ∨
  (∃ fN fS, k = kSuf fN fS ∧
    Holds T γ (wordCells u) (frameOfWord u) (.suf ((x : Int), (y : Int)) a fN fS)) ∨
  (∃ v, IsVert v ∧ k = kKey v ∧ a = 0 ∧
    Holds T γ (wordCells u) (frameOfWord u) (.key v ((x : Int), (y : Int)))) ∨
  (∃ v, IsVert v ∧ k = kZero v ∧ a = 0 ∧
    Holds T γ (wordCells u) (frameOfWord u) (.zero v ((x : Int), (y : Int))))

section Sem

variable {T : List WangTile} {γ : Nat} {u : Word}

theorem sem_pre {x y a : Nat} {fN fS : Bool} (h : MsgSem T γ u x y a (kPre fN fS)) :
    Holds T γ (wordCells u) (frameOfWord u) (.pre ((x : Int), (y : Int)) a fN fS) := by
  have := kPre_lt fN fS
  rcases h with ⟨fN', fS', hk, h⟩ | ⟨fN', fS', hk, -⟩ | ⟨v, hv, hk, -, -⟩ | ⟨v, hv, hk, -, -⟩
  · obtain ⟨rfl, rfl⟩ := kPre_inj hk
    exact h
  · have := kSuf_ge fN' fS'; omega
  · have := kKey_vert hv; omega
  · have := kZero_vert hv; omega

theorem sem_suf {x y a : Nat} {fN fS : Bool} (h : MsgSem T γ u x y a (kSuf fN fS)) :
    Holds T γ (wordCells u) (frameOfWord u) (.suf ((x : Int), (y : Int)) a fN fS) := by
  have := kSuf_ge fN fS
  rcases h with ⟨fN', fS', hk, -⟩ | ⟨fN', fS', hk, h⟩ | ⟨v, hv, hk, -, -⟩ | ⟨v, hv, hk, -, -⟩
  · have := kPre_lt fN' fS'; omega
  · obtain ⟨rfl, rfl⟩ := kSuf_inj hk
    exact h
  · have := kKey_vert hv; omega
  · have := kZero_vert hv; omega

theorem sem_key {x y a : Nat} {v : Side} (hv : IsVert v) (h : MsgSem T γ u x y a (kKey v)) :
    Holds T γ (wordCells u) (frameOfWord u) (.key v ((x : Int), (y : Int))) := by
  have := kKey_vert hv
  rcases h with ⟨fN', fS', hk, -⟩ | ⟨fN', fS', hk, -⟩ | ⟨v', hv', hk, -, h⟩ | ⟨v', hv', hk, -, -⟩
  · have := kPre_lt fN' fS'; omega
  · have := kSuf_ge fN' fS'; omega
  · rw [kKey_inj hv hv' hk]
    exact h
  · have := kZero_vert hv'; omega

theorem sem_zero {x y a : Nat} {v : Side} (hv : IsVert v) (h : MsgSem T γ u x y a (kZero v)) :
    Holds T γ (wordCells u) (frameOfWord u) (.zero v ((x : Int), (y : Int))) := by
  have := kZero_vert hv
  rcases h with ⟨fN', fS', hk, -⟩ | ⟨fN', fS', hk, -⟩ | ⟨v', hv', hk, -, -⟩ | ⟨v', hv', hk, -, h⟩
  · have := kPre_lt fN' fS'; omega
  · have := kSuf_ge fN' fS'; omega
  · have := kKey_vert hv'; omega
  · rw [kZero_inj hv hv' hk]
    exact h

end Sem

theorem frameOfWord_le (u : Word) (c : Cell) (s : Side) : frameOfWord u c s ≤ u.length := by
  unfold frameOfWord
  cases h : (List.range u.length).find? (fun k => decide (wordMarks u c s k)) with
  | none => exact Nat.zero_le _
  | some k =>
    have := List.mem_range.mp (List.mem_of_find?_eq_some h)
    show k ≤ u.length
    omega

theorem le_of_isBinary {t : WangTile} (h : IsBinary t) (s : Side) : t.color s ≤ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases s
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-! ## The relation of the stage -/

section Exact

variable {T : List WangTile} {γ : Nat} {u : Word}

/-- The requirement of a step read in a word holds, if the bits of the word are facts. -/
theorem req_holds {w : Word} {N : Nat} (hR : Reads u w N)
    (hs : ∀ x y a k, x ≤ N → y ≤ N → a ≤ N → k ≤ N → CBit w N x y a k → MsgSem T γ u x y a k)
    (h12 : 12 ≤ N) {v : Side} (hv : IsVert v) {x y : Nat}
    (hc : wordCells u ((x : Int), (y : Int))) {f : Bool} {b : Nat} {f' : Bool}
    {req : Option MDesc}
    (hst : StepCore γ (wordCells u) (frameOfWord u) v ((x : Int), (y : Int)) f b f' req)
    (hq : ∀ d, req = some d → descBit w N d) :
    ∀ d, req = some d → Holds T γ (wordCells u) (frameOfWord u) d := by
  obtain ⟨hx, hy⟩ := one_le_of_wordCells hc
  have hnb := neighbor_vert hv x hy
  intro d hd
  rcases hst with ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, -, -, rfl⟩ | ⟨hn, -, -, -, -, rfl⟩ |
    ⟨hn, -, -, -, rfl⟩ | ⟨-, -, -, -, -, rfl⟩
  · cases hd
  · cases hd
  · cases hd
    have hb := hq _ rfl
    rw [hnb] at hb hn ⊢
    simp only [descBit, Int.toNat_natCast] at hb
    obtain ⟨h1, h2⟩ := lt_of_inSW ((hR.cell _ _).mpr hn)
    have := kZero_vert (isVert_opposite hv)
    exact sem_zero (isVert_opposite hv) (hs _ _ _ _ (by omega) (by omega) (by omega) (by omega) hb)
  · cases hd
    have hb := hq _ rfl
    rw [hnb] at hb hn ⊢
    simp only [descBit, Int.toNat_natCast] at hb
    obtain ⟨h1, h2⟩ := lt_of_inSW ((hR.cell _ _).mpr hn)
    have := kKey_vert (isVert_opposite hv)
    exact sem_key (isVert_opposite hv) (hs _ _ _ _ (by omega) (by omega) (by omega) (by omega) hb)
  · cases hd

theorem neighbor_east_natCast (x y : Nat) :
    neighbor ((x : Int), (y : Int)) .east = (((x + 1 : Nat) : Int), (y : Int)) := by
  show ((x : Int) + 1, (y : Int)) = _
  congr 1

theorem neighbor_west_natCast {x : Nat} (hx : 1 ≤ x) (y : Nat) :
    neighbor ((x : Int), (y : Int)) .west = (((x - 1 : Nat) : Int), (y : Int)) := by
  show ((x : Int) - 1, (y : Int)) = _
  congr 1
  omega

/-- Soundness of the rule of a message with a special column. -/
theorem key_sound {w : Word} {N : Nat} (hR : Reads u w N) (hF : FrameOK u)
    (hs : ∀ x y a k, x ≤ N → y ≤ N → a ≤ N → k ≤ N → CBit w N x y a k → MsgSem T γ u x y a k)
    (h12 : 12 ≤ N) (tcol : ∀ t ∈ T, ∀ s, t.color s ≤ N) {v : Side} (hv : IsVert v)
    {x y a k : Nat} (hy : y ≤ N) (h : KeyW T γ w N x y a k v) : MsgSem T γ u x y a k := by
  obtain ⟨hk, ha', hin, hinn, t, ht, fN, fS, fN', fS', ⟨hf, h1⟩, hbp, hst, hie, hbs⟩ := h
  have hc := (hR.cell x y).mp hin
  obtain ⟨h1x, h1y⟩ := one_le_of_wordCells hc
  obtain ⟨hxN, hyN⟩ := lt_of_inSW hin
  have hn : wordCells u (neighbor ((x : Int), (y : Int)) v) := by
    rw [neighbor_vert hv x h1y]
    exact (hR.cell _ _).mp hinn
  have hpre := sem_pre (hs x y t.west (kPre fN fS) (by omega) hy (tcol t ht .west)
    (by have := kPre_lt fN fS; omega) hbp)
  have hsuf := sem_suf (hs (x + 1) y t.east (kSuf fN' fS') (by omega) hy (tcol t ht .east)
    (by have := kSuf_ge fN' fS'; omega) hbs)
  rw [← neighbor_east_natCast x y] at hsuf
  obtain ⟨ro, so, qo⟩ := (stepW_iff hR hF γ hc (isVert_opposite hv)).mp hst
  have hf' := (ifEndW_iff hR hv h1y _).mp hie
  have := Holds.key hv hc hn hpre hf ht rfl h1 so
    (req_holds hR hs h12 (isVert_opposite hv) hc so qo) hf' hsuf
  exact Or.inr (Or.inr (Or.inl ⟨v, hv, hk, ha', this⟩))

/-- Soundness of the rule of a message of zeros. -/
theorem zero_sound {w : Word} {N : Nat} (hR : Reads u w N) (hF : FrameOK u)
    (hs : ∀ x y a k, x ≤ N → y ≤ N → a ≤ N → k ≤ N → CBit w N x y a k → MsgSem T γ u x y a k)
    (h12 : 12 ≤ N) (tcol : ∀ t ∈ T, ∀ s, t.color s ≤ N) {v : Side} (hv : IsVert v)
    {x y a k : Nat} (hy : y ≤ N) (h : ZeroW T γ w N x y a k v) : MsgSem T γ u x y a k := by
  obtain ⟨hk, ha', hin, hinn, hend, t, ht, fN, fS, fN', fS', ⟨hf, h0, hf'⟩, hbp, hst, hbs⟩ := h
  have hc := (hR.cell x y).mp hin
  obtain ⟨h1x, h1y⟩ := one_le_of_wordCells hc
  obtain ⟨hxN, hyN⟩ := lt_of_inSW hin
  have hn : wordCells u (neighbor ((x : Int), (y : Int)) v) := by
    rw [neighbor_vert hv x h1y]
    exact (hR.cell _ _).mp hinn
  have hpre := sem_pre (hs x y t.west (kPre fN fS) (by omega) hy (tcol t ht .west)
    (by have := kPre_lt fN fS; omega) hbp)
  have hsuf := sem_suf (hs (x + 1) y t.east (kSuf fN' fS') (by omega) hy (tcol t ht .east)
    (by have := kSuf_ge fN' fS'; omega) hbs)
  rw [← neighbor_east_natCast x y] at hsuf
  obtain ⟨ro, so, qo⟩ := (stepW_iff hR hF γ hc (isVert_opposite hv)).mp hst
  have := Holds.zero hv hc hn ((endW_iff hR hv h1y).mp hend) hpre hf ht rfl h0 so
    (req_holds hR hs h12 (isVert_opposite hv) hc so qo) hf' hsuf
  exact Or.inr (Or.inr (Or.inr ⟨v, hv, hk, ha', this⟩))

/-- **The relation of the stage is the set of the facts of the algorithm.** -/
theorem msg_exact (hbin : ∀ t ∈ T, IsBinary t) (hF : FrameOK u) {x y a k : Nat}
    (hx : x ≤ (pad (.const 12) u).length) (hy : y ≤ (pad (.const 12) u).length)
    (ha : a ≤ (pad (.const 12) u).length) (hk : k ≤ (pad (.const 12) u).length) :
    CBit (relWord 12 (msgBody T γ) u) (pad (.const 12) u).length x y a k ↔
      MsgSem T γ u x y a k := by
  have hlen : (pad (.const 12) u).length = u.length + 12 := by
    rw [length_pad]; rfl
  have h12 : 12 ≤ (pad (.const 12) u).length := by omega
  have tcol : ∀ t ∈ T, ∀ s, t.color s ≤ (pad (.const 12) u).length := fun t ht s => by
    have := le_of_isBinary (hbin t ht) s; omega
  refine relStage_exact (msgBody T γ) _ (MsgSem T γ u) ?_ ?_ hx hy ha hk
  · -- soundness
    intro w hw hs x y a k hx hy ha hk hbody
    have hR := reads_pad _ u hw.extends
    rw [eval_msgBody] at hbody
    rcases hbody with h | h | h | h | h | h | h | h
    · obtain ⟨hk, hin, hout, hmark⟩ := h
      have hc := (hR.cell x y).mp hin
      obtain ⟨h1, h2⟩ := one_le_of_wordCells hc
      have hw' : ¬ wordCells u (neighbor ((x : Int), (y : Int)) .west) := by
        rw [neighbor_west_natCast h1]
        exact fun h => (outSW_iff_not _ _ _ _).mp hout ((hR.cell _ _).mpr h)
      have ha' := (wordMarks_iff_frameOfWord hF hc hw' a).mp ((hR.mark x y .west a).mp hmark)
      subst ha'
      exact Or.inl ⟨false, false, hk, Holds.pre_start hc hw'⟩
    · obtain ⟨fN', fS', t, ht, fN, fS, hk, ha', hin, hbit, hN, hS⟩ := h
      have hc := (hR.cell _ _).mp hin
      obtain ⟨h1, h2⟩ := one_le_of_wordCells hc
      have hpre := sem_pre (hs (x - 1) y t.west (kPre fN fS) (by omega) hy (tcol t ht .west)
        (by have := kPre_lt fN fS; omega) hbit)
      obtain ⟨rN, sN, qN⟩ := (stepW_iff hR hF γ hc (Or.inl rfl)).mp hN
      obtain ⟨rS, sS, qS⟩ := (stepW_iff hR hF γ hc (Or.inr rfl)).mp hS
      have := Holds.pre_step hpre hc ht rfl sN sS (req_holds hR hs h12 (Or.inl rfl) hc sN qN)
        (req_holds hR hs h12 (Or.inr rfl) hc sS qS)
      rw [neighbor_east_natCast (x - 1) y, ← ha'] at this
      have e : x - 1 + 1 = x := by omega
      rw [e] at this
      exact Or.inl ⟨fN', fS', hk, this⟩
    · obtain ⟨hk, hout, hin, hmark⟩ := h
      have hc := (hR.cell _ _).mp hin
      obtain ⟨h1, h2⟩ := one_le_of_wordCells hc
      have hnot : ¬ wordCells u ((x : Int), (y : Int)) :=
        fun h => (outSW_iff_not _ _ _ _).mp hout ((hR.cell _ _).mpr h)
      have hn : ¬ wordCells u (neighbor (((x - 1 : Nat) : Int), (y : Int)) .east) := by
        rw [neighbor_east_natCast (x - 1) y]
        have e : x - 1 + 1 = x := by omega
        rw [e]
        exact hnot
      have ha' := (wordMarks_iff_frameOfWord hF hc hn a).mp ((hR.mark _ _ .east a).mp hmark)
      have hw' : wordCells u (neighbor ((x : Int), (y : Int)) .west) := by
        rw [neighbor_west_natCast (by omega)]
        exact hc
      have := Holds.suf_end (T := T) (γ := γ) (frame := frameOfWord u) hnot hw'
      rw [neighbor_west_natCast (by omega), ← ha'] at this
      exact Or.inr (Or.inl ⟨false, false, hk, this⟩)
    · obtain ⟨fN, fS, t, ht, fN', fS', hk, ha', hin, hbit, hN, hS⟩ := h
      have hc := (hR.cell _ _).mp hin
      obtain ⟨hxN, hyN⟩ := lt_of_inSW hin
      have hsuf := sem_suf (hs (x + 1) y t.east (kSuf fN' fS') (by omega) hy (tcol t ht .east)
        (by have := kSuf_ge fN' fS'; omega) hbit)
      rw [← neighbor_east_natCast x y] at hsuf
      obtain ⟨rN, sN, qN⟩ := (stepW_iff hR hF γ hc (Or.inl rfl)).mp hN
      obtain ⟨rS, sS, qS⟩ := (stepW_iff hR hF γ hc (Or.inr rfl)).mp hS
      have := Holds.suf_step hsuf hc ht sN sS (req_holds hR hs h12 (Or.inl rfl) hc sN qN)
        (req_holds hR hs h12 (Or.inr rfl) hc sS qS)
      rw [← ha'] at this
      exact Or.inr (Or.inl ⟨fN, fS, hk, this⟩)
    · exact key_sound hR hF hs h12 tcol (Or.inl rfl) hy h
    · exact key_sound hR hF hs h12 tcol (Or.inr rfl) hy h
    · exact zero_sound hR hF hs h12 tcol (Or.inl rfl) hy h
    · exact zero_sound hR hF hs h12 tcol (Or.inr rfl) hy h
  · -- completeness
    intro w hw hcl
    have hR := reads_pad _ u hw.extends
    have key : ∀ d, Holds T γ (wordCells u) (frameOfWord u) d →
        descBit w (pad (.const 12) u).length d := by
      intro d h
      induction h with
      | @pre_start c hc hw =>
        obtain ⟨x, y, rfl, h1, h2, hxl, hyl⟩ := exists_natCell hc
        simp only [descBit, Int.toNat_natCast]
        apply hcl x y _ _ (by omega) (by omega)
          (by have := frameOfWord_le u ((x : Int), (y : Int)) .west; omega)
          (by have := kPre_lt false false; omega)
        rw [eval_msgBody]
        refine Or.inl ⟨rfl, (hR.cell x y).mpr hc, ?_, ?_⟩
        · rw [outSW_iff_not, hR.cell]
          rw [neighbor_west_natCast h1] at hw
          exact hw
        · rw [hR.mark]
          exact wordMarks_frameOfWord (hF _ _ hc hw).1
      | @pre_step c a fN fS fN' fS' t rN rS _ hc ht hw hN hS _ _ ih ihN ihS =>
        obtain ⟨x, y, rfl, h1, h2, hxl, hyl⟩ := exists_natCell hc
        simp only [descBit, Int.toNat_natCast] at ih
        rw [neighbor_east_natCast x y]
        simp only [descBit, Int.toNat_natCast]
        apply hcl (x + 1) y t.east (kPre fN' fS') (by omega) (by omega) (tcol t ht .east)
          (by have := kPre_lt fN' fS'; omega)
        rw [eval_msgBody]
        have e : x + 1 - 1 = x := by omega
        refine Or.inr (Or.inl ⟨fN', fS', t, ht, fN, fS, rfl, rfl, ?_, ?_, ?_, ?_⟩) <;> rw [e]
        · exact (hR.cell x y).mpr hc
        · rw [hw]; exact ih
        · exact (stepW_iff hR hF γ hc (Or.inl rfl)).mpr ⟨rN, hN, ihN⟩
        · exact (stepW_iff hR hF γ hc (Or.inr rfl)).mpr ⟨rS, hS, ihS⟩
      | @suf_end c hc hw =>
        obtain ⟨x', y, hxy, h1, h2, hxl, hyl⟩ := exists_natCell hw
        obtain ⟨cx, cy⟩ := c
        have hxy' : cx - 1 = (x' : Int) ∧ cy = (y : Int) := by
          simp only [neighbor, Prod.mk.injEq] at hxy
          exact hxy
        have hcx : cx = ((x' + 1 : Nat) : Int) := by omega
        have hcy : cy = (y : Int) := hxy'.2
        subst hcx
        subst hcy
        rw [hxy]
        rw [hxy] at hw
        simp only [descBit, Int.toNat_natCast]
        apply hcl (x' + 1) y _ (kSuf false false) (by omega) (by omega)
          (by have := frameOfWord_le u ((x' : Int), (y : Int)) .east; omega)
          (by have := kSuf_ge false false; omega)
        rw [eval_msgBody]
        have e : x' + 1 - 1 = x' := by omega
        have hnot : ¬ wordCells u (neighbor ((x' : Int), (y : Int)) .east) := by
          rw [neighbor_east_natCast]
          exact hc
        refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_, ?_, ?_⟩))
        · rw [outSW_iff_not, hR.cell]
          exact hc
        · rw [e]
          exact (hR.cell x' y).mpr hw
        · rw [e, hR.mark]
          exact wordMarks_frameOfWord (hF _ _ hw hnot).1
      | @suf_step c fN fS fN' fS' t rN rS _ hc ht hN hS _ _ ih ihN ihS =>
        obtain ⟨x, y, rfl, h1, h2, hxl, hyl⟩ := exists_natCell hc
        rw [neighbor_east_natCast x y] at ih
        simp only [descBit, Int.toNat_natCast] at ih ⊢
        apply hcl x y t.west (kSuf fN fS) (by omega) (by omega) (tcol t ht .west)
          (by have := kSuf_ge fN fS; omega)
        rw [eval_msgBody]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨fN, fS, t, ht, fN', fS', rfl, rfl,
          (hR.cell x y).mpr hc, ih, (stepW_iff hR hF γ hc (Or.inl rfl)).mpr ⟨rN, hN, ihN⟩,
          (stepW_iff hR hF γ hc (Or.inr rfl)).mpr ⟨rS, hS, ihS⟩⟩)))
      | @key v c a fN fS fN' fS' t r hv hc hn _ hf ht hw h1 ho _ hf' _ ihp ihq ihs =>
        obtain ⟨x, y, rfl, h1x, h2y, hxl, hyl⟩ := exists_natCell hc
        simp only [descBit, Int.toNat_natCast] at ihp ⊢
        rw [neighbor_east_natCast x y] at ihs
        simp only [descBit, Int.toNat_natCast] at ihs
        apply hcl x y 0 (kKey v) (by omega) (by omega) (by omega)
          (by have := kKey_vert hv; omega)
        rw [eval_msgBody]
        have hkw : KeyW T γ w (pad (.const 12) u).length x y 0 (kKey v) v :=
          ⟨rfl, rfl, (hR.cell x y).mpr hc,
            by rw [neighbor_vert hv x h2y] at hn; exact (hR.cell _ _).mpr hn,
            t, ht, fN, fS, fN', fS', ⟨hf, h1⟩, by rw [hw]; exact ihp,
            (stepW_iff hR hF γ hc (isVert_opposite hv)).mpr ⟨r, ho, ihq⟩,
            (ifEndW_iff hR hv h2y _).mpr hf', ihs⟩
        rcases hv with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hkw))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hkw)))))
      | @zero v c a fN fS fN' fS' t r hv hc hn he _ hf ht hw h0 ho _ hf' _ ihp ihq ihs =>
        obtain ⟨x, y, rfl, h1x, h2y, hxl, hyl⟩ := exists_natCell hc
        simp only [descBit, Int.toNat_natCast] at ihp ⊢
        rw [neighbor_east_natCast x y] at ihs
        simp only [descBit, Int.toNat_natCast] at ihs
        apply hcl x y 0 (kZero v) (by omega) (by omega) (by omega)
          (by have := kZero_vert hv; omega)
        rw [eval_msgBody]
        have hzw : ZeroW T γ w (pad (.const 12) u).length x y 0 (kZero v) v :=
          ⟨rfl, rfl, (hR.cell x y).mpr hc,
            by rw [neighbor_vert hv x h2y] at hn; exact (hR.cell _ _).mpr hn,
            (endW_iff hR hv h2y).mpr he,
            t, ht, fN, fS, fN', fS', ⟨hf, h0, hf'⟩, by rw [hw]; exact ihp,
            (stepW_iff hR hF γ hc (isVert_opposite hv)).mpr ⟨r, ho, ihq⟩, ihs⟩
        rcases hv with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hzw))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hzw))))))
    intro x y a k _ _ _ _ hsem
    rcases hsem with ⟨fN, fS, rfl, h⟩ | ⟨fN, fS, rfl, h⟩ | ⟨v, hv, rfl, rfl, h⟩ |
      ⟨v, hv, rfl, rfl, h⟩
    · have := key _ h
      simp only [descBit, Int.toNat_natCast] at this
      exact this
    · have := key _ h
      simp only [descBit, Int.toNat_natCast] at this
      exact this
    · have := key _ h
      simp only [descBit, Int.toNat_natCast] at this
      exact this
    · have := key _ h
      simp only [descBit, Int.toNat_natCast] at this
      exact this

end Exact

/-! ## The test of the rows -/

/-- The condition on a cell: the cell is not the west end of its row, or the fact `suf` with
both flags `false` holds there with a color marked on its west side. Its variables are `y`,
`x` and `n` (the variables `0`, `1`, `2`). -/
def msgOk : Fm 3 :=
  .or (inSF (.var 2) (.sub (.var 1) (.const 1)) (.var 0))
    (.ex (.add (.var 2) (.const 1))
      (.and (markF (.var 3) (.var 2) (.var 1) .west (.var 0))
        (cbitF (.var 3) (.var 2) (.var 1) (.var 0) (.const (kSuf false false)))))

theorem eval_msgOk (w : Word) (n x y : Nat) :
    msgOk.eval w (extend y (extend x (fun _ => n))) ↔
      InSW w n (x - 1) y ∨
        ∃ a, a < n + 1 ∧ MarkW w n x y .west a ∧ CBit w n x y a (kSuf false false) := by
  simp only [msgOk, Fm.eval_or, Fm.eval_ex, Fm.eval_and, eval_inSF, eval_markF, eval_cbitF,
    NumExpr.eval, extend_zero, extend_at_one, extend_at_two, extend_at_three]

/-- **The test of the algorithm on a word.** For a word whose set of cells is a region and
whose frame is well formed, every cell satisfies `msgOk` on the word of the stage exactly if
every row is accepted. -/
theorem msg_check_iff {T : List WangTile} {γ : Nat} {u : Word} (hbin : ∀ t ∈ T, IsBinary t)
    (hreg : IsRegion (wordCells u)) (hF : FrameOK u) :
    (∀ x y : Nat, x ≤ (pad (.const 12) u).length → y ≤ (pad (.const 12) u).length →
      InSW (relWord 12 (msgBody T γ) u) (pad (.const 12) u).length x y →
      msgOk.eval (relWord 12 (msgBody T γ) u)
        (extend y (extend x (fun _ => (pad (.const 12) u).length)))) ↔
    ∀ r, IsRowOf (wordCells u) r → AcceptRow T γ (wordCells u) (frameOfWord u) r := by
  have hR := reads_relWord 12 (msgBody T γ) u
  have hlen : (pad (.const 12) u).length = u.length + 12 := by
    rw [length_pad]; rfl
  constructor
  · intro h r hr
    have hc : wordCells u (r.x0, r.y) := hr.mem' rfl (Int.le_refl _) hr.1
    obtain ⟨x, y, hxy, h1, h2, hxl, hyl⟩ := exists_natCell hc
    have hx0 : r.x0 = (x : Int) := (Prod.mk.inj hxy).1
    have hy0 : r.y = (y : Int) := (Prod.mk.inj hxy).2
    rw [hxy] at hc
    have hok := (eval_msgOk _ _ _ _).mp (h x y (by omega) (by omega) ((hR.cell x y).mpr hc))
    have hn : ¬ wordCells u (neighbor ((x : Int), (y : Int)) .west) := by
      rw [← hx0, ← hy0]
      exact hr.not_mem_left rfl rfl
    rcases hok with hin | ⟨a, ha, hmark, hbit⟩
    · exfalso
      apply hn
      rw [neighbor_west_natCast h1]
      exact (hR.cell _ _).mp hin
    · have ha' := (wordMarks_iff_frameOfWord hF hc hn a).mp ((hR.mark x y .west a).mp hmark)
      have hsem := (msg_exact hbin hF (by omega) (by omega) (by omega)
        (by have := kSuf_ge false false; omega)).mp hbit
      have := sem_suf hsem
      unfold AcceptRow
      rw [hx0, hy0, ← ha']
      exact this
  · intro h x y hx hy hin
    rw [eval_msgOk]
    have hc := (hR.cell x y).mp hin
    obtain ⟨h1, h2⟩ := one_le_of_wordCells hc
    obtain ⟨-, -, hxl, -⟩ := wordCells_bound u _ hc
    by_cases hw : wordCells u (neighbor ((x : Int), (y : Int)) .west)
    · left
      rw [neighbor_west_natCast h1] at hw
      exact (hR.cell _ _).mpr hw
    · right
      obtain ⟨r, hr, hcr⟩ := exists_row hreg.2.1 hc
      obtain ⟨hy0, hr1, hr2⟩ := hcr
      have hx0 : r.x0 = (x : Int) := by
        apply Classical.byContradiction
        intro hne
        apply hw
        exact hr.mem' (by show (y : Int) = r.y; exact hy0) (by show r.x0 ≤ (x : Int) - 1; omega)
          (by show (x : Int) - 1 ≤ r.x1; omega)
      have hacc := h r hr
      unfold AcceptRow at hacc
      rw [hx0, ← hy0] at hacc
      refine ⟨frameOfWord u ((x : Int), (y : Int)) .west,
        by have := frameOfWord_le u ((x : Int), (y : Int)) .west; omega, ?_, ?_⟩
      · rw [hR.mark]
        exact wordMarks_frameOfWord (hF _ _ hc hw).1
      · exact (msg_exact hbin hF hx hy
          (by have := frameOfWord_le u ((x : Int), (y : Int)) .west; omega)
          (by have := kSuf_ge false false; omega)).mpr (Or.inr (Or.inl ⟨false, false, rfl, hacc⟩))

/-- **Rows of special-column words give a tiling problem in P.** If all tiles of `T` are
binary and the rows of tiles of `T` show special-column words `gw γ k` on their north sides,
the tiling problem of `T` is in P. -/
theorem wangTiling_inP_of_rowShape (T : List WangTile) (γ : Nat)
    (hbin : ∀ t ∈ T, IsBinary t) (hshape : RowShape T γ) : InP (WangTiling T) := by
  have hcheck := inP_of_cellCheck 12 (msgBody T γ) msgOk
    (P := fun u => ∀ x y : Nat, x ≤ (pad (.const 12) u).length →
      y ≤ (pad (.const 12) u).length →
      InSW (relWord 12 (msgBody T γ) u) (pad (.const 12) u).length x y →
      msgOk.eval (relWord 12 (msgBody T γ) u)
        (extend y (extend x (fun _ => (pad (.const 12) u).length)))) (fun _ => Iff.rfl)
  refine InP.congr (InP.and regionTest_inP (InP.and inP_frameOK hcheck)) (fun u => ?_)
  rw [wangTiling_iff]
  constructor
  · rintro ⟨hreg, hF, hc⟩
    exact ⟨hreg, hF, (exists_tiling_iff_accept hreg hshape).mpr
      ((msg_check_iff hbin hreg hF).mp hc)⟩
  · rintro ⟨hreg, hF, ht⟩
    exact ⟨hreg, hF, (msg_check_iff hbin hreg hF).mpr
      ((exists_tiling_iff_accept hreg hshape).mp ht)⟩

end Tiling.Wang4
