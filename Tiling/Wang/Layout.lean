module

public import Tiling.Wang.Tracks
import Lean.Elab.Tactic.Omega

/-!
# The columns of an operation of a board

An elementary operation acts on the main bundle. A join runs its patch as a side bundle to
the south of the main bundle, which is idle meanwhile; behind the last column of the patch,
four wires with the bit `0` start between the two bundles, and the main bundle continues with
all wires. A cut ends four wires of the main bundle with the color `0`; the wires to the
north of them continue as a side bundle that carries out the list of the cut, and the wires to
the south of them continue as the main bundle, which is idle meanwhile.

This file defines the columns and caps of these operations and shows that edge bits satisfy
them exactly if the words of the main bundle before and behind the columns are related by the
operation.
-/

@[expose] public section

namespace Tiling

/-- The number of wires that an operation starts at the left end. -/
def Op.newLn : Op → Nat
  | .newL p => p.length
  | _ => 0

/-- The number of wires that an operation ends at the left end. -/
def Op.endLn : Op → Nat
  | .endL p => p.length
  | _ => 0

/-- The wire on which a patch starts, counted from the wire two below the main bundle. -/
def pbase (C : List Op) : Nat := 2 + (C.map Op.newLn).sum - (C.map Op.endLn).sum

/-- The number of wires of the outputs of a patch. -/
def patchLen (C : List Op) : Nat := onhi C (pbase C) - onlo C (pbase C)

/-- The operations of the side bundle of a join: the patch and an idle column. -/
def ptrack (C : List Op) : List Op := C ++ [.endL []]

/-- Four bits `0`. -/
def zero4 : List Bool := [false, false, false, false]

theorem zero4_getD (i : Nat) : zero4.getD i false = false := by
  rcases i with _ | _ | _ | _ | i <;> rfl

/-- The columns of an operation on the main bundle with the wires `ℓ, …, r - 1`. -/
def GOp.cols : GOp → Nat → Nat → List Col
  | .elem o, ℓ, r => (o.tcols ℓ r).map mainCol
  | .join C, ℓ, r => (tcolsL (ptrack C) (r + 2 + pbase C) (r + 2 + pbase C)).map (sideCol ℓ r)
  | .cut τ n, ℓ, r =>
      mainCol (ℓ, r, false, false) :: (tcolsL τ ℓ (ℓ + n)).map (sideCol (ℓ + n + 4) r)

/-- The number of columns of an operation. -/
def GOp.width : GOp → Nat
  | .elem o => o.width
  | .join C => owidth (ptrack C)
  | .cut τ _ => 1 + owidth τ

/-- The first wire of the main bundle behind an operation. -/
def GOp.nlo : GOp → Nat → Nat
  | .elem o, ℓ => o.nlo ℓ
  | .join _, ℓ => ℓ
  | .cut _ n, ℓ => ℓ + n + 4

/-- The end of the main bundle behind an operation. -/
def GOp.nhi : GOp → Nat → Nat
  | .elem o, r => o.nhi r
  | .join C, r => r + 4 + patchLen C
  | .cut _ _, r => r

/-- The caps of an operation that starts at the time `X`. -/
def GOp.caps : GOp → Nat → Nat → Nat → List (Nat × Nat × Bool)
  | .elem o, X, ℓ, r => o.caps (X + o.width) ℓ r
  | .join C, X, _, r =>
      tcapsL (ptrack C) X (r + 2 + pbase C) (r + 2 + pbase C) ++
        capList (X + owidth (ptrack C)) r zero4
  | .cut τ n, X, ℓ, _ => capList (X + 1) (ℓ + n) zero4 ++ tcapsL τ (X + 1) ℓ (ℓ + n)

/-- The operation can be carried out, as far as the numbers of wires are concerned: the
bundles are long enough, the side bundle never meets the main bundle, the outputs of a patch
arrive four wires below the main bundle, and the piece of a cut ends empty. -/
def GOp.ok : GOp → Nat → Nat → Prop
  | .elem o, ℓ, r => o.ok ℓ r
  | .join C, ℓ, r => ℓ ≤ r ∧ trackOK (ptrack C) (r + 2 + pbase C) (r + 2 + pbase C) ∧
      trackClear ℓ r (ptrack C) (r + 2 + pbase C) (r + 2 + pbase C) ∧
      onlo C (r + 2 + pbase C) = r + 4 ∧ onhi C (r + 2 + pbase C) = r + 4 + patchLen C
  | .cut τ n, ℓ, r => ℓ + n + 4 ≤ r ∧ trackOK τ ℓ (ℓ + n) ∧
      trackClear (ℓ + n + 4) r τ ℓ (ℓ + n) ∧ onlo τ ℓ = onhi τ (ℓ + n)

theorem owidth_ptrack (C : List Op) : owidth (ptrack C) = owidth C + 1 := by
  unfold ptrack
  rw [owidth_append]
  rfl

theorem onlo_ptrack (C : List Op) (a : Nat) : onlo (ptrack C) a = onlo C a := by
  unfold ptrack
  rw [onlo_append]
  rfl

theorem onhi_ptrack (C : List Op) (b : Nat) : onhi (ptrack C) b = onhi C b := by
  unfold ptrack
  rw [onhi_append]
  rfl

theorem GOp.width_pos (g : GOp) : 1 ≤ g.width := by
  cases g with
  | elem o => exact o.width_pos
  | join C => show 1 ≤ owidth (ptrack C); rw [owidth_ptrack]; omega
  | cut τ n => show 1 ≤ 1 + owidth τ; omega

theorem GOp.cols_length (g : GOp) (ℓ r : Nat) : (g.cols ℓ r).length = g.width := by
  cases g with
  | elem o => simp [GOp.cols, GOp.width, Op.tcols_length]
  | join C => simp [GOp.cols, GOp.width, tcolsL_length]
  | cut τ n => simp [GOp.cols, GOp.width, tcolsL_length]; omega

/-- The caps of an operation lie at times behind its first time, up to its last time. -/
theorem GOp.caps_time (g : GOp) (X ℓ r T Y : Nat) (c : Bool) (h : (T, Y, c) ∈ g.caps X ℓ r) :
    X < T ∧ T ≤ X + g.width := by
  cases g with
  | elem o =>
    have := o.caps_time _ _ _ _ _ _ h
    have hw := o.width_pos
    simp only [GOp.width]
    omega
  | join C =>
    simp only [GOp.caps, List.mem_append] at h
    simp only [GOp.width]
    rcases h with h | h
    · exact tcapsL_time _ _ _ _ _ _ _ h
    · have := ((mem_capList _ _ _ _ _ _).mp h).1
      have hw := owidth_ptrack C
      omega
  | cut τ n =>
    simp only [GOp.caps, List.mem_append] at h
    simp only [GOp.width]
    rcases h with h | h
    · have := ((mem_capList _ _ _ _ _ _).mp h).1
      omega
    · have := tcapsL_time _ _ _ _ _ _ _ h
      omega

theorem Op.tcols_head (o : Op) (a b : Nat) : ∃ α β rest, o.tcols a b = (a, b, α, β) :: rest := by
  cases o with
  | sw c => cases c <;> exact ⟨_, _, _, rfl⟩
  | endL p => exact ⟨_, _, _, rfl⟩
  | endR q => exact ⟨_, _, _, rfl⟩
  | newR p => exact ⟨_, _, _, rfl⟩
  | newL p => exact ⟨_, _, _, rfl⟩

theorem iv_empty (a Y : Nat) : ¬ Iv a a Y := by
  unfold Iv; omega

theorem mainCol_in (t : TCol) (Y : Nat) : (mainCol t).In Y ↔ Iv t.1 t.2.1 Y := by
  rw [emb_main.mem]
  exact ⟨fun h => h.elim id (fun h' => absurd h' (iv_empty 1 Y)), Or.inl⟩

/-- The first column of an operation has the wires of the main bundle. -/
theorem GOp.headIn_cols (g : GOp) (ℓ r : Nat) (Q : Nat → Prop) (Y : Nat) :
    headIn Q (g.cols ℓ r) Y ↔ Iv ℓ r Y := by
  cases g with
  | elem o =>
    obtain ⟨α, β, rest, h⟩ := o.tcols_head ℓ r
    simp only [GOp.cols, h, List.map_cons, headIn]
    exact mainCol_in _ Y
  | join C =>
    have : ∃ α β rest, tcolsL (ptrack C) (r + 2 + pbase C) (r + 2 + pbase C) =
        (r + 2 + pbase C, r + 2 + pbase C, α, β) :: rest := by
      cases C with
      | nil => exact ⟨_, _, _, rfl⟩
      | cons o C =>
        obtain ⟨α, β, rest, h⟩ := o.tcols_head (r + 2 + pbase (o :: C)) (r + 2 + pbase (o :: C))
        exact ⟨α, β, _, by simp only [ptrack, List.cons_append, tcolsL, h]; rfl⟩
    obtain ⟨α, β, rest, h⟩ := this
    simp only [GOp.cols, h, List.map_cons, headIn]
    rw [(emb_side ℓ r).mem]
    exact ⟨fun h => h.elim (fun h' => absurd h' (iv_empty _ Y)) id, Or.inr⟩
  | cut τ n =>
    simp only [GOp.cols, headIn]
    exact mainCol_in _ Y

theorem lastIn_append_singleton (c : Col) : ∀ (A : List Col) (P : Nat → Prop),
    lastIn P (A ++ [c]) = c.In := by
  intro A
  induction A with
  | nil => intro P; rfl
  | cons a A ih => intro P; exact ih a.In

theorem trackOK_append (os os' : List Op) : ∀ (a b : Nat),
    trackOK (os ++ os') a b ↔ trackOK os a b ∧ trackOK os' (onlo os a) (onhi os b) := by
  induction os with
  | nil => intro a b; simp [trackOK, onlo, onhi]
  | cons o os ih =>
    intro a b
    simp only [List.cons_append, trackOK, onlo, onhi, ih, and_assoc]

/-- The length of the word behind a run of elementary operations. -/
theorem orun_length (os : List Op) : ∀ (a b : Nat) (x x' : List Bool), trackOK os a b →
    x.length = b - a → ORun os x x' → x'.length = onhi os b - onlo os a := by
  induction os with
  | nil => intro a b x x' _ hx hrun; cases hrun; exact hx
  | cons o os ih =>
    intro a b x x' hok hx hrun
    cases hrun with
    | cons first rest =>
      exact ih _ _ _ _ hok.2 (rel_length hok.1 hx first) rest

/-- The length of the word behind an operation of a board. -/
theorem grel_length {g : GOp} {x x' : List Bool} {ℓ r : Nat} (hok : g.ok ℓ r)
    (hx : x.length = r - ℓ) (hrel : g.Rel x x') : x'.length = g.nhi r - g.nlo ℓ := by
  cases g with
  | elem o => exact rel_length hok hx hrel
  | join C =>
    obtain ⟨hle, hok1, _, hlo, hhi⟩ := hok
    obtain ⟨t, ht, rfl⟩ := hrel
    have hC := ((trackOK_append C [.endL []] _ _).mp hok1).1
    have := orun_length C _ _ [] t hC (by simp) ht
    rw [hlo, hhi] at this
    simp only [List.length_append, GOp.nlo, GOp.nhi, List.length_cons, List.length_nil]
    omega
  | cut τ n =>
    obtain ⟨hle, _, _, _⟩ := hok
    obtain ⟨t, htn, _, rfl⟩ := hrel
    simp only [List.length_append, List.length_cons, List.length_nil] at hx
    simp only [GOp.nlo, GOp.nhi]
    omega

/-- The wires of the last column of a join. -/
theorem lastIn_join (C : List Op) (ℓ r : Nat) (P : Nat → Prop)
    (hlo : onlo C (r + 2 + pbase C) = r + 4) (hhi : onhi C (r + 2 + pbase C) = r + 4 + patchLen C)
    (Y : Nat) : lastIn P ((GOp.join C).cols ℓ r) Y ↔ Iv (r + 4) (r + 4 + patchLen C) Y ∨ Iv ℓ r Y := by
  simp only [GOp.cols, ptrack]
  rw [tcolsL_append, List.map_append]
  simp only [tcolsL, Op.tcols, List.append_nil, List.map_cons, List.map_nil]
  rw [lastIn_append_singleton, (emb_side ℓ r).mem, hlo, hhi]

/-! ## From edge bits to the operation -/

/-- **The columns of an operation of a board, read from edge bits.** -/
theorem gop_fwd (h : Nat → Nat → Bool) (caps : List (Nat × Nat × Bool)) (g : GOp)
    (X ℓ r : Nat) (hok : g.ok ℓ r) (hcaps : ∀ c, c ∈ g.caps X ℓ r → c ∈ caps)
    (P Q : Nat → Prop) (hQ : ∀ Y, Q Y ↔ Iv (g.nlo ℓ) (g.nhi r) Y)
    (hsat : SatTo h caps Q P X (g.cols ℓ r)) :
    g.Rel (rd h X ℓ r) (rd h (X + g.width) (g.nlo ℓ) (g.nhi r)) := by
  cases g with
  | elem o =>
    exact (op_fwd emb_main h caps o X ℓ r hok (fun Y hm => absurd hm (iv_empty 1 Y)) hcaps P Q
      (fun Y => by rw [hQ]; exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd h' (iv_empty 1 Y))⟩)
      hsat).1
  | join C =>
    obtain ⟨hle, hok1, hclear, hlo, hhi⟩ := hok
    rw [satTo_end] at hsat
    obtain ⟨hbody, hedge⟩ := hsat
    have hlast := lastIn_join C ℓ r P hlo hhi
    have hw : ((GOp.join C).cols ℓ r).length = owidth (ptrack C) := GOp.cols_length _ _ _
    rw [hw] at hedge
    obtain ⟨hrun, hidle⟩ := ops_fwd (emb_side ℓ r) h caps (ptrack C) X _ _ hok1 hclear
      (fun c hc => hcaps c (by simp only [GOp.caps, List.mem_append]; exact Or.inl hc)) P _
      (fun Y => by rw [hlast, onlo_ptrack, onhi_ptrack, hlo, hhi]) hbody
    rw [onlo_ptrack, onhi_ptrack, hlo, hhi, rd_nil h X _ _ (Nat.le_refl _)] at hrun
    obtain ⟨t, ht, hlastop⟩ := (orun_append_iff C [.endL []] _ _).mp hrun
    have ht' : t = rd h (X + owidth (ptrack C)) (r + 4) (r + 4 + patchLen C) := by
      cases hlastop with
      | cons first rest =>
        cases rest
        exact first
    -- the four wires between the bundles
    have hgap : rd h (X + owidth (ptrack C)) r (r + 4) = zero4 := by
      apply rd_eq_of_get h _ r zero4
      intro i hi
      rw [zero4_getD]
      refine hedge (r + i) false (hcaps _ ?_) ?_
      · simp only [GOp.caps, List.mem_append]
        exact Or.inr ((mem_capList _ _ _ _ _ _).mpr ⟨rfl, i, hi, rfl, (zero4_getD i).symm⟩)
      · rw [hlast, hQ]
        have hi' : i < 4 := hi
        simp only [Iv, GOp.nlo, GOp.nhi]
        omega
    refine ⟨t, ht, ?_⟩
    show rd h (X + owidth (ptrack C)) ℓ (r + 4 + patchLen C) = rd h X ℓ r ++ (zero4 ++ t)
    rw [rd_append h _ ℓ r (r + 4 + patchLen C) hle (by omega),
      rd_append h _ r (r + 4) (r + 4 + patchLen C) (by omega) (by omega), hgap, hidle, ← ht']
  | cut τ n =>
    obtain ⟨hle, hok1, hclear, hfin⟩ := hok
    obtain ⟨_, hrow, hrest⟩ := hsat
    have hsame : rd h (X + 1) ℓ r = rd h X ℓ r :=
      idle_rd h X ℓ r ((emb_main.rows h X (ℓ, r, false, false)).mp hrow).1
    rw [satTo_head] at hrest
    obtain ⟨hedge, hrest⟩ := hrest
    have hQ' : ∀ Y, Q Y ↔ Iv (onlo τ ℓ) (onhi τ (ℓ + n)) Y ∨ Iv (ℓ + n + 4) r Y := by
      intro Y
      rw [hQ, hfin]
      exact ⟨Or.inr, fun h => h.elim (fun h' => absurd h' (iv_empty _ Y)) id⟩
    have hhead := headIn_tcolsL (emb_side (ℓ + n + 4) r) Q τ ℓ (ℓ + n) hQ'
    have hgap : rd h (X + 1) (ℓ + n) (ℓ + n + 4) = zero4 := by
      apply rd_eq_of_get h _ (ℓ + n) zero4
      intro i hi
      rw [zero4_getD]
      refine hedge (ℓ + n + i) false (hcaps _ ?_) ?_
      · simp only [GOp.caps, List.mem_append]
        exact Or.inl ((mem_capList _ _ _ _ _ _).mpr ⟨rfl, i, hi, rfl, (zero4_getD i).symm⟩)
      · rw [mainCol_in, hhead]
        have hi' : i < 4 := hi
        simp only [Iv]
        omega
    obtain ⟨hrun, hidle⟩ := ops_fwd (emb_side (ℓ + n + 4) r) h caps τ (X + 1) ℓ (ℓ + n) hok1
      hclear (fun c hc => hcaps c (by simp only [GOp.caps, List.mem_append]; exact Or.inr hc))
      _ Q hQ' hrest
    rw [rd_nil h _ (onlo τ ℓ) (onhi τ (ℓ + n)) (by omega)] at hrun
    refine ⟨rd h (X + 1) ℓ (ℓ + n), by rw [rd_length]; omega, hrun, ?_⟩
    show rd h X ℓ r = rd h (X + 1) ℓ (ℓ + n) ++ (zero4 ++ rd h (X + (1 + owidth τ)) (ℓ + n + 4) r)
    rw [← hsame, rd_append h _ ℓ (ℓ + n) r (by omega) (by omega),
      rd_append h _ (ℓ + n) (ℓ + n + 4) r (by omega) hle, hgap, ← Nat.add_assoc, hidle]

/-! ## From the operation to edge bits -/

/-- **Edge bits for the columns of an operation of a board.** -/
theorem gop_bwd (caps : List (Nat × Nat × Bool)) (g : GOp) (X ℓ r : Nat) (hok : g.ok ℓ r)
    (hcapsT : ∀ T Y c, (T, Y, c) ∈ caps → X < T → T ≤ X + g.width → (T, Y, c) ∈ g.caps X ℓ r)
    (P Q : Nat → Prop) (hP : ∀ Y, P Y ↔ Iv ℓ r Y) (hQ : ∀ Y, Q Y ↔ Iv (g.nlo ℓ) (g.nhi r) Y)
    (x x' : List Bool) (hx : x.length = r - ℓ) (hrel : g.Rel x x') :
    ∃ h, SatTo h caps Q P X (g.cols ℓ r) ∧ rd h X ℓ r = x ∧
      rd h (X + g.width) (g.nlo ℓ) (g.nhi r) = x' := by
  cases g with
  | elem o =>
    obtain ⟨h, hs, h1, h2, _⟩ := op_bwd emb_main caps o X ℓ r hok
      (fun Y hm => absurd hm (iv_empty 1 Y)) hcapsT P Q
      (fun Y => by rw [hP]; exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd h' (iv_empty 1 Y))⟩)
      (fun Y => by rw [hQ]; exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd h' (iv_empty 1 Y))⟩)
      x x' [] hx rfl hrel
    exact ⟨h, hs, h1, h2⟩
  | join C =>
    obtain ⟨hle, hok1, hclear, hlo, hhi⟩ := hok
    obtain ⟨t, ht, rfl⟩ := hrel
    have hw := owidth_ptrack C
    have hlen : ((GOp.join C).cols ℓ r).length = owidth (ptrack C) := GOp.cols_length _ _ _
    have hlast := lastIn_join C ℓ r P hlo hhi
    have htlen : t.length = patchLen C := by
      have hC := ((trackOK_append C [.endL []] _ _).mp hok1).1
      have := orun_length C _ _ [] t hC (by simp) ht
      rw [hlo, hhi] at this
      omega
    have hrun' : ORun (ptrack C) [] t :=
      (orun_append_iff C [.endL []] _ _).mpr ⟨t, ht, .cons (show t = [] ++ t from rfl) (.nil t)⟩
    let Qt : Nat → Prop := fun Y =>
      Iv (onlo (ptrack C) (r + 2 + pbase C)) (onhi (ptrack C) (r + 2 + pbase C)) Y ∨ Iv ℓ r Y
    have hQt : ∀ Y, Qt Y ↔ Iv (r + 4) (r + 4 + patchLen C) Y ∨ Iv ℓ r Y := by
      intro Y
      show Iv (onlo (ptrack C) _) (onhi (ptrack C) _) Y ∨ Iv ℓ r Y ↔ _
      rw [onlo_ptrack, onhi_ptrack, hlo, hhi]
    obtain ⟨h₁, hs1, _, ht1, hy1⟩ := ops_bwd (emb_side ℓ r)
      (tcapsL (ptrack C) X (r + 2 + pbase C) (r + 2 + pbase C)) (ptrack C) X _ _ hok1 hclear
      (fun T Y c hc _ _ => hc) P Qt
      (fun Y => by rw [hP]; exact ⟨Or.inr, fun h => h.elim (fun h' => absurd h' (iv_empty _ Y)) id⟩)
      (fun _ => Iff.rfl) [] t x (by simp) hx hrun'
    rw [onlo_ptrack, onhi_ptrack, hlo, hhi] at ht1
    -- the four wires between the bundles get the bit `0`
    let h : Nat → Nat → Bool := fun T Y =>
      if T = X + owidth (ptrack C) ∧ r ≤ Y ∧ Y < r + 4 then false else h₁ T Y
    have hgap : ∀ Y, r ≤ Y → Y < r + 4 → h (X + owidth (ptrack C)) Y = false := by
      intro Y h1 h2
      show (if X + owidth (ptrack C) = X + owidth (ptrack C) ∧ r ≤ Y ∧ Y < r + 4 then false
        else h₁ _ Y) = false
      rw [ite_eq_left ⟨rfl, h1, h2⟩]
    have hout : ∀ T Y, ¬ (T = X + owidth (ptrack C) ∧ r ≤ Y ∧ Y < r + 4) → h T Y = h₁ T Y := by
      intro T Y hn
      show (if T = X + owidth (ptrack C) ∧ r ≤ Y ∧ Y < r + 4 then false else h₁ T Y) = h₁ T Y
      rw [ite_eq_right hn]
    have hcols_ne : (GOp.join C).cols ℓ r ≠ [] := by
      intro h0
      rw [h0] at hlen
      simp at hlen
      omega
    have hs2 : SatTo h (tcapsL (ptrack C) X (r + 2 + pbase C) (r + 2 + pbase C)) Qt P X
        ((GOp.join C).cols ℓ r) := by
      refine (satTo_congr_h h h₁ _ Qt _ P X ?_).mpr hs1
      intro T Y hr
      apply hout
      rintro ⟨hT, hY1, hY2⟩
      rw [hT, ← hlen] at hr
      have := reads_last Qt _ P X Y hcols_ne hr
      rw [hlast, hQt] at this
      simp only [Iv] at this
      omega
    have hs3 : SatTo h caps Qt P X ((GOp.join C).cols ℓ r) := by
      refine satTo_caps_add h caps _ Qt _ P X ?_ ?_ hs2
      · intro Y
        rw [hP, GOp.headIn_cols]
      · intro T Y b hb h1 h2
        rw [hlen] at h2
        have := hcapsT T Y b hb h1 h2
        simp only [GOp.caps, List.mem_append] at this
        rcases this with h' | h'
        · exact Or.inl h'
        · obtain ⟨rfl, i, hi, rfl, rfl⟩ := (mem_capList _ _ _ _ _ _).mp h'
          have hi' : i < 4 := hi
          exact Or.inr (by rw [zero4_getD]; exact hgap _ (by omega) (by omega))
    refine ⟨h, ?_, ?_, ?_⟩
    · rw [satTo_end]
      refine ⟨((satTo_end h caps Qt _ P X).mp hs3).1, ?_⟩
      intro Y b hb hx'
      rw [hlen] at hb ⊢
      have hY : r ≤ Y ∧ Y < r + 4 := by
        rw [hlast, hQ] at hx'
        simp only [Iv, GOp.nlo, GOp.nhi] at hx'
        omega
      rw [hgap Y hY.1 hY.2]
      have := hcapsT _ Y b hb (by omega) (Nat.le_refl _)
      simp only [GOp.caps, List.mem_append] at this
      rcases this with h' | h'
      · exfalso
        have h2 : (X + owidth (ptrack C), Y, b) ∈
            tcapsL (C ++ [Op.endL []]) X (r + 2 + pbase C) (r + 2 + pbase C) := h'
        rw [tcapsL_append] at h2
        simp only [List.mem_append] at h2
        rcases h2 with h'' | h''
        · have := (tcapsL_time C _ _ _ _ _ _ h'').2
          omega
        · simp [tcapsL, Op.caps, capList] at h''
      · obtain ⟨_, i, _, _, rfl⟩ := (mem_capList _ _ _ _ _ _).mp h'
        exact (zero4_getD i).symm
    · rw [rd_congr h h₁ X ℓ r (fun Y _ _ => hout X Y (by omega))]
      exact hy1 X
    · show rd h (X + owidth (ptrack C)) ℓ (r + 4 + patchLen C) = x ++ (zero4 ++ t)
      rw [rd_append h _ ℓ r (r + 4 + patchLen C) hle (by omega),
        rd_append h _ r (r + 4) (r + 4 + patchLen C) (by omega) (by omega)]
      congr 1
      · rw [rd_congr h h₁ _ ℓ r (fun Y _ _ => hout _ Y (by omega))]
        exact hy1 _
      · congr 1
        · apply rd_eq_of_get h _ r zero4
          intro i hi
          have hi' : i < 4 := hi
          rw [zero4_getD]
          exact hgap _ (by omega) (by omega)
        · rw [rd_congr h h₁ _ (r + 4) (r + 4 + patchLen C) (fun Y _ _ => hout _ Y (by omega))]
          exact ht1
  | cut τ n =>
    obtain ⟨hle, hok1, hclear, hfin⟩ := hok
    obtain ⟨t, htn, hrun, rfl⟩ := hrel
    simp only [List.length_append, List.length_cons, List.length_nil] at hx
    have hQ' : ∀ Y, Q Y ↔ Iv (onlo τ ℓ) (onhi τ (ℓ + n)) Y ∨ Iv (ℓ + n + 4) r Y := by
      intro Y
      rw [hQ, hfin]
      exact ⟨Or.inr, fun h => h.elim (fun h' => absurd h' (iv_empty _ Y)) id⟩
    let Pt : Nat → Prop := fun Y => Iv ℓ (ℓ + n) Y ∨ Iv (ℓ + n + 4) r Y
    obtain ⟨h₁, hs1, ht1, _, hy1⟩ := ops_bwd (emb_side (ℓ + n + 4) r)
      (tcapsL τ (X + 1) ℓ (ℓ + n)) τ (X + 1) ℓ (ℓ + n) hok1 hclear (fun T Y c hc _ _ => hc)
      Pt Q (fun _ => Iff.rfl) hQ' t [] x' (by omega) (by omega) hrun
    have hhead := headIn_tcolsL (emb_side (ℓ + n + 4) r) Q τ ℓ (ℓ + n) hQ'
    let x : List Bool := t ++ (zero4 ++ x')
    have hxlen : x.length = r - ℓ := by
      simp only [x, zero4, List.length_append, List.length_cons, List.length_nil]
      omega
    let h : Nat → Nat → Bool := fun T Y =>
      if T ≤ X then x.getD (Y - ℓ) false
      else if T = X + 1 ∧ ℓ + n ≤ Y ∧ Y < ℓ + n + 4 then false else h₁ T Y
    have hdef : ∀ T Y, h T Y = if T ≤ X then x.getD (Y - ℓ) false
        else if T = X + 1 ∧ ℓ + n ≤ Y ∧ Y < ℓ + n + 4 then false else h₁ T Y := fun _ _ => rfl
    have hgap : ∀ Y, ℓ + n ≤ Y → Y < ℓ + n + 4 → h (X + 1) Y = false := by
      intro Y h1 h2
      rw [hdef, ite_eq_right (by omega : ¬ X + 1 ≤ X), ite_eq_left ⟨rfl, h1, h2⟩]
    have hout : ∀ T Y, X < T → ¬ (T = X + 1 ∧ ℓ + n ≤ Y ∧ Y < ℓ + n + 4) → h T Y = h₁ T Y := by
      intro T Y hT hn
      rw [hdef, ite_eq_right (by omega : ¬ T ≤ X), ite_eq_right hn]
    have hX : rd h X ℓ r = x := by
      apply rd_eq_of_get' h X ℓ r x (by omega)
      intro i _
      rw [hdef, ite_eq_left (Nat.le_refl X), Nat.add_sub_cancel_left]
    have hX1 : rd h (X + 1) ℓ r = x := by
      rw [rd_append h _ ℓ (ℓ + n) r (by omega) (by omega),
        rd_append h _ (ℓ + n) (ℓ + n + 4) r (by omega) hle]
      show _ = t ++ (zero4 ++ x')
      congr 1
      · rw [rd_congr h h₁ _ ℓ (ℓ + n) (fun Y _ _ => hout _ Y (by omega) (by omega))]
        exact ht1
      · congr 1
        · apply rd_eq_of_get h _ (ℓ + n) zero4
          intro i hi
          have hi' : i < 4 := hi
          rw [zero4_getD]
          exact hgap _ (by omega) (by omega)
        · rw [rd_congr h h₁ _ (ℓ + n + 4) r (fun Y _ _ => hout _ Y (by omega) (by omega))]
          exact hy1 _
    refine ⟨h, ⟨?_, ?_, ?_⟩, hX, ?_⟩
    · exact edgeOK_refl _ _ _ _ _ (fun Y => by rw [hP, mainCol_in])
    · refine (emb_main.rows h X (ℓ, r, false, false)).mpr ⟨fun hlt => ?_, fun h' => by omega⟩
      rw [rowK_iff h X ℓ r false false hlt, hX, hX1]
      rfl
    · rw [satTo_head]
      constructor
      · intro Y b hb hx'
        have hY : ℓ + n ≤ Y ∧ Y < ℓ + n + 4 := by
          rw [mainCol_in, hhead] at hx'
          simp only [Iv] at hx'
          omega
        rw [hgap Y hY.1 hY.2]
        have := hcapsT _ Y b hb (by omega) (by simp only [GOp.width]; omega)
        simp only [GOp.caps, List.mem_append] at this
        rcases this with h' | h'
        · obtain ⟨_, i, _, _, rfl⟩ := (mem_capList _ _ _ _ _ _).mp h'
          exact (zero4_getD i).symm
        · have := (tcapsL_time τ _ _ _ _ _ _ h').1
          omega
      · have hs2 : SatTo h₁ (tcapsL τ (X + 1) ℓ (ℓ + n)) Q
            (headIn Q ((tcolsL τ ℓ (ℓ + n)).map (sideCol (ℓ + n + 4) r))) (X + 1)
            ((tcolsL τ ℓ (ℓ + n)).map (sideCol (ℓ + n + 4) r)) :=
          (satTo_congr (fun _ => Iff.rfl) _ _ _ (X + 1) (fun Y => (hhead Y).symm)).mp hs1
        have hs3 : SatTo h (tcapsL τ (X + 1) ℓ (ℓ + n)) Q
            (headIn Q ((tcolsL τ ℓ (ℓ + n)).map (sideCol (ℓ + n + 4) r))) (X + 1)
            ((tcolsL τ ℓ (ℓ + n)).map (sideCol (ℓ + n + 4) r)) := by
          refine (satTo_congr_h h h₁ _ Q _ _ (X + 1) ?_).mpr hs2
          intro T Y hr
          have ht := reads_time _ _ _ _ _ _ hr
          apply hout T Y (by omega)
          rintro ⟨hT, hY1, hY2⟩
          subst hT
          have := (hhead Y).mp (reads_first Q _ _ _ Y (fun _ => Iff.rfl) hr)
          simp only [Iv] at this
          omega
        refine satTo_caps_add h caps _ Q _ _ (X + 1) (fun _ => Iff.rfl) ?_ hs3
        intro T Y b hb h1 h2
        rw [List.length_map, tcolsL_length] at h2
        have := hcapsT T Y b hb (by omega) (by simp only [GOp.width]; omega)
        simp only [GOp.caps, List.mem_append] at this
        rcases this with h' | h'
        · have := ((mem_capList _ _ _ _ _ _).mp h').1
          omega
        · exact Or.inl h'
    · show rd h (X + (1 + owidth τ)) (ℓ + n + 4) r = x'
      rw [rd_congr h h₁ _ (ℓ + n + 4) r (fun Y _ _ => hout _ Y (by omega) (by omega))]
      exact hy1 _

end Tiling
