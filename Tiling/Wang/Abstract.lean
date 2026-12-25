module

public import Tiling.Wang.Lift
import Lean.Elab.Tactic.Omega

/-!
# Efficient runs past an unknown calm word

The gadgets that rotate or duplicate a stored bit act on a few wires at the left end of the
word and on new wires at its right end; between them lies the rest of the string, which the
gadget does not know. This file searches the efficient runs of a list of operations on words
of the form `H ++ M ++ T`, where the head `H` and the tail `T` are known and `M` comes from a
fixed calm word `r`: a word whose breakpoints all carry the bit `0`, and whose first and last
wires have the difference `0`. During the search `M` is `r` itself, `r` with all bits
complemented, or an unknown word of which only the difference of the first wire is recorded.

The search is sound: every efficient run from a word of this form is found. And every path of
the search that never forgets `M` is the run of an actual word.
-/

@[expose] public section

namespace Tiling

/-! ## Calm words -/

/-- Every wire that is followed by a wire with another difference carries the bit `0`. -/
def brkZero : List Wire → Bool
  | w :: v :: r => (Wire.d w == Wire.d v || !w.1) && brkZero (v :: r)
  | _ => true

/-- The last wire has the difference `0` and carries the bit `0`. -/
def lastZero : List Wire → Bool
  | [] => true
  | [w] => !Wire.d w && !w.1
  | _ :: v :: r => lastZero (v :: r)

/-- A calm word: its breakpoints carry the bit `0`, its first wire has the difference `0`, and
its last wire has the difference `0` and carries the bit `0`. -/
def Calm (r : List Wire) : Prop := brkZero r = true ∧ nextD r false = false ∧ lastZero r = true

theorem brkZero_tail (a : Wire) (l : List Wire) (h : brkZero (a :: l) = true) :
    brkZero l = true := by
  cases l with
  | nil => rfl
  | cons b l =>
    simp only [brkZero, Bool.and_eq_true] at h
    exact h.2

theorem brkZero_mid (pre : List Wire) (w v : Wire) (post : List Wire)
    (h : brkZero (pre ++ w :: v :: post) = true) (hd : Wire.d w ≠ Wire.d v) : w.1 = false := by
  induction pre with
  | nil =>
    simp only [List.nil_append, brkZero, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      Bool.not_eq_true'] at h
    rcases h.1 with h1 | h1
    · exact absurd h1 hd
    · exact h1
  | cons a pre ih => exact ih (brkZero_tail a _ h)

theorem lastZero_last (pre : List Wire) (w : Wire) (h : lastZero (pre ++ [w]) = true) :
    Wire.d w = false ∧ w.1 = false := by
  induction pre with
  | nil =>
    simp only [List.nil_append, lastZero, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h
  | cons a pre ih =>
    cases pre with
    | nil => exact ih h
    | cons b pre => exact ih h

theorem d_flipWire (w : Wire) : Wire.d (!w.1, w.2) = !Wire.d w := by
  obtain ⟨b, t⟩ := w
  cases b <;> cases t <;> rfl

/-- The facts about a calm word (`par = false`) and about its complement (`par = true`). -/
theorem calm_facts (r : List Wire) (hc : Calm r) (par : Bool) (M : List Wire)
    (hM : M = if par then wflip r else r) :
    (∀ pre w v post, M = pre ++ w :: v :: post → Wire.d w ≠ Wire.d v → w.1 = par) ∧
    (∀ pre w, M = pre ++ [w] → Wire.d w = par ∧ w.1 = par) ∧
    (∀ w post, M = w :: post → Wire.d w = par) := by
  obtain ⟨h1, h2, h3⟩ := hc
  cases par with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hM
    subst hM
    refine ⟨fun pre w v post hM hd => ?_, fun pre w hM => ?_, fun w post hM => ?_⟩
    · rw [hM] at h1; exact brkZero_mid pre w v post h1 hd
    · rw [hM] at h3; exact lastZero_last pre w h3
    · rw [hM] at h2; exact h2
  | true =>
    simp only [ite_true] at hM
    have hr : r = wflip M := by rw [hM, wflip_wflip]
    refine ⟨fun pre w v post hM' hd => ?_, fun pre w hM' => ?_, fun w post hM' => ?_⟩
    · rw [hM'] at hr
      have hr' : r = wflip pre ++ (!w.1, w.2) :: (!v.1, v.2) :: wflip post := by
        rw [hr, wflip_append]; rfl
      rw [hr'] at h1
      have := brkZero_mid _ _ _ _ h1 (by rw [d_flipWire, d_flipWire]; simpa using hd)
      simpa using this
    · rw [hM'] at hr
      have hr' : r = wflip pre ++ [(!w.1, w.2)] := by rw [hr, wflip_append]; rfl
      rw [hr'] at h3
      have := lastZero_last _ _ h3
      rw [d_flipWire] at this
      simpa using this
    · rw [hM'] at hr
      have hr' : r = (!w.1, w.2) :: wflip post := by rw [hr]; rfl
      rw [hr'] at h2
      simp only [nextD, d_flipWire] at h2
      simpa using h2

/-! ## Pivots in a known word -/

/-- The results of the switches at a `b` whose pivot is a breakpoint in the word `ws`, where
`nd` is the difference that follows the word. Only `ws` is rewritten. -/
def pivots (b : Bool) : List Wire → Bool → List (List Wire)
  | [], _ => []
  | w :: ws, nd =>
      (if w.1 = b ∧ Wire.d w ≠ nextD ws nd then [w :: wflip ws] else []) ++
        (pivots b ws nd).map (w :: ·)

theorem mem_pivots (b : Bool) (ws : List Wire) (nd : Bool) (ws' : List Wire) :
    ws' ∈ pivots b ws nd ↔ ∃ pre w post, ws = pre ++ w :: post ∧ w.1 = b ∧
      Wire.d w ≠ nextD post nd ∧ ws' = pre ++ w :: wflip post := by
  induction ws generalizing ws' with
  | nil =>
    simp only [pivots, List.not_mem_nil, false_iff]
    rintro ⟨pre, w, post, h, _⟩
    cases pre <;> simp at h
  | cons c ws ih =>
    simp only [pivots, List.mem_append, List.mem_map]
    constructor
    · rintro (h | ⟨y, hy, rfl⟩)
      · by_cases hc : c.1 = b ∧ Wire.d c ≠ nextD ws nd
        · rw [ite_eq_left hc, List.mem_singleton] at h
          exact ⟨[], c, ws, rfl, hc.1, hc.2, h⟩
        · rw [ite_eq_right hc] at h
          simp at h
      · obtain ⟨pre, w, post, h1, h2, h3, h4⟩ := (ih y).mp hy
        exact ⟨c :: pre, w, post, by rw [h1]; rfl, h2, h3, by rw [h4]; rfl⟩
    · rintro ⟨pre, w, post, h1, h2, h3, h4⟩
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        left
        rw [ite_eq_left ⟨h2, h3⟩, List.mem_singleton]
        exact h4
      | cons p pre =>
        simp only [List.cons_append, List.cons.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        right
        exact ⟨pre ++ w :: wflip post, (ih _).mpr ⟨pre, w, post, rfl, h2, h3, rfl⟩, h4.symm⟩

/-! ## The states of the search -/

/-- What the search knows about the middle part of the word. -/
inductive Mid where
  | emp
  | calm
  | flp
  | dirty (d : Bool)
deriving DecidableEq

/-- A state of the search: the head, the middle part, the tail and the accounting bit. The
flag `ok` is cleared when an operation would reach beyond the known parts. -/
structure AState where
  ok : Bool
  H : List Wire
  mid : Mid
  T : List Wire
  e : Bool
deriving DecidableEq

/-- The middle part after all its bits are complemented. -/
def Mid.flip : Mid → Mid
  | .emp => .emp
  | .calm => .flp
  | .flp => .calm
  | .dirty d => .dirty (!d)

def Mid.isDirty : Mid → Bool
  | .dirty _ => true
  | _ => false

/-- The difference that follows the head. -/
def afterH (m : Mid) (T : List Wire) (e : Bool) : Bool :=
  match m with
  | .emp => nextD T e
  | .calm => false
  | .flp => true
  | .dirty d => d

/-- Remove the wires that carry their targets `p` from the left end. -/
def stripDiag : List Bool → List Wire → Option (List Wire)
  | [], ws => some ws
  | _ :: _, [] => none
  | c :: p, w :: ws => if w = (c, c) then stripDiag p ws else none

theorem stripDiag_eq_some (p : List Bool) (ws ws' : List Wire) :
    stripDiag p ws = some ws' ↔ ws = wdiag p ++ ws' := by
  induction p generalizing ws with
  | nil => simp [stripDiag, wdiag, eq_comm]
  | cons c p ih =>
    cases ws with
    | nil => simp [stripDiag, wdiag]
    | cons w ws =>
      simp only [stripDiag, wdiag, List.map_cons, List.cons_append, List.cons.injEq]
      by_cases h : w = (c, c)
      · rw [ite_eq_left h, ih]
        constructor
        · intro hx; exact ⟨h, hx⟩
        · intro hx; exact hx.2
      · rw [ite_eq_right h]
        constructor
        · intro hx; exact absurd hx (by simp)
        · intro hx; exact absurd hx.1 h

/-- The state after a switch: a new head, middle part and tail, and the accounting bit
flipped. -/
def AState.sw (a : AState) (H' : List Wire) (m' : Mid) (T' : List Wire) : AState :=
  { ok := a.ok, H := H', mid := m', T := T', e := !a.e }

/-- The states after a switch at a `b` whose pivot lies in the middle part. -/
def astepMid (b : Bool) (a : AState) : List AState :=
  match a.mid with
  | .emp => []
  | .calm =>
      if b = false then
        a.sw a.H (.dirty false) (wflip a.T) ::
          (if nextD a.T a.e ≠ false then [a.sw a.H .calm (wflip a.T)] else [])
      else []
  | .flp =>
      if b = true then
        a.sw a.H (.dirty true) (wflip a.T) ::
          (if nextD a.T a.e ≠ true then [a.sw a.H .flp (wflip a.T)] else [])
      else []
  | .dirty d => [a.sw a.H (.dirty d) (wflip a.T)]

/-- The states after a switch at a `b` whose pivot is a breakpoint. -/
def astepSw (b : Bool) (a : AState) : List AState :=
  (pivots b a.H (afterH a.mid a.T a.e)).map (fun H' => a.sw H' a.mid.flip (wflip a.T)) ++
    (astepMid b a ++ (pivots b a.T a.e).map (fun T' => a.sw a.H a.mid T'))

/-- The states after an efficient step of an operation. -/
def AOp.astep (o : AOp) (a : AState) : List AState :=
  if a.ok = false then [a] else
  match o with
  | .elem (.sw b) => astepSw b a
  | .elem (.endL p) =>
      if a.H.length < p.length then [{ a with ok := false }] else
      match stripDiag p a.H with
      | some H' => [{ a with H := H' }]
      | none => []
  | .elem (.endR q) =>
      if a.e = true then [] else
      if a.T = [] then [{ a with ok := false }] else
      if a.T.getLast? = some (q, q) then [{ a with T := a.T.dropLast }] else []
  | .elem (.keep new) => [{ a with T := a.T ++ new }]
  | .elem (.flip w) => [{ a with T := a.T ++ [w], e := !a.e }]
  | .elem (.obs w₁ w₂) => [{ a with T := a.T ++ [w₁, w₂], e := !a.e }]
  | .join _ τ cands => cands.map (fun t => { a with T := a.T ++ (sp4 ++ t.zip τ) })
  | .cut _ _ => [{ a with ok := false }]

/-- The states that the search reaches. -/
def areach : List AOp → List AState → List AState
  | [], as => as
  | o :: os, as => areach os (as.flatMap o.astep)

theorem mem_areach_cons (o : AOp) (os : List AOp) (as : List AState) (a' : AState) :
    a' ∈ areach (o :: os) as ↔ ∃ a, a ∈ as ∧ ∃ a₁, a₁ ∈ o.astep a ∧ a' ∈ areach os [a₁] := by
  have key : ∀ (os : List AOp) (as : List AState) (a' : AState),
      a' ∈ areach os as ↔ ∃ a, a ∈ as ∧ a' ∈ areach os [a] := by
    intro os
    induction os with
    | nil => intro as a'; simp [areach]
    | cons o os ih =>
      intro as a'
      simp only [areach]
      rw [ih]
      constructor
      · rintro ⟨a₁, h1, h2⟩
        obtain ⟨a, ha, ha₁⟩ := List.mem_flatMap.mp h1
        refine ⟨a, ha, ?_⟩
        rw [ih]
        exact ⟨a₁, by simpa using ha₁, h2⟩
      · rintro ⟨a, ha, h⟩
        rw [ih] at h
        obtain ⟨a₁, h1, h2⟩ := h
        exact ⟨a₁, List.mem_flatMap.mpr ⟨a, ha, by simpa using h1⟩, h2⟩
  simp only [areach]
  rw [key]
  constructor
  · rintro ⟨a₁, h1, h2⟩
    obtain ⟨a, ha, ha₁⟩ := List.mem_flatMap.mp h1
    exact ⟨a, ha, a₁, ha₁, h2⟩
  · rintro ⟨a, ha, a₁, h1, h2⟩
    exact ⟨a₁, List.mem_flatMap.mpr ⟨a, ha, h1⟩, h2⟩

end Tiling
