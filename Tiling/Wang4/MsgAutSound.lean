module

public import Tiling.Wang4.MsgAutRules
public import Tiling.Wang4.MsgP
import Lean.Elab.Tactic.Omega

/-!
# Messages as layered automata: the rules derive facts

On a word that reads the input and whose bits of quadruples are facts, every quadruple that
satisfies one of the rules of the stage is a fact (`asem_of_rules`): the rules read in the
word are the rules of the facts.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo Tiling.Poly Complexity Complexity.StackTableauEmitter

section Sound

variable {T : List WangTile} {u w : Word} {n : Nat}

theorem sound_gpreStart (hR : Reads u w n) (hF : FrameOK u) {x y C D : Nat}
    (h : GpreStartW w n x y C D) : ASem T u x y C D := by
  obtain ⟨a, ha, rfl, hD, hin, hout, hmark⟩ := h
  have hc := (hR.cell x y).mp hin
  obtain ⟨h1, h2⟩ := one_le_of_wordCells hc
  have hw' : ¬ wordCells u (neighbor ((x : Int), (y : Int)) .west) := by
    rw [neighbor_west_natCast h1]
    exact fun h => (outSW_iff_not _ _ _ _).mp hout ((hR.cell _ _).mpr h)
  have ha' := (wordMarks_iff_frameOfWord hF hc hw' a).mp ((hR.mark x y .west a).mp hmark)
  have := AHolds.gpre_start (T := T) (frame := frameOfWord u) hc hw'
  rw [← ha'] at this
  exact Or.inl ⟨0, a, ha, by omega, this⟩

theorem sound_gpreStep (hbin : ∀ t ∈ T, IsBinary t) (hR : Reads u w n) (hF : FrameOK u)
    (hs : ∀ a1 a2 a3 a4, a1 ≤ n → a2 ≤ n → a3 ≤ n → a4 ≤ n → CBit w n a1 a2 a3 a4 →
      ASem T u a1 a2 a3 a4)
    {x y C D e1 e2 e3 : Nat} (h : GpreStepW T w n x y C D e1 e2 e3) : ASem T u x y C D := by
  obtain ⟨t, ht, hD, hin, hbit, sN, sS⟩ := h
  have tw : t.west ≤ 1 := le_of_isBinary (hbin t ht) .west
  have te : t.east ≤ 1 := le_of_isBinary (hbin t ht) .east
  have hc := (hR.cell _ _).mp hin
  obtain ⟨h1, h2⟩ := one_le_of_wordCells hc
  obtain ⟨b1, b2, b3, b4, hb⟩ := hbit
  have hpre := asem_gpre tw (hs _ _ _ _ b1 b2 b3 b4 hb)
  obtain ⟨rN, sN', oN⟩ := sideStep_of_W hR hF (Or.inl rfl) hc
    (le_of_isBinary (hbin t ht) .north) hs sN
  obtain ⟨rS, sS', oS⟩ := sideStep_of_W hR hF (Or.inr rfl) hc
    (le_of_isBinary (hbin t ht) .south) hs sS
  have := AHolds.gpre_step hpre hc ht rfl sN' sS' oN oS
  have e : x - 1 + 1 = x := by omega
  rw [neighbor_east_natCast (x - 1) y, e] at this
  exact Or.inl ⟨e3, t.east, te, hD, this⟩

theorem sound_gsufEnd (hR : Reads u w n) (hF : FrameOK u) {x y C D : Nat}
    (h : GsufEndW w n x y C D) : ASem T u x y C D := by
  obtain ⟨a, ha, rfl, hD, hout, hin, hmark⟩ := h
  have hc := (hR.cell _ _).mp hin
  obtain ⟨h1, h2⟩ := one_le_of_wordCells hc
  have e : x - 1 + 1 = x := by omega
  have hnot : ¬ wordCells u ((x : Int), (y : Int)) :=
    fun h => (outSW_iff_not _ _ _ _).mp hout ((hR.cell _ _).mpr h)
  have hn : ¬ wordCells u (neighbor (((x - 1 : Nat) : Int), (y : Int)) .east) := by
    rw [neighbor_east_natCast (x - 1) y, e]
    exact hnot
  have ha' := (wordMarks_iff_frameOfWord hF hc hn a).mp ((hR.mark _ _ .east a).mp hmark)
  have hw' : wordCells u (neighbor ((x : Int), (y : Int)) .west) := by
    rw [neighbor_west_natCast (x := x) (by omega) y]
    exact hc
  have := AHolds.gsuf_end (T := T) (frame := frameOfWord u) hnot hw'
  rw [neighbor_west_natCast (x := x) (by omega) y, ← ha'] at this
  exact Or.inr (Or.inl ⟨0, a, ha, by omega, this⟩)

theorem sound_gsufStep (hbin : ∀ t ∈ T, IsBinary t) (hR : Reads u w n) (hF : FrameOK u)
    (hs : ∀ a1 a2 a3 a4, a1 ≤ n → a2 ≤ n → a3 ≤ n → a4 ≤ n → CBit w n a1 a2 a3 a4 →
      ASem T u a1 a2 a3 a4)
    {x y C D e1 e2 e3 : Nat} (h : GsufStepW T w n x y C D e1 e2 e3) : ASem T u x y C D := by
  obtain ⟨t, ht, hD, hin, hbit, sN, sS⟩ := h
  have tw : t.west ≤ 1 := le_of_isBinary (hbin t ht) .west
  have te : t.east ≤ 1 := le_of_isBinary (hbin t ht) .east
  have hc := (hR.cell x y).mp hin
  obtain ⟨b1, b2, b3, b4, hb⟩ := hbit
  have hsuf := asem_gsuf te (hs _ _ _ _ b1 b2 b3 b4 hb)
  rw [← neighbor_east_natCast x y] at hsuf
  obtain ⟨rN, sN', oN⟩ := sideStep_of_W hR hF (Or.inl rfl) hc
    (le_of_isBinary (hbin t ht) .north) hs sN
  obtain ⟨rS, sS', oS⟩ := sideStep_of_W hR hF (Or.inr rfl) hc
    (le_of_isBinary (hbin t ht) .south) hs sS
  have := AHolds.gsuf_step hsuf hc ht sN' sS' oN oS
  exact Or.inr (Or.inl ⟨e1, t.west, tw, hD, this⟩)

theorem sound_fpreStart (hR : Reads u w n)
    (hs : ∀ a1 a2 a3 a4, a1 ≤ n → a2 ≤ n → a3 ≤ n → a4 ≤ n → CBit w n a1 a2 a3 a4 →
      ASem T u a1 a2 a3 a4)
    {v : Side} (hv : IsVert v) {x y C D e1 e2 : Nat} (h : FpreStartW w n x y C D e1 e2 v) :
    ASem T u x y C D := by
  obtain ⟨a, ha, hD, h0, hC, hin, hin2, hst, hbit⟩ := h
  have hc := (hR.cell x y).mp hin
  obtain ⟨h1, h2⟩ := one_le_of_wordCells hc
  have hn : wordCells u (neighbor ((x : Int), (y : Int)) v) := by
    rw [neighbor_vert hv x h2]
    exact (hR.cell _ _).mp hin2
  have hst' := (startW_iff hR hv h1 h2).mp hst
  obtain ⟨b1, b2, b3, b4, hb⟩ := hbit
  have hgpre := asem_gpre ha (hs _ _ _ _ b1 b2 b3 b4 hb)
  have := AHolds.fpre_start hv hgpre hc hn hst' h0
  rw [← hC] at this
  exact Or.inr (Or.inr (Or.inl ⟨v, a, hv, ha, hD, this⟩))

theorem sound_fpreStep (hbin : ∀ t ∈ T, IsBinary t) (hR : Reads u w n) (hF : FrameOK u)
    (hs : ∀ a1 a2 a3 a4, a1 ≤ n → a2 ≤ n → a3 ≤ n → a4 ≤ n → CBit w n a1 a2 a3 a4 →
      ASem T u a1 a2 a3 a4)
    {v : Side} (hv : IsVert v) {x y C D e1 : Nat} (h : FpreStepW T w n x y C D e1 v) :
    ASem T u x y C D := by
  obtain ⟨t, ht, hD, hin, hin2, hne, hbit, sw⟩ := h
  have tw : t.west ≤ 1 := le_of_isBinary (hbin t ht) .west
  have te : t.east ≤ 1 := le_of_isBinary (hbin t ht) .east
  have hc := (hR.cell _ _).mp hin
  obtain ⟨h1, h2⟩ := one_le_of_wordCells hc
  have e : x - 1 + 1 = x := by omega
  have hn : wordCells u (neighbor (((x - 1 : Nat) : Int), (y : Int)) v) := by
    rw [neighbor_vert hv (x - 1) h2]
    exact (hR.cell _ _).mp hin2
  have hne' := (notEndW_iff hR hv h2).mp hne
  obtain ⟨b1, b2, b3, b4, hb⟩ := hbit
  have hf := asem_fpre hv tw (hs _ _ _ _ b1 b2 b3 b4 hb)
  obtain ⟨r, s', o⟩ := sideStep_of_W hR hF (isVert_opposite hv) hc
    (le_of_isBinary (hbin t ht) v.opposite) hs sw
  have := AHolds.fpre_step hf hv hc hn hne' ht rfl s' o
  rw [neighbor_east_natCast (x - 1) y, e] at this
  exact Or.inr (Or.inr (Or.inl ⟨v, t.east, hv, te, hD, this⟩))

theorem sound_fsufEnd (hR : Reads u w n)
    (hs : ∀ a1 a2 a3 a4, a1 ≤ n → a2 ≤ n → a3 ≤ n → a4 ≤ n → CBit w n a1 a2 a3 a4 →
      ASem T u a1 a2 a3 a4)
    {v : Side} (hv : IsVert v) {x y C D e1 e2 : Nat} (h : FsufEndW w n x y C D e1 e2 v) :
    ASem T u x y C D := by
  obtain ⟨a, ha, hD, h0, hC, hin, hin2, hend, hbit⟩ := h
  have hc := (hR.cell _ _).mp hin
  obtain ⟨h1, h2⟩ := one_le_of_wordCells hc
  have e : x - 1 + 1 = x := by omega
  have hn : wordCells u (neighbor (((x - 1 : Nat) : Int), (y : Int)) v) := by
    rw [neighbor_vert hv (x - 1) h2]
    exact (hR.cell _ _).mp hin2
  have he := (endW_iff hR hv h2).mp hend
  obtain ⟨b1, b2, b3, b4, hb⟩ := hbit
  have hg := asem_gsuf ha (hs _ _ _ _ b1 b2 b3 b4 hb)
  have hg' : AHolds T (wordCells u) (frameOfWord u)
      (.gsuf (neighbor (((x - 1 : Nat) : Int), (y : Int)) .east) e1 e2 a) := by
    rw [neighbor_east_natCast (x - 1) y, e]
    exact hg
  have := AHolds.fsuf_end hv hg' hc hn he h0
  rw [neighbor_east_natCast (x - 1) y, e, ← hC] at this
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, a, hv, ha, hD, this⟩)))

theorem sound_fsufStep (hbin : ∀ t ∈ T, IsBinary t) (hR : Reads u w n) (hF : FrameOK u)
    (hs : ∀ a1 a2 a3 a4, a1 ≤ n → a2 ≤ n → a3 ≤ n → a4 ≤ n → CBit w n a1 a2 a3 a4 →
      ASem T u a1 a2 a3 a4)
    {v : Side} (hv : IsVert v) {x y C D e1 : Nat} (h : FsufStepW T w n x y C D e1 v) :
    ASem T u x y C D := by
  obtain ⟨t, ht, hD, hin, hin2, hbit, sw⟩ := h
  have tw : t.west ≤ 1 := le_of_isBinary (hbin t ht) .west
  have te : t.east ≤ 1 := le_of_isBinary (hbin t ht) .east
  have hc := (hR.cell x y).mp hin
  obtain ⟨h1, h2⟩ := one_le_of_wordCells hc
  have hn : wordCells u (neighbor ((x : Int), (y : Int)) v) := by
    rw [neighbor_vert hv x h2]
    exact (hR.cell _ _).mp hin2
  obtain ⟨b1, b2, b3, b4, hb⟩ := hbit
  have hf := asem_fsuf hv te (hs _ _ _ _ b1 b2 b3 b4 hb)
  rw [← neighbor_east_natCast x y] at hf
  obtain ⟨r, s', o⟩ := sideStep_of_W hR hF (isVert_opposite hv) hc
    (le_of_isBinary (hbin t ht) v.opposite) hs sw
  have := AHolds.fsuf_step hf hv hc hn ht s' o
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, t.west, hv, tw, hD, this⟩)))

theorem sound_tr (hbin : ∀ t ∈ T, IsBinary t) (hR : Reads u w n) (hF : FrameOK u)
    (hs : ∀ a1 a2 a3 a4, a1 ≤ n → a2 ≤ n → a3 ≤ n → a4 ≤ n → CBit w n a1 a2 a3 a4 →
      ASem T u a1 a2 a3 a4)
    {v : Side} (hv : IsVert v) {x y C D e1 e2 e3 : Nat} (h : TrW T w n x y C D e1 e2 e3 v) :
    ASem T u x y C D := by
  obtain ⟨t, ht, hD, hin, hin2, hbit1, sw, hbit2, hj, hj'⟩ := h
  have tw : t.west ≤ 1 := le_of_isBinary (hbin t ht) .west
  have te : t.east ≤ 1 := le_of_isBinary (hbin t ht) .east
  have hc := (hR.cell x y).mp hin
  obtain ⟨h1, h2⟩ := one_le_of_wordCells hc
  have hn : wordCells u (neighbor ((x : Int), (y : Int)) v) := by
    rw [neighbor_vert hv x h2]
    exact (hR.cell _ _).mp hin2
  obtain ⟨b1, b2, b3, b4, hb⟩ := hbit1
  have hf := asem_fpre hv tw (hs _ _ _ _ b1 b2 b3 b4 hb)
  obtain ⟨c1, c2, c3, c4, hb'⟩ := hbit2
  have hg := asem_fsuf hv te (hs _ _ _ _ c1 c2 c3 c4 hb')
  rw [← neighbor_east_natCast x y] at hg
  obtain ⟨r, s', o⟩ := sideStep_of_W hR hF (isVert_opposite hv) hc
    (le_of_isBinary (hbin t ht) v.opposite) hs sw
  have hJ : (IStart (wordCells u) v ((x : Int), (y : Int)) → C = 0) ∧
      (¬ IStart (wordCells u) v ((x : Int), (y : Int)) → C = num t.west e1) := by
    rcases hj with ⟨hs1, hC⟩ | ⟨hs1, hC⟩
    · have := (startW_iff hR hv h1 h2).mp hs1
      exact ⟨fun _ => hC, fun h => absurd this h⟩
    · have := (notStartW_iff hR hv h1 h2).mp hs1
      exact ⟨fun h => absurd h this, fun _ => hC⟩
  have hJ' : (IEnd (wordCells u) v ((x : Int), (y : Int)) → e3 = 0) ∧
      (¬ IEnd (wordCells u) v ((x : Int), (y : Int)) → e3 = num t.east e2) := by
    rcases hj' with ⟨he1, he⟩ | ⟨he1, he⟩
    · have := (endW_iff hR hv h2).mp he1
      exact ⟨fun _ => he, fun h => absurd this h⟩
    · have := (notEndW_iff hR hv h2).mp he1
      exact ⟨fun h => absurd h this, fun _ => he⟩
  have := AHolds.tr hv hf hc hn ht rfl s' o hg hJ hJ'
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v, e3, t.color v, hv, le_of_isBinary (hbin t ht) v, hD,
    this⟩)))

theorem sound_vert (hbin : ∀ t ∈ T, IsBinary t) (hR : Reads u w n) (hF : FrameOK u)
    (hs : ∀ a1 a2 a3 a4, a1 ≤ n → a2 ≤ n → a3 ≤ n → a4 ≤ n → CBit w n a1 a2 a3 a4 →
      ASem T u a1 a2 a3 a4)
    {v : Side} (hv : IsVert v) {x y C D e1 e2 e3 : Nat} (h : VertW T w n x y C D e1 e2 e3 v) :
    ASem T u x y C D := by
  rcases h with h | h | h | h | h
  · exact sound_fpreStart hR hs hv h
  · exact sound_fpreStep hbin hR hF hs hv h
  · exact sound_fsufEnd hR hs hv h
  · exact sound_fsufStep hbin hR hF hs hv h
  · exact sound_tr hbin hR hF hs hv h

/-- **The rules derive facts.** On a word that reads the input and whose bits of quadruples
are facts, a quadruple that satisfies one of the rules is a fact. -/
theorem asem_of_rules (hbin : ∀ t ∈ T, IsBinary t) (hR : Reads u w n) (hF : FrameOK u)
    (hs : ∀ a1 a2 a3 a4, a1 ≤ n → a2 ≤ n → a3 ≤ n → a4 ≤ n → CBit w n a1 a2 a3 a4 →
      ASem T u a1 a2 a3 a4)
    {x y C D e1 e2 e3 : Nat}
    (h : GpreStartW w n x y C D ∨ GpreStepW T w n x y C D e1 e2 e3 ∨ GsufEndW w n x y C D ∨
      GsufStepW T w n x y C D e1 e2 e3 ∨ VertW T w n x y C D e1 e2 e3 .north ∨
      VertW T w n x y C D e1 e2 e3 .south) :
    ASem T u x y C D := by
  rcases h with h | h | h | h | h | h
  · exact sound_gpreStart hR hF h
  · exact sound_gpreStep hbin hR hF hs h
  · exact sound_gsufEnd hR hF h
  · exact sound_gsufStep hbin hR hF hs h
  · exact sound_vert hbin hR hF hs (Or.inl rfl) h
  · exact sound_vert hbin hR hF hs (Or.inr rfl) h

end Sound

end Tiling.Wang4
