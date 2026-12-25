module

public import Tiling.Wang4.HtHeights
import Lean.Elab.Tactic.Omega

/-!
# The palette `{1, 2, 4, 9}`: heights of a whole region

A tiling of a region by `{1, 2, 4, 9}` in which every monomer has a cell below it gives heights
on all cuts that satisfy the conditions at every cell (`exists_rowOK`).

The heights are those of a tiling with the least number of monomers. The bases of the rows are
chosen along a tree order of the rows (`exists_tree_assign`): every row other than the first
overlaps exactly one earlier row, and its base is shifted by an even number so that the two
rows are aligned (`exists_pair_shift`). Since overlapping rows always form such a pair, all
conditions between rows hold. The heights of adjacent cells differ by at most one, so along a
chain of adjacent cells from a root the heights stay within the length of a list of the cells
(`exists_rank`), and an even shift brings them into `[0, 2 L + 3]`.
-/

@[expose] public section

namespace Tiling.Wang4

open Tiling Tiling.Topo

/-- **Values along a tree order.** Let every row of a tree order have admissible values (`P`),
and let every admissible value of a row extend to an admissible value of an overlapping row
that is compatible with it (`G`, a symmetric relation). Then there are admissible values for
all rows that are compatible for all overlapping pairs. -/
theorem exists_tree_assign (P : Row → Int → Prop) (G : Row → Row → Int → Int → Prop)
    (hsymm : ∀ r s a b, G r s a b → G s r b a) {l : List Row} (h : TreeOrder l)
    (hnd : l.Nodup) (hP : ∀ r, r ∈ l → ∃ a, P r a)
    (hext : ∀ r s, r ∈ l → s ∈ l → Overlap r s → ∀ b, P s b → ∃ a, P r a ∧ G r s a b) :
    ∃ β : Row → Int, (∀ r, r ∈ l → P r (β r)) ∧
      ∀ r s, r ∈ l → s ∈ l → Overlap r s → G r s (β r) (β s) := by
  induction h with
  | single r =>
    obtain ⟨a, ha⟩ := hP r (List.mem_singleton.mpr rfl)
    refine ⟨fun _ => a, fun t ht => ?_, fun t s ht hs hov => ?_⟩
    · rw [List.mem_singleton] at ht
      subst ht
      exact ha
    · rw [List.mem_singleton] at ht hs
      subst ht hs
      exact absurd rfl hov.ne
  | @snoc l r p h hp hov huniq ih =>
    have hrl : r ∉ l := by
      intro hr
      have := List.nodup_append.mp hnd
      exact this.2.2 r hr r (List.mem_singleton.mpr rfl) rfl
    obtain ⟨β, hβP, hβG⟩ := ih (List.nodup_append.mp hnd).1
      (fun t ht => hP t (List.mem_append_left _ ht))
      (fun t s ht hs hts => hext t s (List.mem_append_left _ ht) (List.mem_append_left _ hs) hts)
    have hpm : p ∈ l ++ [r] := List.mem_append_left _ hp
    have hrm : r ∈ l ++ [r] := List.mem_append_right _ (List.mem_singleton.mpr rfl)
    obtain ⟨a, ha, hG⟩ := hext r p hrm hpm hov (β p) (hβP p hp)
    have hne : ∀ t, t ∈ l → t ≠ r := fun t ht he => hrl (he ▸ ht)
    let β' : Row → Int := fun t => if t = r then a else β t
    have hβ'r : β' r = a := by simp only [β', ↓reduceIte]
    have hβ't : ∀ t, t ∈ l → β' t = β t := fun t ht => by simp only [β', hne t ht, ↓reduceIte]
    refine ⟨β', fun t ht => ?_, fun t s ht hs hts => ?_⟩
    · rcases List.mem_append.mp ht with ht' | ht'
      · rw [hβ't t ht']
        exact hβP t ht'
      · rw [List.mem_singleton] at ht'
        rw [ht', hβ'r]
        exact ha
    · rcases List.mem_append.mp ht with ht' | ht' <;> rcases List.mem_append.mp hs with hs' | hs'
      · rw [hβ't t ht', hβ't s hs']
        exact hβG t s ht' hs' hts
      · rw [List.mem_singleton] at hs'
        rw [hs'] at hts ⊢
        have := huniq t ht' hts.symm
        rw [hβ't t ht', hβ'r, this]
        exact hsymm _ _ _ _ hG
      · rw [List.mem_singleton] at ht'
        rw [ht'] at hts ⊢
        have := huniq s hs' hts
        rw [hβ't s hs', hβ'r, this]
        exact hG
      · rw [List.mem_singleton] at ht' hs'
        rw [ht', hs'] at hts
        exact absurd rfl hts.ne

/-- Two rows of a set whose cut ranges share a cut in the same line are equal. -/
theorem row_eq_of_cut {S : Cell → Prop} {r r' : Row} (hr : IsRowOf S r) (hr' : IsRowOf S r')
    (hy : r.y = r'.y) {X : Int} (h1 : r.x0 - 1 ≤ X) (h2 : X ≤ r.x1) (h1' : r'.x0 - 1 ≤ X)
    (h2' : X ≤ r'.x1) : r = r' := by
  obtain ⟨hr0, hr1, hr2, hr3⟩ := hr
  obtain ⟨hr0', hr1', hr2', hr3'⟩ := hr'
  by_cases hX : r.x0 ≤ X ∧ r'.x0 ≤ X
  · exact IsRowOf.eq_of_mem ⟨hr0, hr1, hr2, hr3⟩ ⟨hr0', hr1', hr2', hr3'⟩
      (c := (X, r.y)) ⟨rfl, hX.1, h2⟩ ⟨hy, hX.2, h2'⟩
  · by_cases hx0 : r.x0 = r'.x0
    · exact IsRowOf.eq_of_mem ⟨hr0, hr1, hr2, hr3⟩ ⟨hr0', hr1', hr2', hr3'⟩
        (c := (r.x0, r.y)) ⟨rfl, Int.le_refl _, hr0⟩ ⟨hy, by omega, by omega⟩
    · exfalso
      by_cases hlt : r.x0 < r'.x0
      · have := hr1 (r'.x0 - 1) (by omega) (by omega)
        rw [hy] at this
        exact hr2' this
      · have := hr1' (r.x0 - 1) (by omega) (by omega)
        rw [← hy] at this
        exact hr2 this

open Classical in
/-- The heights of all cuts: the height of a cut in the row of the list that contains it. -/
noncomputable def cutH (tile : Cell → WangTile) (rows : List Row) (β : Row → Int) (v : Cell) :
    Int :=
  if h : ∃ r, r ∈ rows ∧ r.y = v.2 ∧ r.x0 - 1 ≤ v.1 ∧ v.1 ≤ r.x1 then
    rowH tile (Classical.choose h) (β (Classical.choose h)) v.1
  else 0

theorem cutH_eq {S : Cell → Prop} {tile : Cell → WangTile} {rows : List Row} {β : Row → Int}
    (hrows : ∀ r, r ∈ rows → IsRowOf S r) {r : Row} (hr : r ∈ rows) {X Y : Int} (hy : r.y = Y)
    (h1 : r.x0 - 1 ≤ X) (h2 : X ≤ r.x1) : cutH tile rows β (X, Y) = rowH tile r (β r) X := by
  have hex : ∃ r, r ∈ rows ∧ r.y = (X, Y).2 ∧ r.x0 - 1 ≤ (X, Y).1 ∧ (X, Y).1 ≤ r.x1 :=
    ⟨r, hr, hy, h1, h2⟩
  unfold cutH
  rw [dite_eq_left hex]
  have hs := Classical.choose_spec hex
  have he : Classical.choose hex = r :=
    row_eq_of_cut (hrows _ hs.1) (hrows r hr) (by rw [hs.2.1, hy]) hs.2.2.1 hs.2.2.2 h1 h2
  rw [he]

theorem rowCellOK_shift {S : Cell → Prop} {frame : Cell → Side → Nat} {g : Cell → Int} {e : Int}
    (he : e % 2 = 0) {c : Cell} (h : RowCellOK S frame g c) :
    RowCellOK S frame (fun v => g v + e) c := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8⟩ := h
  unfold RowCellOK
  dsimp only
  refine ⟨⟨by omega, by omega, fun hb => by have := h3 (by omega); omega⟩, fun hn => ?_,
    fun hn => ?_, fun hn hf => ?_, fun hn => ?_, fun hn => ?_⟩
  · have := h4 hn; omega
  · have := h5 hn; omega
  · have := h6 hn hf; omega
  · have := h7 hn; omega
  · have := h8 hn; omega

/-- **Heights from a tiling.** Let a region `S`, whose cells are those of the list `L`, have a
tiling by `{1, 2, 4, 9}`, and let no south side of `S` on the boundary have the frame color `1`.
Then there are heights on the cuts with values in `[0, 2 |L| + 3]` at the cuts of the cells
that satisfy the conditions at every cell. -/
theorem exists_rowOK {S : Cell → Prop} {frame : Cell → Side → Nat} (hR : IsRegion S)
    (hnf : ∀ c, S c → ¬ S (c.1, c.2 + 1) → frame c .south ≠ 1) (L : List Cell)
    (hL : ∀ c, S c ↔ c ∈ L) {tile₀ : Cell → WangTile}
    (ht₀ : IsWangTiling (paletteTiles [1, 2, 4, 9]) S frame tile₀) :
    ∃ g : Cell → Int, (∀ c, S c → RowCellOK S frame g c) ∧
      ∀ c, S c → 0 ≤ g (c.1 - 1, c.2) ∧ g (c.1 - 1, c.2) ≤ 2 * L.length + 3 ∧
        0 ≤ g c ∧ g c ≤ 2 * L.length + 3 := by
  -- a tiling with the least number of monomers
  obtain ⟨tile, ht, hmin⟩ := exists_min_of_exists
    (fun t => IsWangTiling (paletteTiles [1, 2, 4, 9]) S frame t) (monoCount L) ⟨tile₀, ht₀⟩
  have hL' : ∀ c, S c → c ∈ L := fun c hc => (hL c).mp hc
  -- the rows in a tree order, and their bases
  obtain ⟨rows, hnd, hrows, htree⟩ := exists_rowOrder' hR
  let G : Row → Row → Int → Int → Prop := fun r s a b =>
    (r.y + 1 = s.y → PairOK tile r s a b) ∧ (s.y + 1 = r.y → PairOK tile s r b a)
  obtain ⟨β, hβP, hβG⟩ := exists_tree_assign (RowBase tile) G
    (fun r s a b h => ⟨h.2, h.1⟩) htree hnd
    (fun r _ => ⟨r.x0 - 1 - (tile (r.x0, r.y)).west, by unfold RowBase; omega⟩)
    (by
      intro r s hr hs hov b hb
      have hr' := (hrows r).mp hr
      have hs' := (hrows s).mp hs
      obtain ⟨hy, ho1, ho2⟩ := hov
      have a₀ : RowBase tile r (r.x0 - 1 - (tile (r.x0, r.y)).west) := by
        unfold RowBase; omega
      rcases hy with hy | hy
      · obtain ⟨e, he, hp⟩ := exists_pair_shift' hL' hnf ht hmin hr' hs' hy ho1 ho2 a₀ hb
        exact ⟨_, (rowBase_shift he).mpr a₀, fun _ => hp, fun h => by omega⟩
      · obtain ⟨e, he, hp⟩ := exists_pair_shift hL' hnf ht hmin hs' hr' hy ho2 ho1 hb a₀
        exact ⟨_, (rowBase_shift he).mpr a₀, fun h => by omega, fun _ => hp⟩)
  let g := cutH tile rows β
  have hrows' : ∀ r, r ∈ rows → IsRowOf S r := fun r hr => (hrows r).mp hr
  have hfin : ∃ cells : List Cell, ∀ c, S c → c ∈ cells := ⟨L, hL'⟩
  -- the row of a cell
  have rowOf : ∀ c, S c → ∃ r, r ∈ rows ∧ r.Mem c := fun c hc =>
    (IsRowOrder.cover_iff ⟨hnd, hrows, htree⟩ hfin c).mpr hc
  -- the conditions and the closeness at a cell
  have hcell : ∀ c, S c → RowCellOK S frame g c ∧
      (S (c.1, c.2 + 1) → g (c.1, c.2 + 1) - g c ≤ 1 ∧ g c - g (c.1, c.2 + 1) ≤ 1) := by
    intro c hc
    obtain ⟨X, Y⟩ := c
    obtain ⟨r, hr, hry, hrx0, hrx1⟩ := rowOf _ hc
    simp only at hry hrx0 hrx1
    subst hry
    have ga : g (X - 1, r.y) = rowH tile r (β r) (X - 1) :=
      cutH_eq hrows' hr rfl (by omega) (by omega)
    have gb : g (X, r.y) = rowH tile r (β r) X := cutH_eq hrows' hr rfl (by omega) hrx1
    have hin := rowCellOK_in_row ht hnf (hrows' r hr) (hβP r hr) hrx0 hrx1
    simp only at hin
    obtain ⟨i1, i2, i3, i4, i5⟩ := hin
    have hbelow : S (X, r.y + 1) → ∃ l, l ∈ rows ∧ r.y + 1 = l.y ∧ l.x0 ≤ X ∧ X ≤ l.x1 ∧
        PairOK tile r l (β r) (β l) := by
      intro hb
      obtain ⟨l, hl, hly, hlx0, hlx1⟩ := rowOf _ hb
      simp only at hly hlx0 hlx1
      have hov : Overlap r l := ⟨Or.inl hly, by omega, by omega⟩
      exact ⟨l, hl, hly, hlx0, hlx1, (hβG r l hr hl hov).1 hly⟩
    have hbelow' : S (X, r.y + 1) → (g (X, r.y + 1) ≤ g (X - 1, r.y) + 1 ∧
        (g (X, r.y) ≤ g (X - 1, r.y) ∨ g (X, r.y) ≤ g (X - 1, r.y + 1))) ∧
        g (X, r.y + 1) - g (X, r.y) ≤ 1 ∧ g (X, r.y) - g (X, r.y + 1) ≤ 1 := by
      intro hb
      obtain ⟨l, hl, hly, hlx0, hlx1, hp⟩ := hbelow hb
      have gc : g (X - 1, r.y + 1) = rowH tile l (β l) (X - 1) :=
        cutH_eq hrows' hl hly.symm (by omega) (by omega)
      have gd : g (X, r.y + 1) = rowH tile l (β l) X :=
        cutH_eq hrows' hl hly.symm (by omega) hlx1
      rw [ga, gb, gc, gd]
      exact hp X (by omega) (by omega)
    refine ⟨?_, fun hb => (hbelow' hb).2⟩
    show (g (X - 1, r.y) ≤ g (X, r.y) ∧ g (X, r.y) ≤ g (X - 1, r.y) + 1 ∧
        (g (X, r.y) = g (X - 1, r.y) + 1 → (X - 1 - g (X - 1, r.y)) % 2 = 0)) ∧
      (¬ S (X - 1, r.y) → (X - 1 - g (X - 1, r.y) - frame (X, r.y) .west) % 2 = 0) ∧
      (¬ S (X + 1, r.y) → (X - g (X, r.y) - frame (X, r.y) .east) % 2 = 0) ∧
      (¬ S (X, r.y - 1) → frame (X, r.y) .north = 1 → (X - 1 - g (X - 1, r.y)) % 2 = 1) ∧
      (¬ S (X, r.y + 1) → g (X, r.y) = g (X - 1, r.y)) ∧
      (S (X, r.y + 1) → g (X, r.y + 1) ≤ g (X - 1, r.y) + 1 ∧
        (g (X, r.y) ≤ g (X - 1, r.y) ∨ g (X, r.y) ≤ g (X - 1, r.y + 1)))
    rw [ga, gb]
    rw [ga, gb] at hbelow'
    exact ⟨i1, i2, i3, i4, i5, fun hb => (hbelow' hb).1⟩
  -- the bound along a chain of adjacent cells
  obtain ⟨root, hroot⟩ := hR.1
  obtain ⟨rank, hrank, hadj⟩ := exists_rank L S hL root hroot
    (fun c hc => hR.2.2.1 root c hroot hc)
  have hstep : ∀ c c', S c → S c' → Adjacent c' c → g c - g c' ≤ 1 ∧ g c' - g c ≤ 1 := by
    intro c c' hc hc' adj
    obtain ⟨X, Y⟩ := c
    obtain ⟨X', Y'⟩ := c'
    unfold Adjacent at adj
    simp only at adj
    rcases adj with ⟨rfl, h1 | h1⟩ | ⟨rfl, h1 | h1⟩
    · subst h1
      have := (hcell _ hc').2 hc
      simp only at this
      omega
    · subst h1
      have := (hcell _ hc).2 hc'
      simp only at this
      omega
    · subst h1
      have := (hcell _ hc).1.1
      simp only [Int.add_sub_cancel] at this
      omega
    · subst h1
      have := (hcell _ hc').1.1
      simp only [Int.add_sub_cancel] at this
      omega
  have key : ∀ k, ∀ c, S c → rank c ≤ k → g c - g root ≤ rank c ∧ g root - g c ≤ rank c := by
    intro k
    induction k with
    | zero =>
      intro c hc hk
      by_cases hcr : c = root
      · subst hcr; omega
      · obtain ⟨c', -, -, hlt⟩ := hadj c hc hcr
        omega
    | succ k ih =>
      intro c hc hk
      by_cases hcr : c = root
      · subst hcr; omega
      · obtain ⟨c', hc', adj, hlt⟩ := hadj c hc hcr
        have h1 := ih c' hc' (by omega)
        have h2 := hstep c c' hc hc' adj
        omega
  have hcuts : ∀ c, S c → g c - g root ≤ L.length + 1 ∧ g root - g c ≤ L.length + 1 ∧
      g (c.1 - 1, c.2) - g root ≤ L.length + 1 ∧ g root - g (c.1 - 1, c.2) ≤ L.length + 1 := by
    intro c hc
    have h1 := key (rank c) c hc (Nat.le_refl _)
    have h2 := hrank c
    have h3 := (hcell c hc).1.1
    omega
  -- an even shift into the domain
  let m : Int := g root - (L.length + 1)
  have he : (m % 2 - m) % 2 = 0 := by omega
  refine ⟨fun v => g v + (m % 2 - m), fun c hc => rowCellOK_shift he (hcell c hc).1,
    fun c hc => ?_⟩
  have := hcuts c hc
  simp only [m]
  omega

end Tiling.Wang4
