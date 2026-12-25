module

public import Tiling.Topo.Boundary
import Lean.Elab.Tactic.Omega

/-!
# The boundary of a region is one closed walk

The boundary edges of a region form a single closed walk that passes through every boundary
point exactly once (`exists_boundary_walk`, `exists_boundary_cycle`): for every boundary point
`o` there is a list `w` of points without repetition that ends with `o`, contains exactly the
boundary points, and such that the directed boundary edges are exactly the steps of the closed
walk `o :: w`.

The proof has two parts.

* Following the boundary edges backward from `o` gives a chain of boundary points. Since
  exactly one boundary edge leaves every boundary point, the first point that repeats is `o`,
  and since there are finitely many boundary points, the chain closes
  (`exists_closed_chain`).
* The closed chain is a closed walk of points, and it defines a parity of cells that changes
  exactly across its edges. As its edges are boundary edges, all cells of the region have one
  parity and all other cells have the parity `0` of the cells far away; the two parities differ
  because the walk has an edge. Hence every boundary edge is crossed by the walk, that is, it is
  an edge of the walk (`bEdge_mem_steps`).
-/

@[expose] public section

namespace Tiling.Topo

open Tiling

/-! ## Steps of lists without repetition -/

/-- The second entry of a step of `a :: l` is an entry of `l`. -/
theorem snd_mem_of_mem_steps {α : Type} {a : α} {l : List α} {s : α × α}
    (h : s ∈ steps (a :: l)) : s.2 ∈ l := by
  induction l generalizing a with
  | nil => simp at h
  | cons b l ih =>
    rw [steps_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

/-- An entry of a list other than its last entry is the first entry of a step. -/
theorem exists_step_of_ne_last {α : Type} {l : List α} {x o : α} (hx : x ∈ l)
    (hlast : l.getLast? = some o) (hne : x ≠ o) : ∃ y, (x, y) ∈ steps l := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    cases l with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      rw [List.mem_singleton] at hx
      exact absurd (hx.trans hlast) hne
    | cons b l =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, by rw [steps_cons_cons]; exact List.mem_cons_self ..⟩
      · rw [List.getLast?_cons_cons] at hlast
        obtain ⟨y, hy⟩ := ih hx hlast
        exact ⟨y, by rw [steps_cons_cons]; exact List.mem_cons_of_mem _ hy⟩

/-- In a list without repetition, the first entry of a step is not the last entry of the
list. -/
theorem fst_ne_last_of_mem_steps {α : Type} {l : List α} {o : α} (hnd : l.Nodup)
    (hlast : l.getLast? = some o) {s : α × α} (hs : s ∈ steps l) : s.1 ≠ o := by
  induction l with
  | nil => simp at hs
  | cons a l ih =>
    cases l with
    | nil => simp at hs
    | cons b l =>
      rw [List.getLast?_cons_cons] at hlast
      rw [steps_cons_cons, List.mem_cons] at hs
      have hnd' := List.nodup_cons.mp hnd
      rcases hs with rfl | hs
      · intro e
        have e' : a = o := e
        rw [e'] at hnd'
        exact hnd'.1 (List.mem_of_getLast? hlast)
      · exact ih hnd'.2 hlast hs

/-! ## The chain of boundary edges closes -/

/-- **Extending a chain of boundary edges backward.** Let `z :: w` be a chain of boundary
edges of a region without repetition that ends at `o`. A point `q` with a boundary edge to `z`
is `o` or does not occur in the chain. -/
theorem chain_extend {R : Cell → Prop} (hR : IsRegion R) {o z : Point} {w : List Point}
    (hnd : (z :: w).Nodup) (hch : ∀ s, s ∈ steps (z :: w) → BEdge R s.1 s.2)
    (hlast : (z :: w).getLast? = some o) {q : Point} (hq : BEdge R q z) :
    q = o ∨ q ∉ z :: w := by
  by_cases hmem : q ∈ z :: w
  · left
    apply Classical.byContradiction
    intro hne
    obtain ⟨y, hy⟩ := exists_step_of_ne_last hmem hlast hne
    have hyz : y = z := bEdge_out_unique hR (hch _ hy) hq
    rw [hyz] at hy
    exact (List.nodup_cons.mp hnd).1 (snd_mem_of_mem_steps hy)
  · exact Or.inr hmem

/-- **The chain closes.** For every boundary point `o` of a region there is a list `w` of
boundary points without repetition that ends with `o` such that all steps of `o :: w` are
boundary edges. -/
theorem exists_closed_chain {R : Cell → Prop} (hR : IsRegion R) {o : Point}
    (ho : BoundaryPoint R o) :
    ∃ w : List Point, w.Nodup ∧ w.getLast? = some o ∧ (∀ p, p ∈ w → BoundaryPoint R p) ∧
      ∀ s, s ∈ steps (o :: w) → BEdge R s.1 s.2 := by
  obtain ⟨pts, hpts⟩ := exists_boundary_list hR.2.1
  have key : ∀ n : Nat,
      (∃ w : List Point, w.Nodup ∧ w.getLast? = some o ∧ (∀ p, p ∈ w → BoundaryPoint R p) ∧
        (∀ s, s ∈ steps w → BEdge R s.1 s.2) ∧ n < w.length) ∨
      (∃ w : List Point, w.Nodup ∧ w.getLast? = some o ∧ (∀ p, p ∈ w → BoundaryPoint R p) ∧
        ∀ s, s ∈ steps (o :: w) → BEdge R s.1 s.2) := by
    intro n
    induction n with
    | zero =>
      refine Or.inl ⟨[o], by simp, rfl, ?_, by simp, by simp⟩
      intro p hp
      rw [List.mem_singleton] at hp
      rw [hp]; exact ho
    | succ n ih =>
      rcases ih with ⟨w, hnd, hlast, hbd, hch, hlen⟩ | h
      · cases w with
        | nil => simp at hlast
        | cons z w =>
          obtain ⟨q, hq⟩ := exists_bEdge_in (hbd z (List.mem_cons_self ..))
          rcases chain_extend hR hnd hch hlast hq with hqo | hqw
          · right
            refine ⟨z :: w, hnd, hlast, hbd, ?_⟩
            intro s hs
            rw [steps_cons_cons, List.mem_cons] at hs
            rcases hs with rfl | hs
            · rw [← hqo]; exact hq
            · exact hch s hs
          · left
            refine ⟨q :: z :: w, List.nodup_cons.mpr ⟨hqw, hnd⟩, ?_, ?_, ?_, ?_⟩
            · rw [List.getLast?_cons_cons]; exact hlast
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp
              · exact hq.left
              · exact hbd p hp
            · intro s hs
              rw [steps_cons_cons, List.mem_cons] at hs
              rcases hs with rfl | hs
              · exact hq
              · exact hch s hs
            · simp only [List.length_cons] at hlen ⊢; omega
      · exact Or.inr h
  rcases key pts.length with ⟨w, hnd, _, hbd, _, hlen⟩ | h
  · exfalso
    have := length_le_of_nodup hnd pts (fun p hp => hpts p (hbd p hp))
    omega
  · exact h

/-! ## Parities of cells along a closed walk of boundary edges -/

section closedWalk

variable {R : Cell → Prop} {W : List Point}

/-- A closed walk along boundary edges gives the same parity to a cell and its south neighbor
if both or neither belong to the set. -/
theorem dualPar_south_eq (hW : IsClosed W) (hw : IsWalk W)
    (hch : ∀ s, s ∈ steps W → BEdge R s.1 s.2) (x y : Int) (hiff : R (x, y) ↔ R (x, y + 1)) :
    dualPar W (x, y) = dualPar W (x, y + 1) := by
  have h := dualPar_hedge hW hw x (y + 1)
  have e : y + 1 - 1 = y := by omega
  rw [e] at h
  have z : crossings W (x, y + 1) (x + 1, y + 1) = 0 := by
    apply crossings_eq_zero_of_not_mem
    · intro hs
      have hb := (bEdge_east_iff R x (y + 1)).mp (hch _ hs)
      rw [e] at hb
      exact hb.2 (hiff.mpr hb.1)
    · intro hs
      have hb := (bEdge_west_iff R x (y + 1)).mp (hch _ hs)
      rw [e] at hb
      exact hb.2 (hiff.mp hb.1)
  have := dualPar_lt_two W (x, y)
  have := dualPar_lt_two W (x, y + 1)
  omega

/-- A walk along boundary edges gives the same parity to a cell and its east neighbor if both
or neither belong to the set. -/
theorem dualPar_east_eq (hch : ∀ s, s ∈ steps W → BEdge R s.1 s.2) (x y : Int)
    (hiff : R (x, y) ↔ R (x + 1, y)) : dualPar W (x, y) = dualPar W (x + 1, y) := by
  have h := dualPar_vedge W (x + 1) y
  have e : x + 1 - 1 = x := by omega
  rw [e] at h
  have z : crossings W (x + 1, y) (x + 1, y + 1) = 0 := by
    apply crossings_eq_zero_of_not_mem
    · intro hs
      have hb := (bEdge_south_iff R (x + 1) y).mp (hch _ hs)
      rw [e] at hb
      exact hb.2 (hiff.mp hb.1)
    · intro hs
      have hb := (bEdge_north_iff R (x + 1) y).mp (hch _ hs)
      rw [e] at hb
      exact hb.2 (hiff.mpr hb.1)
  have := dualPar_lt_two W (x, y)
  have := dualPar_lt_two W (x + 1, y)
  omega

/-- A closed walk along boundary edges gives the same parity to adjacent cells if both or
neither belong to the set. -/
theorem dualPar_adjacent_eq (hW : IsClosed W) (hw : IsWalk W)
    (hch : ∀ s, s ∈ steps W → BEdge R s.1 s.2) {c d : Cell} (hadj : Adjacent c d)
    (hiff : R c ↔ R d) : dualPar W c = dualPar W d := by
  obtain ⟨cx, cy⟩ := c
  obtain ⟨dx, dy⟩ := d
  unfold Adjacent at hadj
  dsimp only at hadj
  rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · subst h1; subst h2
    exact dualPar_south_eq hW hw hch cx cy hiff
  · subst h1; subst h2
    exact (dualPar_south_eq hW hw hch cx dy hiff.symm).symm
  · subst h1; subst h2
    exact dualPar_east_eq hch cx cy hiff
  · subst h1; subst h2
    exact (dualPar_east_eq hch dx cy hiff.symm).symm

/-- Along a path of cells that all belong to the set, or all lie outside, the parity is
constant. -/
theorem dualPar_joined_eq (hW : IsClosed W) (hw : IsWalk W)
    (hch : ∀ s, s ∈ steps W → BEdge R s.1 s.2) {T : Cell → Prop}
    (hT : ∀ c d, T c → T d → (R c ↔ R d)) {a b : Cell} (h : Joined T a b) (ha : T a) :
    dualPar W a = dualPar W b := by
  induction h with
  | refl => rfl
  | @step d e path adj mem ih =>
    exact ih.trans (dualPar_adjacent_eq hW hw hch adj (hT d e (path.mem ha) mem))

/-- **The two cells at a boundary edge.** A boundary edge from `a` to `b` has a cell of the
set on one side and a cell outside the set on the other, and their parities and the number of
steps of the closed walk along the edge add up to an even number. -/
theorem BEdge.exists_cells {a b : Point} (h : BEdge R a b) (hW : IsClosed W) (hw : IsWalk W) :
    ∃ c d, R c ∧ ¬ R d ∧ (dualPar W c + dualPar W d + crossings W a b) % 2 = 0 := by
  obtain ⟨ax, ay⟩ := a
  unfold BEdge at h
  dsimp only at h
  rcases h with ⟨hb, h1, h2⟩ | ⟨hb, h1, h2⟩ | ⟨hb, h1, h2⟩ | ⟨hb, h1, h2⟩
  · refine ⟨_, _, h1, h2, ?_⟩
    have := dualPar_hedge hW hw ax ay
    rw [hb]; omega
  · refine ⟨_, _, h1, h2, ?_⟩
    have := dualPar_vedge W ax ay
    rw [hb]; omega
  · refine ⟨_, _, h1, h2, ?_⟩
    have := dualPar_hedge hW hw (ax - 1) ay
    have e : ax - 1 + 1 = ax := by omega
    rw [e, crossings_comm] at this
    rw [hb]; omega
  · refine ⟨_, _, h1, h2, ?_⟩
    have := dualPar_vedge W ax (ay - 1)
    have e : ay - 1 + 1 = ay := by omega
    rw [e, crossings_comm] at this
    rw [hb]; omega

end closedWalk

/-- **Every boundary edge lies on the closed chain.** Let `w` be a list of boundary points of a
region `R` without repetition that ends with `o` such that all steps of `o :: w` are boundary
edges. Then every boundary edge of `R` is a step of `o :: w`. -/
theorem bEdge_mem_steps {R : Cell → Prop} (hR : IsRegion R) {o : Point} {w : List Point}
    (hnd : w.Nodup) (hlast : w.getLast? = some o) (hbd : ∀ p, p ∈ w → BoundaryPoint R p)
    (hch : ∀ s, s ∈ steps (o :: w) → BEdge R s.1 s.2) {p q : Point} (h : BEdge R p q) :
    (p, q) ∈ steps (o :: w) := by
  obtain ⟨_, hfin, hconn, hcompl⟩ := hR
  have hW : IsClosed (o :: w) := by
    unfold IsClosed
    cases w with
    | nil => simp at hlast
    | cons z w => rw [List.getLast?_cons_cons, hlast]; rfl
  have hw : IsWalk (o :: w) := fun s hs => (hch s hs).adjacent
  -- all cells of the region have one parity
  have hin : ∀ c d, R c → R d → dualPar (o :: w) c = dualPar (o :: w) d := fun c d hc hd =>
    dualPar_joined_eq hW hw hch (fun _ _ h1 h2 => ⟨fun _ => h2, fun _ => h1⟩) (hconn c d hc hd) hc
  -- all cells outside the region have the parity `0`
  have hout : ∀ d, ¬ R d → dualPar (o :: w) d = 0 := by
    obtain ⟨cells, hcells⟩ := hfin
    obtain ⟨M, hM⟩ := exists_bound cells
    have hf : ¬ R (M, 0) := by
      intro hs
      have := hM _ (hcells _ hs)
      dsimp only at this
      omega
    intro d hd
    rw [dualPar_joined_eq hW hw hch (T := fun c => ¬ R c)
      (fun _ _ h1 h2 => ⟨fun h => absurd h h1, fun h => absurd h h2⟩) (hcompl d (M, 0) hd hf) hd]
    apply dualPar_far
    intro p hp
    have hpb : BoundaryPoint R p := by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hbd _ (List.mem_of_getLast? hlast)
      · exact hbd p hp
    obtain ⟨⟨c, hc, hpc, _⟩, _⟩ := hpb
    have := hM c (hcells c hc)
    dsimp only
    omega
  -- the first edge of the walk is crossed once
  have hone : ∀ c, R c → dualPar (o :: w) c = 1 := by
    cases w with
    | nil => simp at hlast
    | cons z w =>
      have hoz : BEdge R o z := hch (o, z) (by rw [steps_cons_cons]; exact List.mem_cons_self ..)
      have hcr : crossings (o :: z :: w) o z = 1 := by
        rw [crossings_cons_cons]
        have z0 : crossings (z :: w) o z = 0 := by
          apply crossings_eq_zero_of_not_mem
          · intro hs
            exact fst_ne_last_of_mem_steps hnd hlast hs rfl
          · intro hs
            have : BEdge R z o := hch (z, o) (by
              rw [steps_cons_cons]; exact List.mem_cons_of_mem _ hs)
            exact hoz.asymm this
        have a1 : across o z (o, z) = true := by
          unfold across
          exact decide_eq_true (Or.inl ⟨rfl, rfl⟩)
        rw [z0, a1]
        rfl
      obtain ⟨c₁, d₁, hc₁, hd₁, hpar⟩ := hoz.exists_cells hW hw
      have h0 := hout d₁ hd₁
      have hlt := dualPar_lt_two (o :: z :: w) c₁
      intro c hc
      rw [hin c c₁ hc hc₁]
      omega
  -- every boundary edge is crossed
  obtain ⟨c, d, hc, hd, hpar⟩ := h.exists_cells hW hw
  have h1 := hone c hc
  have h0 := hout d hd
  have hne : crossings (o :: w) p q ≠ 0 := by omega
  apply Classical.byContradiction
  intro hpq
  apply hne
  apply crossings_eq_zero_of_not_mem hpq
  intro hqp
  exact h.asymm (hch _ hqp)

/-- **The boundary of a region is one closed walk.** Let `o` be a boundary point of a region
`R`. There is a list `w` of points without repetition that ends with `o` and consists of all
boundary points of `R`, such that the directed boundary edges of `R` are exactly the steps of
the closed walk `o :: w`. Thus the walk starts at `o`, follows the boundary edges with the
region on its right-hand side, passes through every boundary point exactly once and returns
to `o`. -/
theorem exists_boundary_walk {R : Cell → Prop} (hR : IsRegion R) {o : Point}
    (ho : BoundaryPoint R o) :
    ∃ w : List Point, w.Nodup ∧ w.getLast? = some o ∧ (∀ p, p ∈ w ↔ BoundaryPoint R p) ∧
      ∀ p q, BEdge R p q ↔ (p, q) ∈ steps (o :: w) := by
  obtain ⟨w, hnd, hlast, hbd, hch⟩ := exists_closed_chain hR ho
  have hall : ∀ p q, BEdge R p q → (p, q) ∈ steps (o :: w) :=
    fun p q h => bEdge_mem_steps hR hnd hlast hbd hch h
  refine ⟨w, hnd, hlast, fun p => ⟨hbd p, fun hp => ?_⟩, fun p q => ⟨hall p q, fun h => hch _ h⟩⟩
  obtain ⟨q, hq⟩ := exists_bEdge_in hp
  exact snd_mem_of_mem_steps (hall q p hq)

/-- **The boundary of a region as a cycle.** Let `o` be a boundary point of a region `R`. There
is a list `γ` of points without repetition that starts with `o` and consists of all boundary
points of `R`, such that the directed boundary edges of `R` are exactly the steps of the closed
walk `γ ++ [o]`. -/
theorem exists_boundary_cycle {R : Cell → Prop} (hR : IsRegion R) {o : Point}
    (ho : BoundaryPoint R o) :
    ∃ γ : List Point, γ.head? = some o ∧ γ.Nodup ∧ (∀ p, p ∈ γ ↔ BoundaryPoint R p) ∧
      ∀ p q, BEdge R p q ↔ (p, q) ∈ steps (γ ++ [o]) := by
  obtain ⟨w, hnd, hlast, hmem, hsteps⟩ := exists_boundary_walk hR ho
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
  have hnd' := List.nodup_append.mp hnd
  refine ⟨o :: ys, rfl, List.nodup_cons.mpr ⟨?_, hnd'.1⟩, fun p => ?_, fun p q => ?_⟩
  · intro ho'
    exact hnd'.2.2 o ho' o (List.mem_singleton.mpr rfl) rfl
  · rw [← hmem p, List.mem_cons, List.mem_append, List.mem_singleton]
    exact ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩
  · rw [hsteps p q, List.cons_append]

/-- **The boundary is connected.** From every boundary point of a region, every other boundary
point is reached by a walk along boundary edges: a list of points from `o` to `p` all of whose
steps are boundary edges. -/
theorem exists_boundary_path {R : Cell → Prop} (hR : IsRegion R) {o p : Point}
    (ho : BoundaryPoint R o) (hp : BoundaryPoint R p) :
    ∃ l : List Point, l.head? = some o ∧ l.getLast? = some p ∧
      ∀ s, s ∈ steps l → BEdge R s.1 s.2 := by
  obtain ⟨w, _, _, hmem, hsteps⟩ := exists_boundary_walk hR ho
  -- every entry of `w` is reached from `o` along a prefix of the walk
  have key : ∀ (l : List Point) (a : Point), (∀ s, s ∈ steps (a :: l) → BEdge R s.1 s.2) →
      ∀ x, x ∈ l → ∃ m : List Point, m.head? = some a ∧ m.getLast? = some x ∧
        ∀ s, s ∈ steps m → BEdge R s.1 s.2 := by
    intro l
    induction l with
    | nil => intro a _ x hx; simp at hx
    | cons b l ih =>
      intro a hch x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨[a, x], rfl, rfl, ?_⟩
        intro s hs
        apply hch
        rw [steps_cons_cons]
        rw [steps_cons_cons, steps_singleton, List.mem_singleton] at hs
        rw [hs]; exact List.mem_cons_self ..
      · obtain ⟨m, hm1, hm2, hm3⟩ := ih b (fun s hs => hch s (by
          rw [steps_cons_cons]; exact List.mem_cons_of_mem _ hs)) x hx
        cases m with
        | nil => simp at hm1
        | cons b' m =>
          simp only [List.head?_cons, Option.some.injEq] at hm1
          subst hm1
          refine ⟨a :: b' :: m, rfl, by rw [List.getLast?_cons_cons]; exact hm2, ?_⟩
          intro s hs
          rw [steps_cons_cons, List.mem_cons] at hs
          rcases hs with rfl | hs
          · apply hch; rw [steps_cons_cons]; exact List.mem_cons_self ..
          · exact hm3 s hs
  exact key w o (fun s hs => (hsteps s.1 s.2).mpr hs) p ((hmem p).mpr hp)

end Tiling.Topo
