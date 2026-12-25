module

public import Tiling.Rect2.GenMin
public import Tiling.Rect2.BarTurn
import Lean.Elab.Tactic.Omega

/-!
# Vertical edges of the largest height and blocks

Let all edges of a labeled tiling by `R = m × n` and `T = r × s` have height at most `K ≥ 2`,
and all exterior edges height less than `K` (`MaxCtx`). Consider a vertical edge of the tiling
of height `K`, with node `N`.

* At every point of the line of the edge where a horizontal edge of the tiling meets it, the
  horizontal node is adjacent to `N` and has height at most `K`, hence it is the lower neighbor
  of `N`, and the label is the unique element of `N` on the edge to the lower neighbor
  (`MaxCtx.corner_low`). Therefore the labels at the two ends of a vertical side of a tile with
  this node are equal, and its length is a multiple of `s` (`MaxCtx.seg_low`): the tile is a copy
  of `T`. The interior points of the side are not corners of other tiles, and the edge is not
  exterior, so the tile on the other side is a copy of `T` with the same bottom and top
  (`MaxCtx.side`).
* The horizontal sides of these two tiles have the lower neighbor `C` of `N` as node, of height
  `K - 1 ≥ 1`. A vertical side of a copy of `T` in this row has height `K` unless its abscissa is
  *low* for `C` (its label is the low element of `C`), and then the first step applies to it
  again. The abscissas of consecutive walls differ by `r`, which generates the residues modulo
  `m`; so the walls between two successive low walls bound exactly `m` copies of `T`, a *block*
  of size `m r × s` whose two ends are low (`HasBlock`, `MaxCtx.block_of_side`).
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling

/-! ### Residues -/

/-- If `m` and `r` are coprime and `m ∣ d r`, then `m ∣ d`. -/
theorem int_dvd_of_coprime {m r : Nat} (hmr : Nat.Coprime m r) {d : Int}
    (h : (m : Int) ∣ d * r) : (m : Int) ∣ d := by
  have h1 := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast]
  exact Nat.Coprime.dvd_of_dvd_mul_right hmr h1

/-- If `m` and `r` are coprime and `0 < d < m`, then `m ∤ d r`. -/
theorem not_dvd_mul {m r : Nat} (hmr : Nat.Coprime m r) {d : Int} (h1 : 0 < d) (h2 : d < m) :
    ¬ (m : Int) ∣ d * r := fun h =>
  not_dvd_of_abs_lt (by omega) (by omega) h2 (int_dvd_of_coprime hmr h)

/-- **Every residue is a multiple of `r`**: if `m` and `r` are coprime, every `a < m` is
congruent to `j r` modulo `m` for some `j < m`. -/
theorem exists_mul_mod {m r : Nat} (hmr : Nat.Coprime m r) (hm : 0 < m) {a : Nat} (ha : a < m) :
    ∃ j : Nat, j < m ∧ (m : Int) ∣ (j : Int) * r - a := by
  have key : ∃ j : Nat, j < m ∧ j * r % m = a := by
    apply Classical.byContradiction
    intro hno
    let L := (List.range m).map (fun j => j * r % m)
    have hnd : L.Nodup := by
      apply List.pairwise_map.mpr
      refine List.pairwise_lt_range.imp_of_mem (fun {j j'} _ hj' hlt e => ?_)
      have hj'' := List.mem_range.mp hj'
      have h2 : m ∣ j' * r - j * r := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e.symm)
      rw [← Nat.sub_mul] at h2
      have h3 := Nat.Coprime.dvd_of_dvd_mul_right hmr h2
      have h4 := Nat.le_of_dvd (by omega) h3
      omega
    have hsub : ∀ x, x ∈ L → x ∈ (List.range m).erase a := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_erase_of_ne (fun e => hno ⟨j, List.mem_range.mp hj, e⟩)]
      exact List.mem_range.mpr (Nat.mod_lt _ hm)
    have := Topo.length_le_of_nodup hnd _ hsub
    rw [List.length_map, List.length_range, List.length_erase_of_mem (List.mem_range.mpr ha),
      List.length_range] at this
    omega
  obtain ⟨j, hj, hjr⟩ := key
  refine ⟨j, hj, ((j * r / m : Nat) : Int), ?_⟩
  have e1 : ((j * r : Nat) : Int) = (j : Int) * r := Int.natCast_mul j r
  have e2 : ((m * (j * r / m) : Nat) : Int) = (m : Int) * ((j * r / m : Nat) : Int) :=
    Int.natCast_mul _ _
  have := Nat.div_add_mod (j * r) m
  omega

/-! ### The hypotheses on the heights -/

/-- **The hypotheses of the analysis of the edges of the largest height `K`**: the parameters are
those of the general case, `K ≥ 2`, every edge of the tiling has height at most `K`, and every
exterior edge has height less than `K` (for the root of the kind `ρ`). -/
structure MaxCtx {m n r s : Nat} {D : Cell → Prop} (ρ : Bool) (T : LabTiling m n r s D)
    (K : Nat) : Prop where
  gen : IsGenPair m n r s
  two_le : 2 ≤ K
  le_E : ∀ x y, TEdgeE D T.placed x y → htE ρ T.lam x y ≤ K
  le_N : ∀ x y, TEdgeN D T.placed x y → htN ρ T.lam x y ≤ K
  ext_E : ∀ x y, ExtE D x y → htE ρ T.lam x y < K
  ext_N : ∀ x y, ExtN D x y → htN ρ T.lam x y < K

/-- The tiling has a *block* at `(A, y₀)`: the `m` copies of `T` at `(A + k r, y₀)`, `k < m`,
side by side; they fill the rectangle of width `m r` and height `s` at `(A, y₀)`. -/
def HasBlock (m r s : Nat) (placed : List (Nat × Nat × Cell)) (A y₀ : Int) : Prop :=
  ∀ k : Nat, k < m → (r, s, (A + (k : Int) * r, y₀)) ∈ placed

/-- In the general case `s` does not divide `n`. -/
theorem not_dvd_n {m n r s : Nat} (hg : IsGenPair m n r s) : ¬ (s : Int) ∣ (n : Int) := by
  obtain ⟨_, hn, _, hs, _, hns⟩ := hg
  intro h
  have h1 : s ∣ n := Int.natCast_dvd_natCast.mp h
  have h2 : s ∣ Nat.gcd n s := Nat.dvd_gcd h1 (Nat.dvd_refl s)
  rw [hns] at h2
  have := Nat.le_of_dvd (by omega) h2
  omega

/-- In the general case `m` does not divide `r`. -/
theorem not_dvd_r {m n r s : Nat} (hg : IsGenPair m n r s) : ¬ (m : Int) ∣ (r : Int) := by
  obtain ⟨hm, _, hr, _, hmr, _⟩ := hg
  intro h
  have h1 : m ∣ r := Int.natCast_dvd_natCast.mp h
  have h2 : m ∣ Nat.gcd m r := Nat.dvd_gcd (Nat.dvd_refl m) h1
  rw [hmr] at h2
  have := Nat.le_of_dvd (by omega) h2
  omega

namespace MaxCtx

variable {m n r s : Nat} {D : Cell → Prop} {ρ : Bool} {T : LabTiling m n r s D} {K : Nat}

/-- **Corners on a vertical side of the largest height.** If the vertical node at `(x, y)` has
height `K` and a horizontal edge of the tiling ends at `(x, y)`, then `λ(x, y)` is the element of
the node on the edge to its lower neighbor. -/
theorem corner_low (h : MaxCtx ρ T K) {x y : Int} (hK : htN ρ T.lam x y = K)
    (hE : TEdgeE D T.placed x y ∨ TEdgeE D T.placed (x - 1) y) : IsLow ρ false (T.lam (x, y)) := by
  have hle : height ρ (nodeOf true (T.lam (x, y))) ≤ K := by
    rcases hE with hE | hE
    · exact h.le_E x y hE
    · have h1 := h.le_E (x - 1) y hE
      have e := T.label.nodeE hE
      rw [show x - 1 + 1 = x by omega] at e
      unfold htE at h1
      rw [e]; exact h1
  rcases height_adj ρ false (T.lam (x, y)) with h' | h'
  · have h2 : height ρ (nodeOf true (T.lam (x, y))) = htN ρ T.lam x y + 1 := h'
    omega
  · exact h'

/-- **A vertical run of the largest height between two corners** has a length divisible by `s`,
and the label at its lower end is the element of the node on the edge to its lower neighbor. -/
theorem seg_low (h : MaxCtx ρ T K) {x y₀ : Int} {d : Nat}
    (hrun : ∀ y, y₀ ≤ y → y < y₀ + d → TEdgeN D T.placed x y) (hK : htN ρ T.lam x y₀ = K)
    (hb : TEdgeE D T.placed x y₀ ∨ TEdgeE D T.placed (x - 1) y₀)
    (ht : TEdgeE D T.placed x (y₀ + d) ∨ TEdgeE D T.placed (x - 1) (y₀ + d)) :
    (s : Int) ∣ d ∧ IsLow ρ false (T.lam (x, y₀)) := by
  have hs : 0 < s := by have := h.gen; unfold IsGenPair at this; omega
  have e := T.label.vrun hrun (y₀ + d) (by omega) (by omega)
  rw [show y₀ + (d : Int) - y₀ = d by omega] at e
  have hK' : htN ρ T.lam x (y₀ + d) = K := by
    unfold htN at hK ⊢
    rw [e, nodeOf_vz]
    exact hK
  have l1 := h.corner_low hK hb
  have l2 := h.corner_low hK' ht
  have e2 := isLow_unique (by rw [e, nodeOf_vz]) l1 l2
  rw [e] at e2
  exact ⟨FP.dvd_of_vz_eq hs e2.symm, l1⟩

/-- Membership of a tile given by its components. -/
theorem mem_of_eq {placed : List (Nat × Nat × Cell)} {w h : Nat} {a b : Int} {w' h' : Nat}
    {a' b' : Int} (hm : (w, h, (a, b)) ∈ placed) (e1 : w = w') (e2 : h = h') (e3 : a = a')
    (e4 : b = b') : (w', h', (a', b')) ∈ placed := by
  subst e1 e2 e3 e4; exact hm

/-- **A vertical edge of the largest height.** If a vertical edge of the tiling at `(x, y)` has
height `K`, then the tiles on both sides of it are copies of `T` with the same bottom `y₀`:
`T` at `(x, y₀)` and at `(x - r, y₀)`; and `λ(x, y₀)` is the element of the vertical node on the
edge to its lower neighbor. -/
theorem side (h : MaxCtx ρ T K) {x y : Int} (he : TEdgeN D T.placed x y)
    (hK : htN ρ T.lam x y = K) :
    ∃ y₀, y₀ ≤ y ∧ y < y₀ + s ∧ (r, s, (x, y₀)) ∈ T.placed ∧ (r, s, (x - r, y₀)) ∈ T.placed ∧
      IsLow ρ false (T.lam (x, y₀)) := by
  have hg := h.gen
  obtain ⟨hm, hn, hr, hs, hmr, hns⟩ := hg
  have hD1 : D (x, y) := by
    apply Classical.byContradiction; intro hn1
    have := h.ext_N x y (Or.inr ⟨hn1, he.1.resolve_left hn1⟩); omega
  have hD2 : D (x - 1, y) := by
    apply Classical.byContradiction; intro hn2
    have := h.ext_N x y (Or.inl ⟨hD1, hn2⟩); omega
  -- the tile to the east of the edge
  obtain ⟨⟨w₁, h₁, a₁, b₁⟩, ht₁, hc₁⟩ := T.cover hD1
  have hn₁ : ¬ Covers (w₁, h₁, a₁, b₁) (x - 1, y) := fun hc => he.2 ⟨_, ht₁, hc₁, hc⟩
  unfold Covers InRect at hc₁ hn₁
  dsimp only at hc₁ hn₁
  have ha₁ : a₁ = x := by omega
  have hc₁' := T.tile_cases ht₁
  dsimp only at hc₁'
  have hrun₁ : ∀ y', b₁ ≤ y' → y' < b₁ + h₁ → TEdgeN D T.placed x y' := by
    intro y' h1 h2
    have := tEdgeN_left T.tiling ht₁ (by dsimp only; omega) (y := y') h1 h2
    rw [← ha₁]; exact this
  have e₁ := T.label.vrun hrun₁ y (by omega) (by omega)
  have hK₁ : htN ρ T.lam x b₁ = K := by
    unfold htN at hK ⊢; rw [e₁, nodeOf_vz] at hK; exact hK
  have hb₁ : TEdgeE D T.placed x b₁ := by
    have := tEdgeE_bottom T.tiling ht₁ (by dsimp only; omega) (x := x) (by dsimp only; omega)
      (by dsimp only; omega)
    exact this
  have ht₁' : TEdgeE D T.placed x (b₁ + h₁) := by
    have := tEdgeE_top T.tiling ht₁ (by dsimp only; omega) (x := x) (by dsimp only; omega)
      (by dsimp only; omega)
    exact this
  obtain ⟨hd₁, hl₁⟩ := h.seg_low hrun₁ hK₁ (Or.inl hb₁) (Or.inl ht₁')
  have hT₁ : w₁ = r ∧ h₁ = s := by
    rcases hc₁' with ⟨_, e⟩ | e
    · rw [e] at hd₁; exact absurd hd₁ (not_dvd_n h.gen)
    · exact e
  -- the tile to the west of the edge
  obtain ⟨⟨w₂, h₂, a₂, b₂⟩, ht₂, hc₂⟩ := T.cover hD2
  have hn₂ : ¬ Covers (w₂, h₂, a₂, b₂) (x, y) := fun hc => he.2 ⟨_, ht₂, hc, hc₂⟩
  unfold Covers InRect at hc₂ hn₂
  dsimp only at hc₂ hn₂
  have ha₂ : a₂ + w₂ = x := by omega
  have hc₂' := T.tile_cases ht₂
  dsimp only at hc₂'
  have hrun₂ : ∀ y', b₂ ≤ y' → y' < b₂ + h₂ → TEdgeN D T.placed x y' := by
    intro y' h1 h2
    have := tEdgeN_right T.tiling ht₂ (by dsimp only; omega) (y := y') h1 h2
    dsimp only at this
    rw [← ha₂]; exact this
  have e₂ := T.label.vrun hrun₂ y (by omega) (by omega)
  have hK₂ : htN ρ T.lam x b₂ = K := by
    unfold htN at hK ⊢; rw [e₂, nodeOf_vz] at hK; exact hK
  have hb₂ : TEdgeE D T.placed (x - 1) b₂ := by
    have := tEdgeE_bottom T.tiling ht₂ (by dsimp only; omega) (x := x - 1) (by dsimp only; omega)
      (by dsimp only; omega)
    exact this
  have ht₂' : TEdgeE D T.placed (x - 1) (b₂ + h₂) := by
    have := tEdgeE_top T.tiling ht₂ (by dsimp only; omega) (x := x - 1) (by dsimp only; omega)
      (by dsimp only; omega)
    exact this
  obtain ⟨hd₂, hl₂⟩ := h.seg_low hrun₂ hK₂ (Or.inr hb₂) (Or.inr ht₂')
  have hT₂ : w₂ = r ∧ h₂ = s := by
    rcases hc₂' with ⟨_, e⟩ | e
    · rw [e] at hd₂; exact absurd hd₂ (not_dvd_n h.gen)
    · exact e
  -- the two tiles have the same bottom
  have hb : b₁ = b₂ := by
    have e3 := isLow_unique (by rw [← nodeOf_vz (T.lam (x, b₁)) (y - b₁), ← e₁, e₂, nodeOf_vz])
      hl₁ hl₂
    have e4 : (T.lam (x, b₁)).vz (y - b₁) = (T.lam (x, b₁)).vz (y - b₂) := by
      rw [← e₁, e₂, ← e3]
    have := (FP.vz_eq_vz_iff (by omega : 0 < s)).mp e4
    apply Classical.byContradiction
    intro hne
    exact not_dvd_of_abs_lt (d := y - b₂ - (y - b₁)) (by omega) (by omega) (by omega) this
  refine ⟨b₁, by omega, by omega, mem_of_eq ht₁ hT₁.1 hT₁.2 ha₁ rfl,
    mem_of_eq ht₂ hT₂.1 hT₂.2 (by omega) hb.symm, hl₁⟩

/-- **The block.** If a vertical edge of the tiling at `(x, y)` has height `K`, it is an inner
wall of a block at `(A, y₀)` with `y₀ ≤ y < y₀ + s` and `A < x < A + m r`, `x ≡ A (mod r)`; the
label `λ(A, y₀)` is the low element of its horizontal node, which has height `K - 1`. -/
theorem block_of_side (h : MaxCtx ρ T K) {x y : Int} (he : TEdgeN D T.placed x y)
    (hK : htN ρ T.lam x y = K) :
    ∃ A y₀, HasBlock m r s T.placed A y₀ ∧ IsLow ρ true (T.lam (A, y₀)) ∧
      height ρ (nodeOf true (T.lam (A, y₀))) + 1 = K ∧
      y₀ ≤ y ∧ y < y₀ + s ∧ A < x ∧ x < A + (m : Int) * r ∧ (r : Int) ∣ x - A := by
  obtain ⟨hm, hn, hr, hs, hmr, hns⟩ := h.gen
  obtain ⟨y₀, hy1, hy2, hT1, hT2, hlow⟩ := h.side he hK
  obtain ⟨g, hg⟩ : ∃ g, T.lam (x, y₀) = g := ⟨_, rfl⟩
  rw [hg] at hlow
  have msplit : ∀ a b : Nat, ((a + b : Nat) : Int) * r = (a : Int) * r + (b : Int) * r :=
    fun a b => by rw [Int.natCast_add, Int.add_mul]
  have e1 : ∀ k : Nat, ((k + 1 : Nat) : Int) * r = (k : Int) * r + r := fun k => by
    rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
  -- the vertical node at `(x, y₀)` has height `K`
  have hKg : height ρ (nodeOf false g) = K := by
    have e := T.label.vrun (x := x) (y₀ := y₀) (y₁ := y₀ + s) (fun y' h1 h2 => by
      have := tEdgeN_left T.tiling hT1 (by dsimp only; omega) (y := y') (by dsimp only; omega)
        (by dsimp only; omega)
      exact this) y hy1 (by omega)
    unfold htN at hK
    rw [e, nodeOf_vz, hg] at hK
    exact hK
  have hC : height ρ (nodeOf true g) + 1 = K := by
    unfold IsLow at hlow
    rw [← hKg]; exact hlow
  have hCpos : 0 < height ρ (nodeOf true g) := by have := h.two_le; omega
  obtain ⟨a, ha, hla⟩ := exists_isLow_hz (by omega : 0 < m) hCpos
  have hwall : ∀ e : Int, IsLow ρ true (g.hz e) ↔ (m : Int) ∣ e - a := by
    intro e
    have := isLow_hz_iff (by omega : 0 < m) hla (e - a)
    rw [FP.hz_add, show (a : Int) + (e - a) = e by omega] at this
    exact this
  have hKwall : ∀ e : Int, ¬ (m : Int) ∣ e - a → height ρ (nodeOf false (g.hz e)) = K := by
    intro e hne
    rcases height_adj ρ true (g.hz e) with h' | h'
    · have h2 : height ρ (nodeOf false (g.hz e)) = height ρ (nodeOf true (g.hz e)) + 1 := h'
      rw [h2, nodeOf_hz]; omega
    · exact absurd ((hwall e).mp h') hne
  obtain ⟨j₁, hj₁, hdj₁⟩ := exists_mul_mod hmr (by omega) ha
  have hj₁pos : 0 < j₁ := by
    apply Classical.byContradiction
    intro h0
    have e0 : j₁ = 0 := by omega
    rw [e0] at hdj₁
    have hl0 : IsLow ρ true (g.hz 0) := (hwall 0).mpr (by
      rw [show (0 : Int) - a = ((0 : Nat) : Int) * r - a by omega]; exact hdj₁)
    rw [FP.hz_zero] at hl0
    unfold IsLow at hl0
    have : height ρ (nodeOf false g) + 1 = height ρ (nodeOf true g) := hl0
    omega
  have hnl : ∀ j : Int, (j₁ : Int) - m < j → j < j₁ → ¬ (m : Int) ∣ j * r - a := by
    intro j h1 h2 hd
    have h3 : (m : Int) ∣ ((j₁ : Int) - j) * r := by
      rw [Int.sub_mul]
      have := Int.dvd_sub hdj₁ hd
      rwa [show (j₁ : Int) * r - a - (j * r - a) = (j₁ : Int) * r - j * r by omega] at this
    exact not_dvd_mul hmr (by omega) (by omega) h3
  -- the walk to the east
  have east : ∀ k : Nat, k < j₁ → (r, s, (x + (k : Int) * r, y₀)) ∈ T.placed ∧
      T.lam (x + (k : Int) * r, y₀) = g.hz ((k : Int) * r) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [show x + ((0 : Nat) : Int) * r = x by omega, show ((0 : Nat) : Int) * r = 0 by omega,
        FP.hz_zero]
      exact ⟨hT1, hg⟩
    | succ k ih =>
      intro hk
      obtain ⟨hTk, hlk⟩ := ih (by omega)
      rw [e1 k, ← Int.add_assoc]
      have hbot := T.label.hrun (y := y₀) (x₀ := x + k * r) (x₁ := x + k * r + r)
        (fun x' h1 h2 => tEdgeE_bottom T.tiling hTk (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; omega)) (x + k * r + r) (by omega) (by omega)
      rw [hlk, show x + (k : Int) * r + r - (x + k * r) = r by omega, FP.hz_add] at hbot
      have hedge : TEdgeN D T.placed (x + k * r + r) y₀ := by
        have := tEdgeN_right T.tiling hTk (by dsimp only; omega) (y := y₀) (by dsimp only; omega)
          (by dsimp only; omega)
        exact this
      have hK' : htN ρ T.lam (x + k * r + r) y₀ = K := by
        unfold htN
        rw [hbot]
        apply hKwall
        rw [← e1 k]
        exact hnl _ (by omega) (by omega)
      obtain ⟨y₀', _, hy2', hTa, hTb, _⟩ := h.side hedge hK'
      have e2 : y₀' = y₀ := by
        have := tiling_eq_of_covers T.tiling hTb hTk (c := (x + k * r, y₀))
          (by unfold Covers InRect; dsimp only; omega) (by unfold Covers InRect; dsimp only; omega)
        have := congrArg (fun t => t.2.2.2) this
        dsimp only at this; exact this
      rw [e2] at hTa
      exact ⟨hTa, hbot⟩
  -- the walk to the west
  have west : ∀ k : Nat, 1 ≤ k → k ≤ m - j₁ → (r, s, (x - (k : Int) * r, y₀)) ∈ T.placed ∧
      T.lam (x - (k : Int) * r, y₀) = g.hz (-((k : Int) * r)) := by
    intro k
    induction k with
    | zero => intro h0; omega
    | succ k ih =>
      intro _ hk
      rw [e1 k]
      by_cases hk0 : k = 0
      · subst hk0
        rw [show x - (((0 : Nat) : Int) * r + r) = x - r by omega,
          show -(((0 : Nat) : Int) * r + r) = -(r : Int) by omega]
        have hbot := T.label.hrun (y := y₀) (x₀ := x - r) (x₁ := x)
          (fun x' h1 h2 => tEdgeE_bottom T.tiling hT2 (by dsimp only; omega)
            (by dsimp only; omega) (by dsimp only; omega)) x (by omega) (by omega)
        rw [hg, show x - (x - (r : Int)) = r by omega] at hbot
        exact ⟨hT2, by rw [FP.eq_hz_neg hbot.symm]⟩
      · obtain ⟨hTk, hlk⟩ := ih (by omega) (by omega)
        have hedge : TEdgeN D T.placed (x - k * r) y₀ := by
          have := tEdgeN_left T.tiling hTk (by dsimp only; omega) (y := y₀)
            (by dsimp only; omega) (by dsimp only; omega)
          exact this
        have hK' : htN ρ T.lam (x - k * r) y₀ = K := by
          unfold htN
          rw [hlk]
          apply hKwall
          rw [show -((k : Int) * r) = (-(k : Int)) * r by rw [Int.neg_mul]]
          exact hnl _ (by omega) (by omega)
        obtain ⟨y₀', _, hy2', hTa, hTb, _⟩ := h.side hedge hK'
        have e2 : y₀' = y₀ := by
          have := tiling_eq_of_covers T.tiling hTa hTk (c := (x - k * r, y₀))
            (by unfold Covers InRect; dsimp only; omega)
            (by unfold Covers InRect; dsimp only; omega)
          have := congrArg (fun t => t.2.2.2) this
          dsimp only at this; exact this
        rw [e2] at hTb
        rw [show x - ((k : Int) * r + r) = x - k * r - r by omega]
        refine ⟨hTb, ?_⟩
        have hbot := T.label.hrun (y := y₀) (x₀ := x - k * r - r) (x₁ := x - k * r)
          (fun x' h1 h2 => tEdgeE_bottom T.tiling hTb (by dsimp only; omega)
            (by dsimp only; omega) (by dsimp only; omega)) (x - k * r) (by omega) (by omega)
        rw [hlk, show x - (k : Int) * r - (x - k * r - r) = r by omega] at hbot
        rw [FP.eq_hz_neg hbot.symm, FP.hz_add]
        congr 1
        omega
  -- the block
  have hsplit := msplit (m - j₁) j₁
  rw [show m - j₁ + j₁ = m by omega] at hsplit
  have hp1 : (0 : Int) < ((m - j₁ : Nat) : Int) * r := Int.mul_pos (by omega) (by omega)
  have hp2 : (0 : Int) < (j₁ : Int) * r := Int.mul_pos (by omega) (by omega)
  obtain ⟨hTA, hlA⟩ := west (m - j₁) (by omega) (Nat.le_refl _)
  refine ⟨x - ((m - j₁ : Nat) : Int) * r, y₀, ?_, ?_, ?_, hy1, hy2, by omega, by omega,
    ⟨(m - j₁ : Nat), by rw [Int.mul_comm]; omega⟩⟩
  · intro k hk
    by_cases hkw : k < m - j₁
    · have e := msplit (m - j₁ - k) k
      rw [show m - j₁ - k + k = m - j₁ by omega] at e
      have := (west (m - j₁ - k) (by omega) (by omega)).1
      rw [show x - ((m - j₁ - k : Nat) : Int) * r = x - ((m - j₁ : Nat) : Int) * r + k * r by
        omega] at this
      exact this
    · have e := msplit (k - (m - j₁)) (m - j₁)
      rw [show k - (m - j₁) + (m - j₁) = k by omega] at e
      have := (east (k - (m - j₁)) (by omega)).1
      rw [show x + ((k - (m - j₁) : Nat) : Int) * r = x - ((m - j₁ : Nat) : Int) * r + k * r by
        omega] at this
      exact this
  · rw [hlA]
    apply (hwall _).mpr
    have := Int.dvd_sub hdj₁ (Int.dvd_mul_right (m : Int) (r : Int))
    rwa [show (j₁ : Int) * r - a - (m : Int) * r = -(((m - j₁ : Nat) : Int) * r) - a by
      rw [show (m : Int) * r = ((m - j₁ : Nat) : Int) * r + (j₁ : Int) * r from hsplit]; omega]
      at this
  · rw [hlA, nodeOf_hz]; exact hC

end MaxCtx

/-! ### Labels of a block -/

namespace LabTiling

variable {m n r s : Nat} {D : Cell → Prop} (T : LabTiling m n r s D)

/-- Every column of a block lies in one of its tiles. -/
theorem block_index (hr : 0 < r) {A x : Int} (h1 : A ≤ x) (h2 : x < A + (m : Int) * r) :
    ∃ k : Nat, k < m ∧ A + (k : Int) * r ≤ x ∧ x < A + (k : Int) * r + r := by
  obtain ⟨k, hk, h3, h4⟩ := exists_div r hr m (x - A) (by omega) (by rw [Int.mul_comm]; omega)
  exact ⟨k, hk, by rw [Int.mul_comm]; omega, by rw [Int.mul_comm]; omega⟩

/-- The labels on the bottom of a block. -/
theorem block_bottom (hr : 0 < r) (hs : 0 < s) {A y₀ : Int} (hB : HasBlock m r s T.placed A y₀) :
    ∀ x, A ≤ x → x ≤ A + (m : Int) * r → T.lam (x, y₀) = (T.lam (A, y₀)).hz (x - A) :=
  T.label.hrun (fun x' h1 h2 => by
    obtain ⟨k, hk, h3, h4⟩ := block_index (m := m) hr h1 h2
    exact tEdgeE_bottom T.tiling (hB k hk) (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega))

/-- The labels on the top of a block are those on its bottom. -/
theorem block_top (hm : 0 < m) (hr : 0 < r) (hs : 0 < s) {A y₀ : Int}
    (hB : HasBlock m r s T.placed A y₀) :
    ∀ x, A ≤ x → x ≤ A + (m : Int) * r → T.lam (x, y₀ + s) = (T.lam (A, y₀)).hz (x - A) := by
  have h0 := hB 0 hm
  rw [show A + ((0 : Nat) : Int) * r = A by omega] at h0
  have hl := T.label.vrun (x := A) (y₀ := y₀) (y₁ := y₀ + s) (fun y' h1 h2 => by
    have := tEdgeN_left T.tiling h0 (by dsimp only; omega) (y := y') (by dsimp only; omega)
      (by dsimp only; omega)
    exact this) (y₀ + s) (by omega) (by omega)
  rw [show y₀ + (s : Int) - y₀ = s by omega, FP.vz_self] at hl
  intro x h1 h2
  rw [← hl]
  exact T.label.hrun (fun x' h1 h2 => by
    obtain ⟨k, hk, h3, h4⟩ := block_index (m := m) hr h1 h2
    exact tEdgeE_top T.tiling (hB k hk) (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega)) x h1 h2

/-- The labels on the left side of a block. -/
theorem block_left (hm : 0 < m) (hr : 0 < r) {A y₀ : Int} (hB : HasBlock m r s T.placed A y₀) :
    ∀ y, y₀ ≤ y → y ≤ y₀ + s → T.lam (A, y) = (T.lam (A, y₀)).vz (y - y₀) := by
  have h0 := hB 0 hm
  rw [show A + ((0 : Nat) : Int) * r = A by omega] at h0
  exact T.label.vrun (fun y' h1 h2 => by
    have := tEdgeN_left T.tiling h0 (by dsimp only; omega) (y := y') (by dsimp only; omega)
      (by dsimp only; omega)
    exact this)

/-- The labels on the right side of a block: those on its left side, because `H^(m r) = 1`. -/
theorem block_right (hm : 0 < m) (hr : 0 < r) (hs : 0 < s) {A y₀ : Int}
    (hB : HasBlock m r s T.placed A y₀) :
    ∀ y, y₀ ≤ y → y ≤ y₀ + s → T.lam (A + (m : Int) * r, y) = (T.lam (A, y₀)).vz (y - y₀) := by
  have hl := hB (m - 1) (by omega)
  have e : A + ((m - 1 : Nat) : Int) * r + r = A + (m : Int) * r := by
    have := Int.natCast_add (m - 1) 1
    rw [show m - 1 + 1 = m by omega] at this
    rw [this, Int.add_mul, Int.natCast_one, Int.one_mul]; omega
  have hb := T.block_bottom hr hs hB (A + (m : Int) * r) (by
    have : (0 : Int) ≤ (m : Int) * r := Int.mul_nonneg (by omega) (by omega); omega) (by omega)
  rw [show A + (m : Int) * r - A = (m : Int) * r by omega,
    FP.hz_of_dvd _ (Int.dvd_mul_right (m : Int) (r : Int))] at hb
  intro y h1 h2
  rw [← hb]
  refine T.label.vrun (fun y' h1 h2 => ?_) y h1 h2
  have := tEdgeN_right T.tiling hl (by dsimp only; omega) (y := y') (by dsimp only; omega)
    (by dsimp only; omega)
  dsimp only at this
  rw [e] at this
  exact this

end LabTiling

end Tiling.Rect2
