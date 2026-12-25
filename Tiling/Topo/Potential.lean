module

public import Tiling.Topo.Tree
import Lean.Elab.Tactic.Omega

/-!
# Potentials on regions

Let every side of every cell of a region carry an element of a group, read from west to east
on horizontal edges and from north to south on vertical edges, such that around every cell the
two ways from the north-west corner to the south-east corner give the same product (the
labeling is *flat*). Then the labels are the differences of a function on the corners of the
cells, a *potential*: its value at the east or south end of an edge is its value at the west
or north end times the label of the edge (`exists_potential`). A potential is unique up to
multiplication by a constant from the left (`potential_unique`).

* `Group G`: a multiplication, a unit and an inverse on `G` with the group laws.
* `Flat Γ h v c`, `Respects Γ h v lam c`: the condition at a cell on the labels (`h p` on the
  edge from `p` to the east, `v p` on the edge from `p` to the south) and on a potential.
* `exists_potential`: flat labelings of a region have potentials.
* `exists_potential_of_edges`: the same for labels on directed edges that are inverse to each
  other for the two directions, with product `1` around every cell.
* `exists_int_potential`: the integer-valued case, for the additive group of the integers.

The proof follows a tree order of the rows. On the corners of a single row a potential is
defined by products along its upper line and its lower line, and flatness shows that the
vertical edges are respected. A new row has common corners only with its parent; these corners
are joined by common edges, so the two potentials differ there by a constant, which is
multiplied to the potential of the new row.
-/

@[expose] public section

namespace Tiling.Topo

open Tiling

/-- A group: a multiplication, a unit and an inverse that satisfy the group laws. -/
structure Group (G : Type) where
  /-- The multiplication. -/
  mul : G → G → G
  /-- The unit. -/
  one : G
  /-- The inverse. -/
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

namespace Group

variable {G : Type} (Γ : Group G)

/-- Multiplying by an element and then by its inverse from the right changes nothing. -/
theorem mul_inv_cancel_right (a b : G) : Γ.mul (Γ.mul a b) (Γ.inv b) = a := by
  rw [Γ.mul_assoc, Γ.mul_inv, Γ.mul_one]

/-- Multiplying by the inverse of an element and then by the element from the right changes
nothing. -/
theorem inv_mul_cancel_right (a b : G) : Γ.mul (Γ.mul a (Γ.inv b)) b = a := by
  rw [Γ.mul_assoc, Γ.inv_mul, Γ.mul_one]

/-- Cancellation of a factor on the right. -/
theorem mul_right_cancel {a b c : G} (h : Γ.mul a c = Γ.mul b c) : a = b := by
  have e := congrArg (fun x => Γ.mul x (Γ.inv c)) h
  rw [Γ.mul_inv_cancel_right, Γ.mul_inv_cancel_right] at e
  exact e

end Group

/-- The additive group of the integers. -/
def intGroup : Group Int where
  mul a b := a + b
  one := 0
  inv a := -a
  mul_assoc := by intros; omega
  one_mul := by intros; omega
  mul_one := by intros; omega
  inv_mul := by intros; omega
  mul_inv := by intros; omega

section potential

variable {G : Type} (Γ : Group G) (h v : Point → G)

/-- The labeling is flat at the cell `c`: the product of the labels of the north side and the
east side equals the product of the labels of the west side and the south side. Here `h p` is
the label of the horizontal edge from the point `p` to `p + (1, 0)` and `v p` is the label of
the vertical edge from `p` to `p + (0, 1)`. -/
def Flat (c : Cell) : Prop :=
  Γ.mul (h c) (v (c.1 + 1, c.2)) = Γ.mul (v c) (h (c.1, c.2 + 1))

/-- The function `lam` on the points respects the labels of the four sides of the cell `c`:
along the north, west, south and east side, the value at the east or south end is the value at
the west or north end times the label. -/
def Respects (lam : Point → G) (c : Cell) : Prop :=
  lam (c.1 + 1, c.2) = Γ.mul (lam c) (h c) ∧
  lam (c.1, c.2 + 1) = Γ.mul (lam c) (v c) ∧
  lam (c.1 + 1, c.2 + 1) = Γ.mul (lam (c.1, c.2 + 1)) (h (c.1, c.2 + 1)) ∧
  lam (c.1 + 1, c.2 + 1) = Γ.mul (lam (c.1 + 1, c.2)) (v (c.1 + 1, c.2))

variable {Γ h v}

/-- The horizontal sides of a cell, in one statement. -/
theorem Respects.horiz {lam : Point → G} {c : Cell} (hc : Respects Γ h v lam c) {Y : Int}
    (hY : Y = c.2 ∨ Y = c.2 + 1) : lam (c.1 + 1, Y) = Γ.mul (lam (c.1, Y)) (h (c.1, Y)) := by
  rcases hY with rfl | rfl
  · exact hc.1
  · exact hc.2.2.1

/-- Multiplying a potential by a constant from the left gives a potential. -/
theorem Respects.left_mul {lam : Point → G} {c : Cell} (hc : Respects Γ h v lam c) (g : G) :
    Respects Γ h v (fun p => Γ.mul g (lam p)) c := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Γ.mul g (lam (c.1 + 1, c.2)) = Γ.mul (Γ.mul g (lam c)) (h c)
    rw [h1, Γ.mul_assoc]
  · show Γ.mul g (lam (c.1, c.2 + 1)) = Γ.mul (Γ.mul g (lam c)) (v c)
    rw [h2, Γ.mul_assoc]
  · show Γ.mul g (lam (c.1 + 1, c.2 + 1)) =
      Γ.mul (Γ.mul g (lam (c.1, c.2 + 1))) (h (c.1, c.2 + 1))
    rw [h3, Γ.mul_assoc]
  · show Γ.mul g (lam (c.1 + 1, c.2 + 1)) =
      Γ.mul (Γ.mul g (lam (c.1 + 1, c.2))) (v (c.1 + 1, c.2))
    rw [h4, Γ.mul_assoc]

/-- The condition at a cell depends only on the values at the four corners of the cell. -/
theorem Respects.congr {lam lam' : Point → G} {c : Cell} (hc : Respects Γ h v lam c)
    (heq : ∀ p, IsCorner p c → lam' p = lam p) : Respects Γ h v lam' c := by
  have e1 := heq c ⟨Or.inl rfl, Or.inl rfl⟩
  have e2 := heq (c.1 + 1, c.2) ⟨Or.inr rfl, Or.inl rfl⟩
  have e3 := heq (c.1, c.2 + 1) ⟨Or.inl rfl, Or.inr rfl⟩
  have e4 := heq (c.1 + 1, c.2 + 1) ⟨Or.inr rfl, Or.inr rfl⟩
  unfold Respects
  rw [e1, e2, e3, e4]
  exact hc

variable (Γ h v)

/-! ## The potential of a single row -/

/-- The product of the labels of the `k` consecutive horizontal edges that start at the point
`(x, y)` and lead to the east. -/
def hprod (y x : Int) : Nat → G
  | 0 => Γ.one
  | k + 1 => Γ.mul (hprod y x k) (h (x + k, y))

/-- Flatness of the cells `(x, y), …, (x + k - 1, y)` relates the products along their upper
and their lower sides. -/
theorem hprod_vert (y x : Int) (k : Nat) (hflat : ∀ j : Nat, j < k → Flat Γ h v (x + j, y)) :
    Γ.mul (v (x, y)) (hprod Γ h (y + 1) x k) = Γ.mul (hprod Γ h y x k) (v (x + k, y)) := by
  induction k with
  | zero =>
    have e : x + ((0 : Nat) : Int) = x := by omega
    show Γ.mul (v (x, y)) Γ.one = Γ.mul Γ.one (v (x + ((0 : Nat) : Int), y))
    rw [Γ.mul_one, Γ.one_mul, e]
  | succ k ih =>
    have ih' := ih (fun j hj => hflat j (by omega))
    have hf := hflat k (by omega)
    unfold Flat at hf
    dsimp only at hf
    have e : x + ((k + 1 : Nat) : Int) = x + k + 1 := by omega
    show Γ.mul (v (x, y)) (Γ.mul (hprod Γ h (y + 1) x k) (h (x + k, y + 1))) =
      Γ.mul (Γ.mul (hprod Γ h y x k) (h (x + k, y))) (v (x + ((k + 1 : Nat) : Int), y))
    rw [← Γ.mul_assoc, ih', Γ.mul_assoc, ← hf, ← Γ.mul_assoc, e]

/-- The potential of a single run `r`: on the upper line the product of the labels from the
first corner, on the lower line the label of the first vertical edge times the product of the
labels along the lower line. -/
def rowPot (r : Row) (p : Point) : G :=
  if p.2 = r.y then hprod Γ h r.y r.x0 (p.1 - r.x0).toNat
  else Γ.mul (v (r.x0, r.y)) (hprod Γ h (r.y + 1) r.x0 (p.1 - r.x0).toNat)

/-- The potential of a run on its upper line. -/
theorem rowPot_top (r : Row) (x : Int) :
    rowPot Γ h v r (x, r.y) = hprod Γ h r.y r.x0 (x - r.x0).toNat := ite_eq_left rfl

/-- The potential of a run on its lower line. -/
theorem rowPot_bot (r : Row) (x : Int) :
    rowPot Γ h v r (x, r.y + 1) =
      Γ.mul (v (r.x0, r.y)) (hprod Γ h (r.y + 1) r.x0 (x - r.x0).toNat) :=
  ite_eq_right (by dsimp only; omega)

/-- The potential of a run respects the labels of the sides of its cells if the labeling is
flat at these cells. -/
theorem rowPot_respects (r : Row) (hflat : ∀ c, r.Mem c → Flat Γ h v c) {c : Cell}
    (hc : r.Mem c) : Respects Γ h v (rowPot Γ h v r) c := by
  obtain ⟨cx, cy⟩ := c
  obtain ⟨h1, h2, h3⟩ := hc
  dsimp only at h1 h2 h3
  obtain ⟨k, hk⟩ : ∃ k : Nat, cx = r.x0 + k := ⟨(cx - r.x0).toNat, by omega⟩
  have e0 : (r.x0 + (k : Int) - r.x0).toNat = k := by omega
  have e1 : (r.x0 + (k : Int) + 1 - r.x0).toNat = k + 1 := by omega
  have hvert : ∀ j : Nat, j ≤ k + 1 → Γ.mul (v (r.x0, r.y)) (hprod Γ h (r.y + 1) r.x0 j) =
      Γ.mul (hprod Γ h r.y r.x0 j) (v (r.x0 + j, r.y)) :=
    fun j hj => hprod_vert Γ h v r.y r.x0 j
      (fun i hi => hflat _ ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩)
  unfold Respects
  dsimp only
  rw [h1, hk, rowPot_top, rowPot_top, rowPot_bot, rowPot_bot, e0, e1]
  refine ⟨rfl, hvert k (by omega), ?_, ?_⟩
  · show Γ.mul _ (Γ.mul _ _) = _
    rw [Γ.mul_assoc]
  · have := hvert (k + 1) (by omega)
    have e : r.x0 + ((k + 1 : Nat) : Int) = r.x0 + k + 1 := by omega
    rw [e] at this
    exact this

/-! ## Potentials along a tree order -/

instance (r : Row) (q : Point) : Decidable (r.Corner q) := by
  unfold Row.Corner; exact inferInstance

/-- The corners of a cell of a run are corners of the run. -/
theorem Row.corner_of_mem {r : Row} {c : Cell} {q : Point} (hc : r.Mem c) (hq : IsCorner q c) :
    r.Corner q := by
  unfold Row.Mem at hc
  unfold IsCorner at hq
  unfold Row.Corner
  omega

/-- A flat labeling of a region has a potential on the rows of every tree order. -/
theorem TreeOrder.exists_potential {R : Cell → Prop} (hR : IsRegion R)
    (hflat : ∀ c, R c → Flat Γ h v c) {l : List Row} (ht : TreeOrder l) (hnd : l.Nodup)
    (hrows : ∀ r, r ∈ l → IsRowOf R r) :
    ∃ lam : Point → G, ∀ r, r ∈ l → ∀ c, r.Mem c → Respects Γ h v lam c := by
  induction ht with
  | single r =>
    have hr := hrows r (List.mem_singleton.mpr rfl)
    refine ⟨rowPot Γ h v r, fun s hs c hc => ?_⟩
    rw [List.mem_singleton] at hs
    rw [hs] at hc
    exact rowPot_respects Γ h v r (fun d hd => hflat d (hr.mem hd)) hc
  | @snoc l r p ht hp hov huniq ih =>
    have hnd' := List.nodup_append.mp hnd
    have hrows' : ∀ s, s ∈ l → IsRowOf R s := fun s hs => hrows s (List.mem_append_left _ hs)
    have hr : IsRowOf R r := hrows r (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have hrl : r ∉ l := fun hrl => hnd'.2.2 r hrl r (List.mem_singleton.mpr rfl) rfl
    obtain ⟨lam, hlam⟩ := ih hnd'.1 hrows'
    have hμ : ∀ c, r.Mem c → Respects Γ h v (rowPot Γ h v r) c :=
      fun c hc => rowPot_respects Γ h v r (fun d hd => hflat d (hr.mem hd)) hc
    have hpR := hrows' p hp
    have hr0 := hr.1
    have hp0 := hpR.1
    obtain ⟨hy, hx1, hx2⟩ := hov
    -- the constant by which the two potentials differ on the common corners
    obtain ⟨g, hg⟩ : ∃ g, g = Γ.mul (lam (max r.x0 p.x0, max r.y p.y))
        (Γ.inv (rowPot Γ h v r (max r.x0 p.x0, max r.y p.y))) := ⟨_, rfl⟩
    have hconst : ∀ k : Nat, max r.x0 p.x0 + k ≤ min r.x1 p.x1 + 1 →
        Γ.mul g (rowPot Γ h v r (max r.x0 p.x0 + k, max r.y p.y)) =
          lam (max r.x0 p.x0 + k, max r.y p.y) := by
      intro k
      induction k with
      | zero =>
        intro _
        have e : max r.x0 p.x0 + ((0 : Nat) : Int) = max r.x0 p.x0 := by omega
        rw [e, hg]
        exact Γ.inv_mul_cancel_right _ _
      | succ k ihk =>
        intro hk
        have ihk' := ihk (by omega)
        have e : max r.x0 p.x0 + ((k + 1 : Nat) : Int) = max r.x0 p.x0 + k + 1 := by omega
        have h1 := (hμ (max r.x0 p.x0 + k, r.y)
          ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩).horiz (Y := max r.y p.y)
          (by dsimp only; omega)
        have h2 := (hlam p hp (max r.x0 p.x0 + k, p.y)
          ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩).horiz (Y := max r.y p.y)
          (by dsimp only; omega)
        dsimp only at h1 h2
        rw [e, h1, ← Γ.mul_assoc, ihk', h2]
    refine ⟨fun q => if r.Corner q then Γ.mul g (rowPot Γ h v r q) else lam q, ?_⟩
    intro s hs c hc
    rcases List.mem_append.mp hs with hs | hs
    · -- an earlier row: the values at its corners do not change
      apply (hlam s hs c hc).congr
      intro q hq
      have hsq : s.Corner q := Row.corner_of_mem hc hq
      by_cases hrq : r.Corner q
      · rw [ite_eq_left hrq]
        have hne : r ≠ s := fun e => hrl (e ▸ hs)
        have hovs := region_overlap_of_corner hR hr (hrows' s hs) hne hrq hsq
        rw [huniq s hs hovs] at hsq
        obtain ⟨qx, qy⟩ := q
        unfold Row.Corner at hrq hsq
        dsimp only at hrq hsq
        have hqy : qy = max r.y p.y := by omega
        obtain ⟨k, hk⟩ : ∃ k : Nat, qx = max r.x0 p.x0 + k :=
          ⟨(qx - max r.x0 p.x0).toNat, by omega⟩
        rw [hqy, hk]
        exact hconst k (by omega)
      · rw [ite_eq_right hrq]
    · -- the new row
      rw [List.mem_singleton] at hs
      rw [hs] at hc
      apply ((hμ c hc).left_mul g).congr
      intro q hq
      rw [ite_eq_left (Row.corner_of_mem hc hq)]

/-- **Potentials.** Let every side of every cell of a region `R` carry an element of a group
(`h p` on the edge from the point `p` to the east, `v p` on the edge from `p` to the south)
such that the labeling is flat at every cell of `R`. Then there is a function `lam` on the
points that respects the labels of the sides of every cell of `R`. -/
theorem exists_potential {R : Cell → Prop} (hR : IsRegion R) (hflat : ∀ c, R c → Flat Γ h v c) :
    ∃ lam : Point → G, ∀ c, R c → Respects Γ h v lam c := by
  obtain ⟨rows, hrows⟩ := exists_rowOrder' hR
  obtain ⟨lam, hlam⟩ := TreeOrder.exists_potential Γ h v hR hflat hrows.2.2 hrows.1
    (fun r hr => (hrows.2.1 r).mp hr)
  refine ⟨lam, fun c hc => ?_⟩
  obtain ⟨r, hr, hcr⟩ := (hrows.cover_iff hR.2.1 c).mpr hc
  exact hlam r hr c hcr

/-- **Potentials are unique up to a constant.** Two functions that respect the labels of the
sides of all cells of a connected set differ on the corners of these cells by the
multiplication with a constant from the left. -/
theorem potential_unique {R : Cell → Prop} (hconn : Connected R) {lam lam' : Point → G}
    (hl : ∀ c, R c → Respects Γ h v lam c) (hl' : ∀ c, R c → Respects Γ h v lam' c) :
    ∃ g, ∀ c, R c → ∀ p, IsCorner p c → lam' p = Γ.mul g (lam p) := by
  by_cases hne : ∃ c₀, R c₀
  · obtain ⟨c₀, hc₀⟩ := hne
    refine ⟨Γ.mul (lam' c₀) (Γ.inv (lam c₀)), ?_⟩
    obtain ⟨g, hg⟩ : ∃ g, g = Γ.mul (lam' c₀) (Γ.inv (lam c₀)) := ⟨_, rfl⟩
    rw [← hg]
    -- the relation at one corner of a cell gives it at the north-west corner, and from there
    -- at all four corners
    have hnw : ∀ c, R c → ∀ p, IsCorner p c → lam' p = Γ.mul g (lam p) →
        lam' c = Γ.mul g (lam c) := by
      intro c hc p hp hrel
      obtain ⟨a1, a2, a3, a4⟩ := hl c hc
      obtain ⟨b1, b2, b3, b4⟩ := hl' c hc
      obtain ⟨px, py⟩ := p
      obtain ⟨cx, cy⟩ := c
      unfold IsCorner at hp
      dsimp only at hp a1 a2 a3 a4 b1 b2 b3 b4
      have hsw : lam' (cx, cy + 1) = Γ.mul g (lam (cx, cy + 1)) → lam' (cx, cy) =
          Γ.mul g (lam (cx, cy)) := by
        intro hrel'
        rw [a2, b2, ← Γ.mul_assoc] at hrel'
        exact Γ.mul_right_cancel hrel'
      rcases hp with ⟨h1 | h1, h2 | h2⟩ <;> subst h1 <;> subst h2
      · exact hrel
      · exact hsw hrel
      · rw [a1, b1, ← Γ.mul_assoc] at hrel
        exact Γ.mul_right_cancel hrel
      · apply hsw
        rw [a3, b3, ← Γ.mul_assoc] at hrel
        exact Γ.mul_right_cancel hrel
    have hall : ∀ c, R c → lam' c = Γ.mul g (lam c) →
        ∀ p, IsCorner p c → lam' p = Γ.mul g (lam p) := by
      intro c hc hrel p hp
      obtain ⟨a1, a2, a3, a4⟩ := hl c hc
      obtain ⟨b1, b2, b3, b4⟩ := hl' c hc
      obtain ⟨px, py⟩ := p
      obtain ⟨cx, cy⟩ := c
      unfold IsCorner at hp
      dsimp only at hp a1 a2 a3 a4 b1 b2 b3 b4
      rcases hp with ⟨h1 | h1, h2 | h2⟩ <;> subst h1 <;> subst h2
      · exact hrel
      · rw [a2, b2, hrel, Γ.mul_assoc]
      · rw [a1, b1, hrel, Γ.mul_assoc]
      · rw [a3, b3, b2, a2, hrel, Γ.mul_assoc, Γ.mul_assoc, Γ.mul_assoc]
    -- adjacent cells have a common corner
    have hstep : ∀ c d, R c → R d → Adjacent c d → lam' c = Γ.mul g (lam c) →
        lam' d = Γ.mul g (lam d) := by
      intro c d hc hd hadj hrel
      have hcor := hall c hc hrel
      obtain ⟨cx, cy⟩ := c
      obtain ⟨dx, dy⟩ := d
      unfold Adjacent at hadj
      dsimp only at hadj
      rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · -- `d` south of `c`: its north-west corner is a corner of `c`
        exact hcor (dx, dy) (by unfold IsCorner; dsimp only; omega)
      · -- `d` north of `c`: the north-west corner of `c` is a corner of `d`
        exact hnw (dx, dy) hd (cx, cy) (by unfold IsCorner; dsimp only; omega) hrel
      · exact hcor (dx, dy) (by unfold IsCorner; dsimp only; omega)
      · exact hnw (dx, dy) hd (cx, cy) (by unfold IsCorner; dsimp only; omega) hrel
    have hbase : lam' c₀ = Γ.mul g (lam c₀) := by
      rw [hg]
      exact (Γ.inv_mul_cancel_right _ _).symm
    have hcells : ∀ c, Joined R c₀ c → lam' c = Γ.mul g (lam c) := by
      intro c hj
      induction hj with
      | refl => exact hbase
      | @step d e path adj mem ih => exact hstep d e (path.mem hc₀) mem adj ih
    exact fun c hc => hall c hc (hcells c (hconn c₀ c hc₀ hc))
  · exact ⟨Γ.one, fun c hc => absurd ⟨c, hc⟩ hne⟩

end potential

/-! ## Labels on directed edges -/

/-- The unit edge from the point `p` to the point `q` is a side of the cell `c`, in one of its
two directions. -/
def IsSide (c : Cell) (p q : Point) : Prop :=
  IsCorner p c ∧ IsCorner q c ∧ Adjacent p q

/-- **Potentials for labels on directed edges.** Let every directed unit edge that is a side
of a cell of a region `R` carry an element `ω p q` of a group such that the two directions of
an edge carry inverse elements and the product around every cell of `R` is the unit. Then
there is a function `lam` on the points with `lam q = lam p * ω p q` for every such edge. -/
theorem exists_potential_of_edges {G : Type} (Γ : Group G) {R : Cell → Prop} (hR : IsRegion R)
    (ω : Point → Point → G)
    (hinv : ∀ c, R c → ∀ p q, IsSide c p q → ω q p = Γ.inv (ω p q))
    (hcell : ∀ c, R c → Γ.mul (Γ.mul (Γ.mul (ω c (c.1 + 1, c.2))
      (ω (c.1 + 1, c.2) (c.1 + 1, c.2 + 1))) (ω (c.1 + 1, c.2 + 1) (c.1, c.2 + 1)))
      (ω (c.1, c.2 + 1) c) = Γ.one) :
    ∃ lam : Point → G, ∀ c, R c → ∀ p q, IsSide c p q → lam q = Γ.mul (lam p) (ω p q) := by
  have hflat : ∀ c, R c → Flat Γ (fun p => ω p (p.1 + 1, p.2)) (fun p => ω p (p.1, p.2 + 1)) c := by
    intro c hc
    have h1 := hcell c hc
    have i1 := hinv c hc (c.1, c.2 + 1) (c.1 + 1, c.2 + 1)
      ⟨⟨Or.inl rfl, Or.inr rfl⟩, ⟨Or.inr rfl, Or.inr rfl⟩, by unfold Adjacent; dsimp only; omega⟩
    have i2 := hinv c hc c (c.1, c.2 + 1)
      ⟨⟨Or.inl rfl, Or.inl rfl⟩, ⟨Or.inl rfl, Or.inr rfl⟩, by unfold Adjacent; dsimp only; omega⟩
    rw [i1, i2] at h1
    unfold Flat
    dsimp only
    have h2 := congrArg (fun x => Γ.mul (Γ.mul x (ω c (c.1, c.2 + 1)))
      (ω (c.1, c.2 + 1) (c.1 + 1, c.2 + 1))) h1
    rw [Γ.inv_mul_cancel_right, Γ.inv_mul_cancel_right, Γ.one_mul] at h2
    exact h2
  obtain ⟨lam, hlam⟩ := exists_potential Γ _ _ hR hflat
  refine ⟨lam, fun c hc p q hside => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hlam c hc
  dsimp only at a1 a2 a3 a4
  -- the reversed edges
  have hrev : ∀ p q, IsSide c p q → lam q = Γ.mul (lam p) (ω p q) →
      lam p = Γ.mul (lam q) (ω q p) := by
    intro p q hs hpq
    rw [hinv c hc p q hs, hpq, Γ.mul_inv_cancel_right]
  have s1 : IsSide c c (c.1 + 1, c.2) :=
    ⟨⟨Or.inl rfl, Or.inl rfl⟩, ⟨Or.inr rfl, Or.inl rfl⟩, by unfold Adjacent; dsimp only; omega⟩
  have s2 : IsSide c c (c.1, c.2 + 1) :=
    ⟨⟨Or.inl rfl, Or.inl rfl⟩, ⟨Or.inl rfl, Or.inr rfl⟩, by unfold Adjacent; dsimp only; omega⟩
  have s3 : IsSide c (c.1, c.2 + 1) (c.1 + 1, c.2 + 1) :=
    ⟨⟨Or.inl rfl, Or.inr rfl⟩, ⟨Or.inr rfl, Or.inr rfl⟩, by unfold Adjacent; dsimp only; omega⟩
  have s4 : IsSide c (c.1 + 1, c.2) (c.1 + 1, c.2 + 1) :=
    ⟨⟨Or.inr rfl, Or.inl rfl⟩, ⟨Or.inr rfl, Or.inr rfl⟩, by unfold Adjacent; dsimp only; omega⟩
  have b1 := hrev _ _ s1 a1
  have b2 := hrev _ _ s2 a2
  have b3 := hrev _ _ s3 a3
  have b4 := hrev _ _ s4 a4
  obtain ⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩, hadj⟩ := hside
  obtain ⟨px, py⟩ := p
  obtain ⟨qx, qy⟩ := q
  obtain ⟨cx, cy⟩ := c
  unfold Adjacent at hadj
  dsimp only at hp1 hp2 hq1 hq2 hadj a1 a2 a3 a4 b1 b2 b3 b4
  rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl <;> rcases hq1 with rfl | rfl <;>
    rcases hq2 with rfl | rfl <;> first
    | exact a1 | exact a2 | exact a3 | exact a4 | exact b1 | exact b2 | exact b3 | exact b4
    | (exfalso; omega)

/-- **Integer potentials.** Let every side of every cell of a region `R` carry an integer
(`h p` on the edge from the point `p` to the east, `v p` on the edge from `p` to the south)
such that for the four sides of every cell the sum of the north and the east side equals the
sum of the west and the south side. Then there is an integer function `H` on the points that
increases by the given number from the west end to the east end of every horizontal side and
from the north end to the south end of every vertical side of a cell of `R`. -/
theorem exists_int_potential {R : Cell → Prop} (hR : IsRegion R) (h v : Point → Int)
    (hflat : ∀ c, R c → h c + v (c.1 + 1, c.2) = v c + h (c.1, c.2 + 1)) :
    ∃ H : Point → Int, ∀ c, R c →
      H (c.1 + 1, c.2) = H c + h c ∧ H (c.1, c.2 + 1) = H c + v c ∧
      H (c.1 + 1, c.2 + 1) = H (c.1, c.2 + 1) + h (c.1, c.2 + 1) ∧
      H (c.1 + 1, c.2 + 1) = H (c.1 + 1, c.2) + v (c.1 + 1, c.2) :=
  exists_potential intGroup h v hR hflat

end Tiling.Topo
