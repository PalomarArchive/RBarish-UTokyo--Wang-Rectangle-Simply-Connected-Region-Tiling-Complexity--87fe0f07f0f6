module

public import Tiling.Rect2.MachGPath
import Lean.Elab.Tactic.Omega

/-!
# One copy of the search

The search of a round runs for one pair of virtual tiles `mm × nn` and `rr × ss` in eight windows
from the window `kb` on (`copyW`): the runs, the low element, the failed tests of the first
labels, the bad left ends, the reachable left ends, the found lower edges, the chosen path and
the removed virtual cells. Every window is its rule applied to the relations of the windows it
reads; the relations are `RuT`, `LoT`, `G1T`, `BadT`, `ReT`, `DoT`, `PaT` and `RemT`, in terms of
the relations `FR` read from the first ten windows. `copy_exact` proves that the last window of a
copy is `RemT`.
-/

@[expose] public section

namespace Tiling.Rect2

open Tiling Tiling.Poly Complexity Complexity.StackTableauEmitter

/-- The relations of the first ten windows that a copy of the search reads: the lengths of the
first and second labels (`r2`, `r5`), the window of the frame (`r6`), the comparisons of prefixes
(`r7`, `r8`) and the constants (`r9`). -/
structure FR where
  /-- The window `2`. -/
  r2 : Rel4
  /-- The window `5`. -/
  r5 : Rel4
  /-- The window `6`. -/
  r6 : Rel4
  /-- The window `7`. -/
  r7 : Rel4
  /-- The window `8`. -/
  r8 : Rel4
  /-- The window `9`. -/
  r9 : Rel4

/-- The relation of the window of the runs. -/
def RuT (rr nn ss : Nat) (vk : Nat → Nat → Option Nat) (yt : Nat) : Rel4 :=
  fun a b c d => a = 0 ∧ RunsC (vk b) rr nn ss yt c d

/-- The relation of the window of the low element. -/
def LoT (mm nn : Nat) (F : FR) (L : Nat) : Rel4 := LowR mm nn F.r2 F.r6 F.r9 L

/-- The relation of the window of the failed tests of the first labels. -/
def G1T (mm nn : Nat) (F : FR) (L : Nat) : Rel4 :=
  G1R mm F.r2 F.r6 F.r8 F.r9 (Bnd L (LoT mm nn F L)) L

/-- The relation of the window of the bad left ends. -/
def BadT (mm nn rr ss : Nat) (F : FR) (vk : Nat → Nat → Option Nat) (yt L : Nat) : Rel4 :=
  BadR mm rr F.r5 F.r6 F.r7 F.r9 (Bnd L (RuT rr nn ss vk yt)) (Bnd L (LoT mm nn F L))
    (Bnd L (G1T mm nn F L)) L

/-- The relation of the window of the reachable left ends. -/
def ReT (mm nn rr ss : Nat) (F : FR) (vk : Nat → Nat → Option Nat) (yt L : Nat) : Rel4 :=
  LFP L (ReachR mm rr F.r6 F.r9 (Bnd L (RuT rr nn ss vk yt))
    (Bnd L (BadT mm nn rr ss F vk yt L)) L)

/-- The relation of the window of the found lower edges. -/
def DoT (mm nn rr ss : Nat) (F : FR) (vk : Nat → Nat → Option Nat) (yt L : Nat) : Rel4 :=
  DoneR mm rr F.r6 (Bnd L (RuT rr nn ss vk yt)) (Bnd L (ReT mm nn rr ss F vk yt L)) L

/-- The relation of the window of the chosen path. -/
def PaT (mm nn rr ss : Nat) (F : FR) (vk : Nat → Nat → Option Nat) (yt L : Nat) : Rel4 :=
  LFP L (PathR mm rr F.r6 (Bnd L (RuT rr nn ss vk yt)) (Bnd L (ReT mm nn rr ss F vk yt L))
    (Bnd L (DoT mm nn rr ss F vk yt L)) L)

/-- **The relation of the window of the removed virtual cells.** -/
def RemT (mm nn rr ss : Nat) (F : FR) (vk : Nat → Nat → Option Nat) (yt L : Nat) : Rel4 :=
  RemR mm nn rr F.r9 (Bnd L (RuT rr nn ss vk yt)) (Bnd L (LoT mm nn F L))
    (Bnd L (DoT mm nn rr ss F vk yt L)) (Bnd L (PaT mm nn rr ss F vk yt L)) L

/-- **One copy of the search**, in the eight windows from `kb` on. -/
def copyW (K kb mm nn rr ss : Nat) (w : Word) : Word :=
  winFix K (kb + 7) (remBody mm nn rr kb (kb + 1) (kb + 5) (kb + 6))
    (winFix K (kb + 6) (pathBody mm rr kb (kb + 4) (kb + 5) (kb + 6))
      (winFix K (kb + 5) (doneBody mm rr kb (kb + 4))
        (winFix K (kb + 4) (reachBody mm rr kb (kb + 3) (kb + 4))
          (winFix K (kb + 3) (badBody mm rr kb (kb + 1) (kb + 2))
            (winFix K (kb + 2) (g1Body mm (kb + 1))
              (winFix K (kb + 1) (lowBody mm nn) (winFix K kb (rBody 6 kb rr nn ss) w)))))))

theorem polyTime_copyW (K kb mm nn rr ss : Nat) : PolyTime (copyW K kb mm nn rr ss) := by
  unfold copyW
  exact polyTime_comp (polyTime_winFix _ _ _) (polyTime_comp (polyTime_winFix _ _ _)
    (polyTime_comp (polyTime_winFix _ _ _) (polyTime_comp (polyTime_winFix _ _ _)
      (polyTime_comp (polyTime_winFix _ _ _) (polyTime_comp (polyTime_winFix _ _ _)
        (polyTime_comp (polyTime_winFix _ _ _) (polyTime_winFix _ _ _)))))))

theorem length_copyW (K kb mm nn rr ss : Nat) (w : Word) :
    (copyW K kb mm nn rr ss w).length = w.length := by
  unfold copyW winFix
  simp only [length_growFix]

/-- The positions of the windows of a copy. -/
def InCopy (L kb j : Nat) : Prop := ∃ i, i < 8 ∧ InWin L (kb + i) j

/-- **The windows of a copy after their fixed points.** -/
theorem copy_exact {K kb : Nat} (hK : kb + 8 ≤ K) (hkb : 10 ≤ kb) {mm nn rr ss : Nat}
    (hmm : 0 < mm) (hrr : 0 < rr) {v : Word} {L : Nat} (hL : 4 ≤ L)
    (hlen : v.length = L + K * quads L)
    (hz : ∀ i, i < 8 → ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit v L (kb + i) a b c d)
    (F : FR) (e2 : WR v L 2 = F.r2) (e5 : WR v L 5 = F.r5) (e6 : WR v L 6 = F.r6)
    (e7 : WR v L 7 = F.r7) (e8 : WR v L 8 = F.r8) (e9 : WR v L 9 = F.r9)
    {vk : Nat → Nat → Option Nat}
    (hvk : ∀ t j c, t ≤ L → j ≤ L → c ≤ L → (WBit v L 6 4 t j c ↔ vk t j = some c))
    (hvkb : ∀ t j c, vk t j = some c → c ≤ L) {X yt : Nat} (hX : X ≤ L) (hyt : yt ≤ L)
    (h2 : ∀ x y, x ≤ L → y ≤ L → (WBit v L 6 2 0 x y ↔ x = X ∧ y = yt)) :
    Agree (InCopy L kb) v (copyW K kb mm nn rr ss v) ∧
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L →
        (WBit (copyW K kb mm nn rr ss v) L (kb + 7) a b c d ↔
          RemT mm nn rr ss F vk yt L a b c d) := by
  -- zero windows are kept by fixed points of other windows
  have zk : ∀ {u u' : Word} {k : Nat}, Agree (InWin L k) u u' → ∀ i, kb + i ≠ k →
      (∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit u L (kb + i) a b c d) →
      ∀ a b c d, a ≤ L → b ≤ L → c ≤ L → d ≤ L → ¬ WBit u' L (kb + i) a b c d :=
    fun hag i hi h a b c d ha hb hc hd hw => h a b c d ha hb hc hd
      ((hag.wbit (inWin_ne (inWin_wpos ha hb hc hd) (Ne.symm hi))).mp hw)
  unfold copyW
  -- window kb: the runs
  obtain ⟨ag1, x1⟩ := wR_exact (K := K) (kF := 6) (kR := kb) (by omega) (by omega) rr nn ss hL
    hlen (hz 0 (by omega)) hvk hvkb hX hyt h2
  generalize winFix K kb (rBody 6 kb rr nn ss) v = w1 at ag1 x1 ⊢
  have l1 : w1.length = L + K * quads L := ag1.1.trans hlen
  have q1 : WR w1 L kb = Bnd L (RuT rr nn ss vk yt) := wr_eq x1
  have k1 : ∀ k, k ≠ kb → WR w1 L k = WR v L k := fun k hk => wr_keep hk ag1
  -- window kb + 1: the low element
  have f12 : WR w1 L 2 = F.r2 := by rw [k1 2 (by omega)]; exact e2
  have f16 : WR w1 L 6 = F.r6 := by rw [k1 6 (by omega)]; exact e6
  have f19 : WR w1 L 9 = F.r9 := by rw [k1 9 (by omega)]; exact e9
  obtain ⟨ag2, x2⟩ := wLo_exact (K := K) (kLo := kb + 1) (by omega) (by omega) mm nn l1
    (zk ag1 1 (by omega) (hz 1 (by omega))) f12 f16 f19
  generalize winFix K (kb + 1) (lowBody mm nn) w1 = w2 at ag2 x2 ⊢
  have l2 : w2.length = L + K * quads L := ag2.1.trans l1
  have q2 : WR w2 L (kb + 1) = Bnd L (LoT mm nn F L) := wr_eq x2
  have k2 : ∀ k, k ≠ kb + 1 → WR w2 L k = WR w1 L k := fun k hk => wr_keep hk ag2
  -- window kb + 2: the failed tests of the first labels
  have f22 : WR w2 L 2 = F.r2 := by rw [k2 2 (by omega)]; exact f12
  have f26 : WR w2 L 6 = F.r6 := by rw [k2 6 (by omega)]; exact f16
  have f28 : WR w2 L 8 = F.r8 := by rw [k2 8 (by omega), k1 8 (by omega)]; exact e8
  have f29 : WR w2 L 9 = F.r9 := by rw [k2 9 (by omega)]; exact f19
  obtain ⟨ag3, x3⟩ := wG1_exact (K := K) (kLo := kb + 1) (kG := kb + 2) (by omega) (by omega)
    (by omega) hmm l2 (zk ag2 2 (by omega) (zk ag1 2 (by omega) (hz 2 (by omega))))
    f22 f26 f28 f29 q2
  generalize winFix K (kb + 2) (g1Body mm (kb + 1)) w2 = w3 at ag3 x3 ⊢
  have l3 : w3.length = L + K * quads L := ag3.1.trans l2
  have q3 : WR w3 L (kb + 2) = Bnd L (G1T mm nn F L) := wr_eq x3
  have k3 : ∀ k, k ≠ kb + 2 → WR w3 L k = WR w2 L k := fun k hk => wr_keep hk ag3
  -- window kb + 3: the bad left ends
  have f35 : WR w3 L 5 = F.r5 := by
    rw [k3 5 (by omega), k2 5 (by omega), k1 5 (by omega)]; exact e5
  have f36 : WR w3 L 6 = F.r6 := by rw [k3 6 (by omega)]; exact f26
  have f37 : WR w3 L 7 = F.r7 := by
    rw [k3 7 (by omega), k2 7 (by omega), k1 7 (by omega)]; exact e7
  have f39 : WR w3 L 9 = F.r9 := by rw [k3 9 (by omega)]; exact f29
  have g3u : WR w3 L kb = Bnd L (RuT rr nn ss vk yt) := by
    rw [k3 kb (by omega), k2 kb (by omega)]; exact q1
  have g3l : WR w3 L (kb + 1) = Bnd L (LoT mm nn F L) := by rw [k3 (kb + 1) (by omega)]; exact q2
  obtain ⟨ag4, x4⟩ := wBad_exact (K := K) (kRu := kb) (kLo := kb + 1) (kG := kb + 2)
    (kB := kb + 3) (by omega) (by omega) (by omega) (by omega) (by omega) hmm hrr l3
    (zk ag3 3 (by omega) (zk ag2 3 (by omega) (zk ag1 3 (by omega) (hz 3 (by omega)))))
    f35 f36 f37 f39 g3u g3l q3
  generalize winFix K (kb + 3) (badBody mm rr kb (kb + 1) (kb + 2)) w3 = w4 at ag4 x4 ⊢
  have l4 : w4.length = L + K * quads L := ag4.1.trans l3
  have q4 : WR w4 L (kb + 3) = Bnd L (BadT mm nn rr ss F vk yt L) := wr_eq x4
  have k4 : ∀ k, k ≠ kb + 3 → WR w4 L k = WR w3 L k := fun k hk => wr_keep hk ag4
  -- window kb + 4: the reachable left ends
  have f46 : WR w4 L 6 = F.r6 := by rw [k4 6 (by omega)]; exact f36
  have f49 : WR w4 L 9 = F.r9 := by rw [k4 9 (by omega)]; exact f39
  have g4u : WR w4 L kb = Bnd L (RuT rr nn ss vk yt) := by rw [k4 kb (by omega)]; exact g3u
  obtain ⟨ag5, x5⟩ := wRe_exact (K := K) (kRu := kb) (kB := kb + 3) (kRe := kb + 4)
    (mm := mm) (by omega) (by omega) (by omega) (by omega) hrr l4
    (zk ag4 4 (by omega) (zk ag3 4 (by omega) (zk ag2 4 (by omega) (zk ag1 4 (by omega)
      (hz 4 (by omega)))))) f46 f49 g4u q4
  generalize winFix K (kb + 4) (reachBody mm rr kb (kb + 3) (kb + 4)) w4 = w5 at ag5 x5 ⊢
  have l5 : w5.length = L + K * quads L := ag5.1.trans l4
  have q5 : WR w5 L (kb + 4) = Bnd L (ReT mm nn rr ss F vk yt L) := wr_eq x5
  have k5 : ∀ k, k ≠ kb + 4 → WR w5 L k = WR w4 L k := fun k hk => wr_keep hk ag5
  -- window kb + 5: the found lower edges
  have f56 : WR w5 L 6 = F.r6 := by rw [k5 6 (by omega)]; exact f46
  have g5u : WR w5 L kb = Bnd L (RuT rr nn ss vk yt) := by rw [k5 kb (by omega)]; exact g4u
  obtain ⟨ag6, x6⟩ := wDo_exact (K := K) (kRu := kb) (kRe := kb + 4) (kDo := kb + 5)
    (by omega) (by omega) (by omega) (by omega) mm rr l5
    (zk ag5 5 (by omega) (zk ag4 5 (by omega) (zk ag3 5 (by omega) (zk ag2 5 (by omega)
      (zk ag1 5 (by omega) (hz 5 (by omega))))))) f56 g5u q5
  generalize winFix K (kb + 5) (doneBody mm rr kb (kb + 4)) w5 = w6 at ag6 x6 ⊢
  have l6 : w6.length = L + K * quads L := ag6.1.trans l5
  have q6 : WR w6 L (kb + 5) = Bnd L (DoT mm nn rr ss F vk yt L) := wr_eq x6
  have k6 : ∀ k, k ≠ kb + 5 → WR w6 L k = WR w5 L k := fun k hk => wr_keep hk ag6
  -- window kb + 6: the chosen path
  have f66 : WR w6 L 6 = F.r6 := by rw [k6 6 (by omega)]; exact f56
  have g6u : WR w6 L kb = Bnd L (RuT rr nn ss vk yt) := by rw [k6 kb (by omega)]; exact g5u
  have g6r : WR w6 L (kb + 4) = Bnd L (ReT mm nn rr ss F vk yt L) := by
    rw [k6 (kb + 4) (by omega)]; exact q5
  obtain ⟨ag7, x7⟩ := wPa_exact (K := K) (kRu := kb) (kRe := kb + 4) (kDo := kb + 5)
    (kPa := kb + 6) (mm := mm) (by omega) (by omega) (by omega) (by omega) (by omega) hrr l6
    (zk ag6 6 (by omega) (zk ag5 6 (by omega) (zk ag4 6 (by omega) (zk ag3 6 (by omega)
      (zk ag2 6 (by omega) (zk ag1 6 (by omega) (hz 6 (by omega))))))))
    f66 g6u g6r q6
  generalize winFix K (kb + 6) (pathBody mm rr kb (kb + 4) (kb + 5) (kb + 6)) w6 = w7
    at ag7 x7 ⊢
  have l7 : w7.length = L + K * quads L := ag7.1.trans l6
  have q7 : WR w7 L (kb + 6) = Bnd L (PaT mm nn rr ss F vk yt L) := wr_eq x7
  have k7 : ∀ k, k ≠ kb + 6 → WR w7 L k = WR w6 L k := fun k hk => wr_keep hk ag7
  -- window kb + 7: the removed virtual cells
  have f79 : WR w7 L 9 = F.r9 := by
    rw [k7 9 (by omega), k6 9 (by omega), k5 9 (by omega)]; exact f49
  have g7u : WR w7 L kb = Bnd L (RuT rr nn ss vk yt) := by rw [k7 kb (by omega)]; exact g6u
  have g7l : WR w7 L (kb + 1) = Bnd L (LoT mm nn F L) := by
    rw [k7 (kb + 1) (by omega), k6 (kb + 1) (by omega), k5 (kb + 1) (by omega),
      k4 (kb + 1) (by omega)]; exact g3l
  have g7d : WR w7 L (kb + 5) = Bnd L (DoT mm nn rr ss F vk yt L) := by
    rw [k7 (kb + 5) (by omega)]; exact q6
  obtain ⟨ag8, x8⟩ := wRem_exact (K := K) (kRu := kb) (kLo := kb + 1) (kDo := kb + 5)
    (kPa := kb + 6) (kX := kb + 7) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) mm nn rr l7
    (zk ag7 7 (by omega) (zk ag6 7 (by omega) (zk ag5 7 (by omega) (zk ag4 7 (by omega)
      (zk ag3 7 (by omega) (zk ag2 7 (by omega) (zk ag1 7 (by omega) (hz 7 (by omega)))))))))
    f79 g7u g7l g7d q7
  generalize winFix K (kb + 7) (remBody mm nn rr kb (kb + 1) (kb + 5) (kb + 6)) w7 = w8
    at ag8 x8 ⊢
  refine ⟨?_, x8⟩
  have hall := ((((((ag1.trans ag2).trans ag3).trans ag4).trans ag5).trans ag6).trans
    ag7).trans ag8
  refine hall.mono (fun j hj => ?_)
  unfold InCopy
  rcases hj with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact ⟨0, by omega, h⟩
  · exact ⟨1, by omega, h⟩
  · exact ⟨2, by omega, h⟩
  · exact ⟨3, by omega, h⟩
  · exact ⟨4, by omega, h⟩
  · exact ⟨5, by omega, h⟩
  · exact ⟨6, by omega, h⟩
  · exact ⟨7, by omega, h⟩

end Tiling.Rect2
