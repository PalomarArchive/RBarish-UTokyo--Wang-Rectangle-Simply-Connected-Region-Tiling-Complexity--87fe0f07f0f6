module

public import Tiling.Wang.Abstract
import Lean.Elab.Tactic.Omega

/-!
# Soundness of the search for efficient runs

Every efficient run from a word that a state of the search stands for ends with a word that
a reached state stands for.
-/

@[expose] public section

namespace Tiling

/-- The middle part of the word, for what the search knows about it. -/
def midW (r : List Wire) : Mid → List Wire → Prop
  | .emp, M => r = [] ∧ M = []
  | .calm, M => r ≠ [] ∧ M = r
  | .flp, M => r ≠ [] ∧ M = wflip r
  | .dirty d, M => ∃ w M', M = w :: M' ∧ Wire.d w = d

/-- The words and accounting bits that a state of the search stands for. -/
def Rep (r : List Wire) (a : AState) (s : List Wire × Bool) : Prop :=
  a.ok = false ∨ ∃ M, midW r a.mid M ∧ s.1 = a.H ++ (M ++ a.T) ∧ s.2 = a.e

theorem midW_flip (r : List Wire) (m : Mid) (M : List Wire) (h : midW r m M) :
    midW r m.flip (wflip M) := by
  cases m with
  | emp => obtain ⟨h1, rfl⟩ := h; exact ⟨h1, rfl⟩
  | calm => obtain ⟨h1, rfl⟩ := h; exact ⟨h1, rfl⟩
  | flp => obtain ⟨h1, rfl⟩ := h; exact ⟨h1, wflip_wflip r⟩
  | dirty d =>
    obtain ⟨w, M', rfl, hd⟩ := h
    exact ⟨(!w.1, w.2), wflip M', rfl, by rw [d_flipWire, hd]⟩

theorem midW_afterH (r : List Wire) (hc : Calm r) (m : Mid) (M T : List Wire) (e : Bool)
    (h : midW r m M) : nextD (M ++ T) e = afterH m T e := by
  cases m with
  | emp => obtain ⟨_, rfl⟩ := h; rfl
  | calm =>
    obtain ⟨h1, rfl⟩ := h
    cases M with
    | nil => exact absurd rfl h1
    | cons w M => exact (calm_facts _ hc false _ rfl).2.2 w M rfl
  | flp =>
    obtain ⟨h1, rfl⟩ := h
    cases r with
    | nil => exact absurd rfl h1
    | cons w r' => exact (calm_facts _ hc true _ rfl).2.2 _ _ rfl
  | dirty d => obtain ⟨w, M', rfl, hd⟩ := h; exact hd

theorem nextD_append (a b : List Wire) (e : Bool) : nextD (a ++ b) e = nextD a (nextD b e) := by
  cases a <;> rfl

theorem mem_astepSw_H (b : Bool) (a : AState) (H' : List Wire)
    (h : H' ∈ pivots b a.H (afterH a.mid a.T a.e)) :
    a.sw H' a.mid.flip (wflip a.T) ∈ astepSw b a :=
  List.mem_append_left _ (List.mem_map.mpr ⟨H', h, rfl⟩)

theorem mem_astepSw_M (b : Bool) (a a' : AState) (h : a' ∈ astepMid b a) : a' ∈ astepSw b a :=
  List.mem_append_right _ (List.mem_append_left _ h)

theorem mem_astepSw_T (b : Bool) (a : AState) (T' : List Wire) (h : T' ∈ pivots b a.T a.e) :
    a.sw a.H a.mid T' ∈ astepSw b a :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨T', h, rfl⟩))

/-- A join is sound if its candidates contain all outputs of least cost. -/
def AOp.candOK : AOp → Prop
  | .join C τ cands => ∀ t, ORun C [] t → cost τ t = minCost C τ → t ∈ cands
  | _ => True

/-- A switch whose pivot lies in the middle part or in the tail. -/
theorem sound_sw_MT (r : List Wire) (hc : Calm r) (b : Bool) (a : AState) (M c1 : List Wire)
    (w : Wire) (post : List Wire) (hmid : midW r a.mid M) (hsplit : M ++ a.T = c1 ++ w :: post)
    (hb : w.1 = b) (hbrk : Wire.d w ≠ nextD post a.e) :
    ∃ m' T', a.sw a.H m' T' ∈ astepSw b a ∧
      ∃ M', midW r m' M' ∧ c1 ++ w :: wflip post = M' ++ T' := by
  rcases List.append_eq_append_iff.mp hsplit with ⟨a1, h1, h2⟩ | ⟨c2, h1, h2⟩
  · -- the pivot lies in the tail
    refine ⟨a.mid, a1 ++ w :: wflip post, mem_astepSw_T b a _ ?_, M, hmid, ?_⟩
    · exact (mem_pivots b a.T a.e _).mpr ⟨a1, w, post, h2, hb, hbrk, rfl⟩
    · rw [h1, List.append_assoc]
  · cases c2 with
    | nil =>
      -- the pivot is the first wire of the tail
      simp only [List.nil_append, List.append_nil] at h1 h2
      refine ⟨a.mid, w :: wflip post, mem_astepSw_T b a _ ?_, M, hmid, by rw [h1]⟩
      exact (mem_pivots b a.T a.e _).mpr ⟨[], w, post, h2.symm, hb, hbrk, rfl⟩
    | cons x c3 =>
      -- the pivot lies in the middle part
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      have hpost : wflip (c3 ++ a.T) = wflip c3 ++ wflip a.T := wflip_append _ _
      rcases hm : a.mid with _ | _ | _ | d
      · -- empty
        rw [hm] at hmid
        obtain ⟨_, rfl⟩ := hmid
        cases c1 <;> simp at h1
      · -- calm
        rw [hm] at hmid
        obtain ⟨hne, rfl⟩ := hmid
        have facts := calm_facts M hc false M rfl
        cases c3 with
        | nil =>
          -- the pivot is the last wire of the middle part
          obtain ⟨hd, hbit⟩ := facts.2.1 c1 w h1
          have hb' : b = false := by rw [← hb]; exact hbit
          refine ⟨.calm, wflip a.T, mem_astepSw_M b a _ ?_, M, ⟨hne, rfl⟩, ?_⟩
          · unfold astepMid
            rw [hm]
            simp only
            rw [ite_eq_left hb']
            refine List.mem_cons_of_mem _ ?_
            have hnd : nextD a.T a.e ≠ false := by
              intro h'
              apply hbrk
              rw [hd]
              simpa using h'.symm
            rw [ite_eq_left hnd]
            exact List.mem_singleton.mpr rfl
          · rw [h1]; simp
        | cons v c4 =>
          have hbit := facts.1 c1 w v c4 h1 (by simpa [nextD] using hbrk)
          have hb' : b = false := by rw [← hb]; exact hbit
          refine ⟨.dirty false, wflip a.T, mem_astepSw_M b a _ ?_,
            c1 ++ w :: wflip (v :: c4), ?_, ?_⟩
          · unfold astepMid
            rw [hm]
            simp only
            rw [ite_eq_left hb']
            exact List.mem_cons_self
          · cases c1 with
            | nil => exact ⟨w, _, rfl, facts.2.2 w _ h1⟩
            | cons y c1 => exact ⟨y, _, rfl, facts.2.2 y _ h1⟩
          · rw [hpost]; simp
      · -- complemented
        rw [hm] at hmid
        obtain ⟨hne, rfl⟩ := hmid
        have facts := calm_facts r hc true (wflip r) rfl
        cases c3 with
        | nil =>
          obtain ⟨hd, hbit⟩ := facts.2.1 c1 w h1
          have hb' : b = true := by rw [← hb]; exact hbit
          refine ⟨.flp, wflip a.T, mem_astepSw_M b a _ ?_, wflip r, ⟨hne, rfl⟩, ?_⟩
          · unfold astepMid
            rw [hm]
            simp only
            rw [ite_eq_left hb']
            refine List.mem_cons_of_mem _ ?_
            have hnd : nextD a.T a.e ≠ true := by
              intro h'
              apply hbrk
              rw [hd]
              simpa using h'.symm
            rw [ite_eq_left hnd]
            exact List.mem_singleton.mpr rfl
          · rw [h1]; simp
        | cons v c4 =>
          have hbit := facts.1 c1 w v c4 h1 (by simpa [nextD] using hbrk)
          have hb' : b = true := by rw [← hb]; exact hbit
          refine ⟨.dirty true, wflip a.T, mem_astepSw_M b a _ ?_,
            c1 ++ w :: wflip (v :: c4), ?_, ?_⟩
          · unfold astepMid
            rw [hm]
            simp only
            rw [ite_eq_left hb']
            exact List.mem_cons_self
          · cases c1 with
            | nil => exact ⟨w, _, rfl, facts.2.2 w _ h1⟩
            | cons y c1 => exact ⟨y, _, rfl, facts.2.2 y _ h1⟩
          · rw [hpost]; simp
      · -- dirty
        rw [hm] at hmid
        obtain ⟨y, M', hM, hd⟩ := hmid
        refine ⟨.dirty d, wflip a.T, mem_astepSw_M b a _ ?_, c1 ++ w :: wflip c3, ?_, ?_⟩
        · unfold astepMid
          rw [hm]
          exact List.mem_singleton.mpr rfl
        · cases c1 with
          | nil =>
            simp only [List.nil_append] at h1
            rw [hM, List.cons.injEq] at h1
            exact ⟨w, _, rfl, by rw [← h1.1]; exact hd⟩
          | cons z c1 =>
            simp only [List.cons_append] at h1
            rw [hM, List.cons.injEq] at h1
            exact ⟨z, _, rfl, by rw [← h1.1]; exact hd⟩
        · rw [hpost]; simp

/-- **Soundness of a step.** An efficient step from a word that a state stands for leads to a
word that one of the next states stands for. -/
theorem astep_sound (r : List Wire) (hc : Calm r) (o : AOp) (hcand : o.candOK) (a : AState)
    (s s' : List Wire × Bool) (hrep : Rep r a s) (hstep : AOpStep o s s' o.gmin o.nsw) :
    ∃ a', a' ∈ o.astep a ∧ Rep r a' s' := by
  by_cases hok : a.ok = false
  · exact ⟨a, by unfold AOp.astep; rw [ite_eq_left hok]; exact List.mem_singleton.mpr rfl,
      Or.inl hok⟩
  rcases hrep with h | ⟨M, hmid, hs1, hs2⟩
  · exact absurd h hok
  unfold AOp.astep
  rw [ite_eq_right hok]
  generalize hG : o.gmin = G at hstep
  generalize hL : o.nsw = L at hstep
  cases hstep with
  | elem hx =>
    cases hx with
    | swGood b pre w post e hb hbrk =>
      simp only at hs1 hs2
      subst hs2
      rcases List.append_eq_append_iff.mp hs1 with ⟨a1, h1, h2⟩ | ⟨c1, h1, h2⟩
      · cases a1 with
        | nil =>
          simp only [List.nil_append, List.append_nil] at h1 h2
          obtain ⟨m', T', hmem, M', hmid', heq⟩ :=
            sound_sw_MT r hc b a M [] w post hmid h2.symm hb hbrk
          refine ⟨_, hmem, Or.inr ⟨M', hmid', ?_, rfl⟩⟩
          show pre ++ w :: wflip post = a.H ++ (M' ++ T')
          rw [← heq, h1]; rfl
        | cons x a2 =>
          simp only [List.cons_append, List.cons.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          refine ⟨_, mem_astepSw_H b a (pre ++ w :: wflip a2) ?_,
            Or.inr ⟨wflip M, midW_flip r _ M hmid, ?_, rfl⟩⟩
          · refine (mem_pivots b a.H _ _).mpr ⟨pre, w, a2, h1, hb, ?_, rfl⟩
            rw [nextD_append, midW_afterH r hc a.mid M a.T a.e hmid] at hbrk
            exact hbrk
          · show pre ++ w :: wflip (a2 ++ (M ++ a.T)) =
              (pre ++ w :: wflip a2) ++ (wflip M ++ wflip a.T)
            rw [wflip_append, wflip_append]; simp
      · obtain ⟨m', T', hmem, M', hmid', heq⟩ :=
          sound_sw_MT r hc b a M c1 w post hmid h2 hb hbrk
        refine ⟨_, hmem, Or.inr ⟨M', hmid', ?_, rfl⟩⟩
        show pre ++ w :: wflip post = a.H ++ (M' ++ T')
        rw [← heq, h1, List.append_assoc]
    | swBad b pre w post e hb hbrk => simp [AOp.gmin, XOp.gmin] at hG
    | endL p ws e =>
      simp only at hs1 hs2
      dsimp only
      by_cases hlen : a.H.length < p.length
      · exact ⟨_, by rw [ite_eq_left hlen]; exact List.mem_singleton.mpr rfl, Or.inl rfl⟩
      · rw [ite_eq_right hlen]
        have hsplit : ∃ H', a.H = wdiag p ++ H' ∧ ws = H' ++ (M ++ a.T) := by
          rcases List.append_eq_append_iff.mp hs1 with ⟨a1, h1, h2⟩ | ⟨c1, h1, h2⟩
          · exact ⟨a1, h1, h2⟩
          · have hl := congrArg List.length h1
            simp only [wdiag, List.length_map, List.length_append] at hl
            have hc1 : c1 = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hc1
            simp only [List.append_nil, List.nil_append] at h1 h2
            exact ⟨[], by rw [← h1]; simp, by rw [h2]; simp⟩
        obtain ⟨H', hH, hws⟩ := hsplit
        rw [(stripDiag_eq_some p a.H H').mpr hH]
        exact ⟨_, List.mem_singleton.mpr rfl, Or.inr ⟨M, hmid, hws, hs2⟩⟩
    | endR q ws =>
      simp only at hs1 hs2
      dsimp only
      have he : ¬ a.e = true := by rw [← hs2]; simp
      rw [ite_eq_right he]
      by_cases hT : a.T = []
      · exact ⟨_, by rw [ite_eq_left hT]; exact List.mem_singleton.mpr rfl, Or.inl rfl⟩
      · rw [ite_eq_right hT]
        have hTsplit := (List.dropLast_concat_getLast hT).symm
        have h1 : ws ++ [(q, q)] = (a.H ++ (M ++ a.T.dropLast)) ++ [a.T.getLast hT] := by
          rw [hs1]
          conv => lhs; rw [hTsplit]
          simp [List.append_assoc]
        obtain ⟨e1, e2⟩ := List.append_inj' h1 rfl
        have hlast : a.T.getLast? = some (q, q) := by
          rw [List.getLast?_eq_some_getLast hT]
          simp only [List.cons.injEq, and_true] at e2
          rw [← e2]
        rw [ite_eq_left hlast]
        exact ⟨_, List.mem_singleton.mpr rfl, Or.inr ⟨M, hmid, e1, hs2⟩⟩
    | keep new ws e h =>
      simp only at hs1 hs2
      refine ⟨_, List.mem_singleton.mpr rfl, Or.inr ⟨M, hmid, ?_, hs2⟩⟩
      show ws ++ new = a.H ++ (M ++ (a.T ++ new))
      rw [hs1]; simp [List.append_assoc]
    | flip w ws e h =>
      simp only at hs1 hs2
      refine ⟨_, List.mem_singleton.mpr rfl,
        Or.inr ⟨M, hmid, ?_, by show (!e) = !a.e; rw [hs2]⟩⟩
      show ws ++ [w] = a.H ++ (M ++ (a.T ++ [w]))
      rw [hs1]; simp [List.append_assoc]
    | obs w₁ w₂ ws e h₁ h₂ =>
      simp only at hs1 hs2
      refine ⟨_, List.mem_singleton.mpr rfl,
        Or.inr ⟨M, hmid, ?_, by show (!e) = !a.e; rw [hs2]⟩⟩
      show ws ++ [w₁, w₂] = a.H ++ (M ++ (a.T ++ [w₁, w₂]))
      rw [hs1]; simp [List.append_assoc]
  | join C τ cands t ws ht hlen =>
    simp only at hs1 hs2
    have hmem : t ∈ cands := hcand t ht (by simp only [AOp.gmin] at hG; exact hG.symm)
    refine ⟨_, List.mem_map.mpr ⟨t, hmem, rfl⟩, Or.inr ⟨M, hmid, ?_, hs2⟩⟩
    show ws ++ (sp4 ++ t.zip τ) = a.H ++ (M ++ (a.T ++ (sp4 ++ t.zip τ)))
    rw [hs1]; simp [List.append_assoc]
  | cut τ n t ws g l hn hrun =>
    exact ⟨_, List.mem_singleton.mpr rfl, Or.inl rfl⟩

/-- **Soundness of the search.** Every efficient run from a word that a state stands for ends
with a word that a reached state stands for. -/
theorem areach_sound (r : List Wire) (hc : Calm r) (os : List AOp)
    (hcand : ∀ o, o ∈ os → o.candOK) : ∀ (a : AState) (s s' : List Wire × Bool), Rep r a s →
    AEff os s s' → ∃ a', a' ∈ areach os [a] ∧ Rep r a' s' := by
  induction os with
  | nil =>
    intro a s s' hrep hrun
    cases hrun
    exact ⟨a, List.mem_singleton.mpr rfl, hrep⟩
  | cons o os ih =>
    intro a s s' hrep hrun
    obtain ⟨s₁, hstep, hrest⟩ := AEff.cons_inv hrun
    obtain ⟨a₁, hmem, hrep₁⟩ :=
      astep_sound r hc o (hcand o List.mem_cons_self) a s s₁ hrep hstep
    obtain ⟨a', hmem', hrep'⟩ :=
      ih (fun o' ho' => hcand o' (List.mem_cons_of_mem _ ho')) a₁ s₁ s' hrep₁ hrest
    exact ⟨a', (mem_areach_cons o os [a] a').mpr
      ⟨a, List.mem_singleton.mpr rfl, a₁, hmem, hmem'⟩, hrep'⟩

end Tiling
