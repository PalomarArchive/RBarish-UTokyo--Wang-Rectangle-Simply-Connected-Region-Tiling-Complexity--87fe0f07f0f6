module

public import Tiling.Wang.Sound
import Lean.Elab.Tactic.Omega

/-!
# Paths of the search are runs

A path of the search that ends in a state which still knows the middle part of the word is the
word run of an actual word: the head, the calm word or its complement, and the tail.
-/

@[expose] public section

namespace Tiling

/-- The middle part as a word, for a state that still knows it. -/
def midL (r : List Wire) : Mid → List Wire
  | .emp => []
  | .calm => r
  | .flp => wflip r
  | .dirty _ => []

/-- The word of a state that still knows its middle part. -/
def conc (r : List Wire) (a : AState) : List Wire := a.H ++ (midL r a.mid ++ a.T)

/-- The middle part of a state fits the calm word `r`. -/
def MidOK (r : List Wire) : Mid → Prop
  | .emp => r = []
  | .calm => r ≠ []
  | .flp => r ≠ []
  | .dirty _ => False

/-- The candidates of a join are outputs of its patch, of the length of their targets. -/
def AOp.candReal : AOp → Prop
  | .join C τ cands => ∀ t, t ∈ cands → ORun C [] t ∧ t.length = τ.length
  | _ => True

theorem wflip_midL (r : List Wire) (m : Mid) (hm : MidOK r m) :
    wflip (midL r m) = midL r m.flip := by
  cases m with
  | emp => rfl
  | calm => rfl
  | flp => exact wflip_wflip r
  | dirty d => exact absurd hm id

theorem midOK_flip (r : List Wire) (m : Mid) (hm : MidOK r m) : MidOK r m.flip := by
  cases m with
  | emp => exact hm
  | calm => exact hm
  | flp => exact hm
  | dirty d => exact absurd hm id

theorem sw_bits (pre : List Wire) (w : Wire) (post : List Wire) (b : Bool) (hb : w.1 = b) :
    Sw b (wbits (pre ++ w :: post)) (wbits (pre ++ w :: wflip post)) :=
  ⟨wbits pre, wbits post, by simp [wbits, hb],
    by simp [wbits, wflip, hb, List.map_map, Function.comp_def]⟩

theorem conc_sw (r : List Wire) (a : AState) (H' : List Wire) (m' : Mid) (T' : List Wire) :
    conc r (a.sw H' m' T') = H' ++ (midL r m' ++ T') := rfl

/-- A switch of the search whose result still knows the middle part is a switch of the
word. -/
theorem astepSw_real (r : List Wire) (hc : Calm r) (b : Bool) (a a' : AState)
    (hmem : a' ∈ astepSw b a) (hnd : a'.mid.isDirty = false) (hmid : MidOK r a.mid) :
    MidOK r a'.mid ∧ Sw b (wbits (conc r a)) (wbits (conc r a')) := by
  rcases List.mem_append.mp hmem with h | h
  · -- the pivot lies in the head
    obtain ⟨H', hH', rfl⟩ := List.mem_map.mp h
    obtain ⟨pre, w, post, hH, hb, _, rfl⟩ := (mem_pivots b a.H _ H').mp hH'
    refine ⟨midOK_flip r a.mid hmid, ?_⟩
    have e1 : conc r a = pre ++ w :: (post ++ (midL r a.mid ++ a.T)) := by
      unfold conc; rw [hH]; simp
    have e2 : conc r (a.sw (pre ++ w :: wflip post) a.mid.flip (wflip a.T)) =
        pre ++ w :: wflip (post ++ (midL r a.mid ++ a.T)) := by
      rw [conc_sw, wflip_append, wflip_append, wflip_midL r a.mid hmid]; simp
    rw [e1, e2]
    exact sw_bits _ _ _ b hb
  · rcases List.mem_append.mp h with h | h
    · -- the pivot lies in the middle part
      unfold astepMid at h
      rcases hm : a.mid with _ | _ | _ | d
      · rw [hm] at h; simp at h
      · rw [hm] at h hmid
        simp only at h
        by_cases hb : b = false
        · rw [ite_eq_left hb] at h
          rcases List.mem_cons.mp h with rfl | h
          · simp [AState.sw, Mid.isDirty] at hnd
          · by_cases hn : nextD a.T a.e ≠ false
            · rw [ite_eq_left hn, List.mem_singleton] at h
              subst h
              refine ⟨hmid, ?_⟩
              have hsplit := (List.dropLast_concat_getLast hmid).symm
              have hw := ((calm_facts r hc false r rfl).2.1 r.dropLast (r.getLast hmid) hsplit).2
              have e1 : conc r a = (a.H ++ r.dropLast) ++ r.getLast hmid :: a.T := by
                unfold conc; rw [hm]
                show a.H ++ (r ++ a.T) = _
                conv => lhs; rw [hsplit]
                simp
              have e2 : conc r (a.sw a.H .calm (wflip a.T)) =
                  (a.H ++ r.dropLast) ++ r.getLast hmid :: wflip a.T := by
                rw [conc_sw]
                show a.H ++ (r ++ wflip a.T) = _
                conv => lhs; rw [hsplit]
                simp
              rw [e1, e2]
              exact sw_bits _ _ _ b (by rw [hw, hb])
            · rw [ite_eq_right hn] at h; simp at h
        · rw [ite_eq_right hb] at h; simp at h
      · rw [hm] at h hmid
        simp only at h
        by_cases hb : b = true
        · rw [ite_eq_left hb] at h
          rcases List.mem_cons.mp h with rfl | h
          · simp [AState.sw, Mid.isDirty] at hnd
          · by_cases hn : nextD a.T a.e ≠ true
            · rw [ite_eq_left hn, List.mem_singleton] at h
              subst h
              refine ⟨hmid, ?_⟩
              have hne : wflip r ≠ [] := by
                intro h'
                apply hmid
                have := congrArg List.length h'
                simp only [wflip, List.length_map, List.length_nil] at this
                exact List.eq_nil_of_length_eq_zero this
              have hsplit := (List.dropLast_concat_getLast hne).symm
              have hw := ((calm_facts r hc true (wflip r) rfl).2.1 (wflip r).dropLast
                ((wflip r).getLast hne) hsplit).2
              have e1 : conc r a =
                  (a.H ++ (wflip r).dropLast) ++ (wflip r).getLast hne :: a.T := by
                unfold conc; rw [hm]
                show a.H ++ (wflip r ++ a.T) = _
                conv => lhs; rw [hsplit]
                simp
              have e2 : conc r (a.sw a.H .flp (wflip a.T)) =
                  (a.H ++ (wflip r).dropLast) ++ (wflip r).getLast hne :: wflip a.T := by
                rw [conc_sw]
                show a.H ++ (wflip r ++ wflip a.T) = _
                conv => lhs; rw [hsplit]
                simp
              rw [e1, e2]
              exact sw_bits _ _ _ b (by rw [hw, hb])
            · rw [ite_eq_right hn] at h; simp at h
        · rw [ite_eq_right hb] at h; simp at h
      · rw [hm] at hmid; exact absurd hmid id
    · -- the pivot lies in the tail
      obtain ⟨T', hT', rfl⟩ := List.mem_map.mp h
      obtain ⟨pre, w, post, hT, hb, _, rfl⟩ := (mem_pivots b a.T _ T').mp hT'
      refine ⟨hmid, ?_⟩
      have e1 : conc r a = (a.H ++ (midL r a.mid ++ pre)) ++ w :: post := by
        unfold conc; rw [hT]; simp
      have e2 : conc r (a.sw a.H a.mid (pre ++ w :: wflip post)) =
          (a.H ++ (midL r a.mid ++ pre)) ++ w :: wflip post := by
        rw [conc_sw]; simp
      rw [e1, e2]
      exact sw_bits _ _ _ b hb

/-- **A step of the search is a step of the word**, if the result still knows the middle
part. -/
theorem astep_real (r : List Wire) (hc : Calm r) (o : AOp) (hcand : o.candReal) (a a' : AState)
    (hmem : a' ∈ o.astep a) (hok' : a'.ok = true) (hnd : a'.mid.isDirty = false)
    (hmid : MidOK r a.mid) :
    MidOK r a'.mid ∧ o.plain.Rel (wbits (conc r a)) (wbits (conc r a')) := by
  unfold AOp.astep at hmem
  by_cases hok : a.ok = false
  · rw [ite_eq_left hok, List.mem_singleton] at hmem
    rw [hmem, hok] at hok'
    exact absurd hok' (by simp)
  rw [ite_eq_right hok] at hmem
  cases o with
  | elem xo =>
    cases xo with
    | sw b => exact astepSw_real r hc b a a' hmem hnd hmid
    | endL p =>
      dsimp only at hmem
      by_cases hlen : a.H.length < p.length
      · rw [ite_eq_left hlen, List.mem_singleton] at hmem
        rw [hmem] at hok'
        exact absurd hok' (by simp)
      · rw [ite_eq_right hlen] at hmem
        rcases hs : stripDiag p a.H with _ | H'
        · rw [hs] at hmem; simp at hmem
        · rw [hs] at hmem
          simp only [List.mem_singleton] at hmem
          subst hmem
          have hH := (stripDiag_eq_some p a.H H').mp hs
          refine ⟨hmid, ?_⟩
          show wbits (conc r a) = p ++ wbits (conc r { a with H := H' })
          unfold conc
          rw [hH]
          simp [wbits_append, wbits_wdiag]
    | endR q =>
      dsimp only at hmem
      by_cases he : a.e = true
      · rw [ite_eq_left he] at hmem; simp at hmem
      · rw [ite_eq_right he] at hmem
        by_cases hT : a.T = []
        · rw [ite_eq_left hT, List.mem_singleton] at hmem
          rw [hmem] at hok'
          exact absurd hok' (by simp)
        · rw [ite_eq_right hT] at hmem
          by_cases hlast : a.T.getLast? = some (q, q)
          · rw [ite_eq_left hlast, List.mem_singleton] at hmem
            subst hmem
            obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
            refine ⟨hmid, ?_⟩
            show wbits (conc r a) = wbits (conc r { a with T := a.T.dropLast }) ++ [q]
            unfold conc
            simp only
            rw [hys, List.dropLast_concat]
            simp [wbits]
          · rw [ite_eq_right hlast] at hmem; simp at hmem
    | keep new =>
      simp only [List.mem_singleton] at hmem
      subst hmem
      refine ⟨hmid, ?_⟩
      show wbits (conc r { a with T := a.T ++ new }) = wbits (conc r a) ++ wbits new
      unfold conc
      simp [wbits_append]
    | flip w =>
      simp only [List.mem_singleton] at hmem
      subst hmem
      refine ⟨hmid, ?_⟩
      show wbits (conc r { a with T := a.T ++ [w], e := !a.e }) = wbits (conc r a) ++ [w.1]
      unfold conc
      simp [wbits]
    | obs w₁ w₂ =>
      simp only [List.mem_singleton] at hmem
      subst hmem
      refine ⟨hmid, ?_⟩
      show wbits (conc r { a with T := a.T ++ [w₁, w₂], e := !a.e }) =
        wbits (conc r a) ++ [w₁.1, w₂.1]
      unfold conc
      simp [wbits]
  | join C τ cands =>
    simp only [List.mem_map] at hmem
    obtain ⟨t, ht, rfl⟩ := hmem
    obtain ⟨hrun, hlen⟩ := hcand t ht
    refine ⟨hmid, t, hrun, ?_⟩
    unfold conc
    simp only [wbits_append, wbits_zip t τ hlen]
    simp [wbits, sp4]
  | cut τ n =>
    simp only [List.mem_singleton] at hmem
    rw [hmem] at hok'
    exact absurd hok' (by simp)

/-- A state that is not in order, or that has forgotten the middle part, stays so. -/
theorem astep_bad (o : AOp) (a : AState) (hbad : a.ok = false ∨ a.mid.isDirty = true) :
    ∀ a', a' ∈ o.astep a → a'.ok = false ∨ a'.mid.isDirty = true := by
  intro a' hmem
  unfold AOp.astep at hmem
  by_cases hok : a.ok = false
  · rw [ite_eq_left hok, List.mem_singleton] at hmem
    rw [hmem]; exact Or.inl hok
  rw [ite_eq_right hok] at hmem
  have hd : a.mid.isDirty = true := by
    rcases hbad with h | h
    · exact absurd h hok
    · exact h
  have hdm : ∃ d, a.mid = .dirty d := by
    cases hm : a.mid with
    | dirty d => exact ⟨d, rfl⟩
    | emp => rw [hm] at hd; simp [Mid.isDirty] at hd
    | calm => rw [hm] at hd; simp [Mid.isDirty] at hd
    | flp => rw [hm] at hd; simp [Mid.isDirty] at hd
  obtain ⟨d, hdm⟩ := hdm
  cases o with
  | elem xo =>
    cases xo with
    | sw b =>
      right
      rcases List.mem_append.mp hmem with h | h
      · obtain ⟨H', _, rfl⟩ := List.mem_map.mp h
        simp [AState.sw, hdm, Mid.flip, Mid.isDirty]
      · rcases List.mem_append.mp h with h | h
        · unfold astepMid at h
          rw [hdm] at h
          simp only [List.mem_singleton] at h
          rw [h]; rfl
        · obtain ⟨T', _, rfl⟩ := List.mem_map.mp h
          simp [AState.sw, hdm, Mid.isDirty]
    | endL p =>
      dsimp only at hmem
      by_cases hlen : a.H.length < p.length
      · rw [ite_eq_left hlen, List.mem_singleton] at hmem
        rw [hmem]; exact Or.inl rfl
      · rw [ite_eq_right hlen] at hmem
        rcases hs : stripDiag p a.H with _ | H'
        · rw [hs] at hmem; simp at hmem
        · rw [hs] at hmem
          simp only [List.mem_singleton] at hmem
          rw [hmem]; exact Or.inr hd
    | endR q =>
      dsimp only at hmem
      by_cases he : a.e = true
      · rw [ite_eq_left he] at hmem; simp at hmem
      · rw [ite_eq_right he] at hmem
        by_cases hT : a.T = []
        · rw [ite_eq_left hT, List.mem_singleton] at hmem
          rw [hmem]; exact Or.inl rfl
        · rw [ite_eq_right hT] at hmem
          by_cases hlast : a.T.getLast? = some (q, q)
          · rw [ite_eq_left hlast, List.mem_singleton] at hmem
            rw [hmem]; exact Or.inr hd
          · rw [ite_eq_right hlast] at hmem; simp at hmem
    | keep new =>
      simp only [List.mem_singleton] at hmem
      rw [hmem]; exact Or.inr hd
    | flip w =>
      simp only [List.mem_singleton] at hmem
      rw [hmem]; exact Or.inr hd
    | obs w₁ w₂ =>
      simp only [List.mem_singleton] at hmem
      rw [hmem]; exact Or.inr hd
  | join C τ cands =>
    simp only [List.mem_map] at hmem
    obtain ⟨t, _, rfl⟩ := hmem
    exact Or.inr hd
  | cut τ n =>
    simp only [List.mem_singleton] at hmem
    rw [hmem]; exact Or.inl rfl

theorem areach_bad (os : List AOp) : ∀ (a : AState), (a.ok = false ∨ a.mid.isDirty = true) →
    ∀ a', a' ∈ areach os [a] → a'.ok = false ∨ a'.mid.isDirty = true := by
  induction os with
  | nil =>
    intro a hbad a' hmem
    simp only [areach, List.mem_singleton] at hmem
    rw [hmem]; exact hbad
  | cons o os ih =>
    intro a hbad a' hmem
    obtain ⟨a₀, ha₀, a₁, h1, h2⟩ := (mem_areach_cons o os [a] a').mp hmem
    rw [List.mem_singleton] at ha₀
    subst ha₀
    exact ih a₁ (astep_bad o a₀ hbad a₁ h1) a' h2

/-- **Paths of the search are runs.** A reached state that still knows the middle part is
reached by a word run of the plain operations. -/
theorem areach_real (r : List Wire) (hc : Calm r) (os : List AOp)
    (hcand : ∀ o, o ∈ os → o.candReal) : ∀ (a a' : AState), a' ∈ areach os [a] →
    a'.ok = true → a'.mid.isDirty = false → MidOK r a.mid →
    MidOK r a'.mid ∧ GRun (os.map AOp.plain) (wbits (conc r a)) (wbits (conc r a')) := by
  induction os with
  | nil =>
    intro a a' hmem hok' hnd hmid
    simp only [areach, List.mem_singleton] at hmem
    subst hmem
    exact ⟨hmid, .nil _⟩
  | cons o os ih =>
    intro a a' hmem hok' hnd hmid
    obtain ⟨a₀, ha₀, a₁, h1, h2⟩ := (mem_areach_cons o os [a] a').mp hmem
    rw [List.mem_singleton] at ha₀
    subst ha₀
    have hgood : a₁.ok = true ∧ a₁.mid.isDirty = false := by
      by_cases hb : a₁.ok = false ∨ a₁.mid.isDirty = true
      · rcases areach_bad os a₁ hb a' h2 with h | h
        · rw [h] at hok'; exact absurd hok' (by simp)
        · rw [h] at hnd; exact absurd hnd (by simp)
      · constructor
        · cases h : a₁.ok
          · exact absurd (Or.inl h) hb
          · rfl
        · cases h : a₁.mid.isDirty
          · rfl
          · exact absurd (Or.inr h) hb
    obtain ⟨hmid₁, hrel⟩ :=
      astep_real r hc o (hcand o List.mem_cons_self) a₀ a₁ h1 hgood.1 hgood.2 hmid
    obtain ⟨hmid', hrun⟩ :=
      ih (fun o' ho' => hcand o' (List.mem_cons_of_mem _ ho')) a₁ a' h2 hok' hnd hmid₁
    exact ⟨hmid', .cons hrel hrun⟩

end Tiling
