module

public import Proofs.Cone

@[expose] public noncomputable section

namespace ProfiniteFibres.Bounded
open Classical
variable {G D : Type} [Group G] [Group D] {p : G →* D}

lemma cochain_negative {U : Subgroup G} {f : C G} (h : Cochain U f) :
    Cochain U (0-f) := by
  refine ⟨?_,fun x hx => ?_,by simp [h.2.2]⟩
  · intro n
    obtain ⟨c,hc⟩ := h.1 n
    exact ⟨c,fun l hl => by simpa using hc _ hl⟩
  change 0 - pull (x*·) f = _
  rw [h.2.1 _ hx]

theorem relative (h : IsometricComparison p) : Relative p := by
  intro T U V _
  refine ⟨pull_closed h U V,?_,?_⟩
  · have hc := pull_cone h U V
    obtain ⟨_,_,_,_,_,_,_,down,K,hs,hb,_,_,hi,_,hsub,_,hd,_⟩ := h
    have co (U : Subgroup D) (f : C G) (hf : Cochain (U.comap p) f) :
        Cochain U (down f) := by
      refine ⟨?_,hi U f hf.1 hf.2.1,?_⟩
      · intro n
        obtain ⟨c,hc'⟩ := hf.1 n
        exact ⟨c,hb f n c hc'⟩
      apply abs_nonpos_iff.mp
      exact hb f 0 0 (fun l hl => by rw [List.length_eq_zero_iff.mp hl,hf.2.2,abs_zero]) [] rfl
    intro f b
    constructor
    · rintro ⟨g,a,⟨hg,ha,hu⟩,eg,ea⟩
      refine ⟨down g,fun i => down (a i),⟨co _ _ hg,fun i => co _ _ (ha i),?_⟩,?_,?_⟩
      · intro n
        obtain ⟨c,hc'⟩ := hu n
        exact ⟨c,fun i => hb _ _ _ (hc' i)⟩
      · rw [← hd _ hg.1,eg,hs]
      intro i
      rw [← hd _ (ha i).1,← hsub _ _ hg.1 (ha i).1.diff,ea,hs]
    rintro ⟨g,a,hg,rfl,ha⟩
    refine ⟨pull p g,fun i => pull p (a i),(hc g a).mpr hg,(pull_diff p g).symm,?_⟩
    intro i; rw [← pull_diff]; exact congrArg (pull p) (ha i)
  rintro f b ⟨⟨hf,hb,hu⟩,ef,eb⟩
  obtain ⟨_,_,_,_,_,_,_,down,K,hs,hc,hk,hz,hi,hj,_,hsub,hd,he⟩ := h
  have co (U : Subgroup D) (f : C G) (h : Cochain (U.comap p) f) :
      Cochain U (down f) ∧ Cochain (U.comap p) (K f) := by
    refine ⟨⟨?_,hi U f h.1 h.2.1,?_⟩,⟨?_,hj _ f h.2.1,hz f⟩⟩
    · intro n
      obtain ⟨c,ha⟩ := h.1 n
      exact ⟨c,hc f n c ha⟩
    · apply abs_nonpos_iff.mp
      exact hc f 0 0 (fun l hl => by rw [List.length_eq_zero_iff.mp hl,h.2.2,abs_zero]) [] rfl
    intro n
    obtain ⟨c,ha⟩ := h.1 (n+1)
    exact ⟨_,hk f n c ha⟩
  refine ⟨down f,fun i => down (b i),⟨⟨(co _ _ hf).1,fun i => (co _ _ (hb i)).1,?_⟩,?_,?_⟩,
    ⟨K f,fun i => 0 - K (b i),⟨(co _ _ hf).2,fun i =>
      cochain_negative (co _ _ (hb i)).2,?_⟩,?_,?_⟩,hc f,fun _ _ i => hc _ _ _⟩
  · intro n
    obtain ⟨c,ha⟩ := hu n
    exact ⟨c,fun i => hc _ _ _ (ha i)⟩
  · rw [← hd _ hf.1,ef]
    exact hs 0
  · intro i; rw [← hd _ (hb i).1,eb]
  · intro n
    obtain ⟨c,ha⟩ := hu (n+1)
    exact ⟨n*c,fun i l hl => by simpa using hk _ _ _ (ha i) l hl⟩
  · have e := he _ hf.1
    have e0 := hsub f f hf.1 hf.1
    rw [sub_self,sub_self] at e0
    rwa [ef,e0,add_zero] at e
  intro i
  have e := he _ (hb i).1
  rw [eb,add_comm] at e
  rw [diff_sub,diff_zero,zero_sub,sub_neg_eq_add,e]

end ProfiniteFibres.Bounded
