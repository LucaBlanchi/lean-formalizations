module

public import Matrices.PrescribedParAmbient

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2500000
variable {r : ℕ} (m : Fin r → ℕ)

theorem blockGL_continuous (K : Type) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] :
    Continuous (blockGL (K:=K) m) := by
  apply Units.continuous_iff.mpr
  have he : Continuous (fun d : BlockGL m K => (blockGL m d).val) := by
    apply continuous_pi
    rintro ⟨i,a⟩
    apply continuous_pi
    rintro ⟨j,b⟩
    by_cases h : i=j
    · subst j
      change Continuous (fun d => unpackBlock (blockGL m d).val i i a b)
      simp only [blockGL_diag]
      exact (continuous_apply_apply a b).comp ((Units.continuous_val (M:=Matrix (Fin (m i)) (Fin (m i)) K)).comp (continuous_apply i))
    have hh (d : BlockGL m K) : (blockGL m d).val ⟨i,a⟩ ⟨j,b⟩ = 0 :=
      blockDiagonal'_apply_ne (fun i => (d i).val) a b h
    simp only [hh]
    exact continuous_const
  exact ⟨he,he.comp continuous_inv⟩

theorem upperMap_continuous {K : Type} [CommRing K] [TopologicalSpace K]
    (φ : RatA →+* K) (hφ : Continuous φ) :
    Continuous (fun u : blockUnipotent m RatA => (unipotentMap m φ u).val) := by
  have he : Continuous (fun u : blockUnipotent m RatA => (unipotentMap m φ u).val.val) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact hφ.comp ((continuous_apply_apply i j).comp
      ((Units.continuous_val (M:=Matrix (BlockIndex m) (BlockIndex m) RatA)).comp continuous_subtype_val))
  exact Units.continuous_iff.mpr ⟨he,he.comp continuous_inv⟩

theorem parAmbient_continuous : Continuous (Function.uncurry (parAmbient m)) := by
  have ha : Continuous (fun z : Layers m × blockUnipotent m RatA => fun i => (z.1 i).1) :=
    continuous_pi fun i => ((continuous_apply i).comp continuous_fst).fst
  have hb : Continuous (fun z : Layers m × blockUnipotent m RatA => fun i => (z.1 i).2) :=
    continuous_pi fun i => ((continuous_apply i).comp continuous_fst).snd
  apply Continuous.prodMk
  · exact ((blockGL_continuous m ℝ).comp
      ha).mul
      ((upperMap_continuous m ratArch (ratInfinity_continuous.comp continuous_fst)).comp
        continuous_snd)
  · exact ((blockGL_continuous m (FinRing ℚ)).comp
      hb).mul
      ((upperMap_continuous m ratFinite continuous_snd).comp continuous_snd)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem smallAmbient_measurable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {f : X → Ambient ι} (hf : Continuous f) (n : ℕ) :
    MeasurableSet {x | smallAmbient n (f x)} := by
  have hs {h : X → GL ι (FinRing ℚ)} (hh : Continuous h) :
      MeasurableSet {x | IntegralEntries (h x).val} := by
    simp only [IntegralEntries,Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    have hc : Continuous (fun x => (h x).val i j) :=
      (continuous_apply_apply i j).comp ((Units.continuous_val (M:=Matrix ι ι (FinRing ℚ))).comp hh)
    exact (additiveIntegralMap_compact (𝓞 ℚ) ℚ).measurableSet.preimage hc.measurable
  have hm : BorelSpace (Matrix ι ι ℝ) := inferInstanceAs (BorelSpace (ι → ι → ℝ))
  exact ((measurable_window _).preimage (Units.continuous_val.comp hf.fst).measurable).inter
    ((hs hf.snd).inter (hs hf.snd.inv))

end
end Matrices.Prescribed
