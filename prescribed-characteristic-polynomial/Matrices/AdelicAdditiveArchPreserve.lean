module

public import Matrices.AdelicAdditiveArchAction

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem additiveFiniteUnit_iff (g : AdelicGL K n)
    (hg : (adelicGLProduct K n g).2 ∈ IntegralFiniteGL K n) (x : AdelicVector K n) :
    (fun i => (adelicVectorAction g x i).2) ∈ additiveFiniteUnit K n ↔
      (fun i => (x i).2) ∈ additiveFiniteUnit K n := by
  refine ⟨fun h => ?_,additiveFiniteUnit_mem g hg x⟩
  have hi : (adelicGLProduct K n g⁻¹).2 ∈ IntegralFiniteGL K n := by
    rw [map_inv];exact (IntegralFiniteGL K n).inv_mem hg
  have ht := additiveFiniteUnit_mem g⁻¹ hi (adelicVectorAction g x) h
  change (fun i => ((adelicVectorAction g).symm (adelicVectorAction g x) i).2) ∈ _ at ht
  rwa [AddEquiv.symm_apply_apply] at ht

theorem additiveArch_preserve (g : AdelicGL K n) (hdet : g.val.det = 1)
    (hg : (adelicGLProduct K n g).2 ∈ IntegralFiniteGL K n)
    {f : (Fin n → InfiniteAdeleRing K) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f ((adelicGLProduct K n g).1.val *ᵥ y) ∂additiveArchVector K n) =
      ∫⁻ y, f y ∂additiveArchVector K n := by
  have hm := additiveFiniteUnit_measurable K n
  let F (x : AdelicVector K n) := if (fun i => (x i).2) ∈ additiveFiniteUnit K n then
    f (fun i => (x i).1) else 0
  have hF : Measurable F := Measurable.ite
    ((Measurable.of_eval (fun i => (measurable_pi_apply i).snd)) hm)
    (hf.comp (Measurable.of_eval fun i => (measurable_pi_apply i).fst)) measurable_const
  have ht : adelicImageVolume g = 1 := by
    apply (ENNReal.toReal_eq_toReal_iff' (adelicImageVolume_ne_top g) ENNReal.one_ne_top).mp
    change adelicAdditiveModule g = _
    rw [adelicAdditiveModule_det,show GeneralLinearGroup.det g = 1 from Units.ext hdet,
      map_one,ENNReal.toReal_one]
  have he := adelicVectorAction_lintegral g hF
  have hfg : Measurable (fun y => f ((adelicGLProduct K n g).1.val *ᵥ y)) :=
    hf.comp (continuous_const.matrix_mulVec continuous_id).measurable
  simp only [F,ht,one_mul,additiveFiniteUnit_iff g hg,additiveArchAction] at he
  erw [additive_vector_split hm hfg,additive_vector_split hm hf,
    additiveFiniteUnit_mass,mul_one,mul_one] at he
  exact (ENNReal.mul_right_inj (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (adelicSqrtDiscr_ne_top K)))
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (adelicSqrtDiscr_ne_zero K)))).mp he

end
end Matrices
