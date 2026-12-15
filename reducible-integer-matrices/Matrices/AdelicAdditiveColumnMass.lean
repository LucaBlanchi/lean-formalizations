module

public import Matrices.AdelicAdditiveColumnFibre
public import Matrices.PrimitiveFiniteMass

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

instance canonicalAdelicHaar_sFinite (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    SFinite (canonicalAdelicHaar K n) := by
  unfold canonicalAdelicHaar productAdelicHaar
  infer_instance

theorem additive_columns_mass (b : Fin (n+1)) (hb : 0 ≠ b)
    {f : (Fin (n+1) → InfiniteAdeleRing K) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ g, additiveTest (additiveColumns f) g
      ∂adelicColumnMeasure b (canonicalAdelicHaar K n)) =
      ((adelicSqrtDiscr K)⁻¹ ^ (2*n+1) * additiveFiniteVector K (n+1) {x | localPrimitive x}) *
        (∫⁻ y, f y ∂additiveArchVector K (n+1)) ^ (n+1) := by
  let V := ∫⁻ y, f y ∂additiveArchVector K (n+1)
  let F (x : Fin (n+1) → InfiniteAdeleRing K) := (adelicSqrtDiscr K)⁻¹ ^ n * f x * V ^ n
  have hF : Measurable F := (measurable_const.mul hf).mul measurable_const
  rw [adelicColumnMeasure_lintegral _ _ (additiveTest_measurable (additiveColumns_measurable hf))]
  refine Eq.trans ?_ ((additive_vector_split (localPrimitive_measurable K (n+1)) hF).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [additiveSection_ae K hb] with x hx
    rw [additive_columns_fibre_all b hb _ hx.1 hf]
    simp only [hx.2,F,V]
  · unfold F V
    erw [lintegral_mul_const _ (show Measurable (fun x => (adelicSqrtDiscr K)⁻¹ ^ n * f x) from
      measurable_const.mul hf),lintegral_const_mul _ hf]
    rw [show 2*n+1 = (n+1)+n by omega,pow_add _ (n+1) n,pow_succ (∫⁻ y, f y ∂additiveArchVector K (n+1))]
    ac_rfl

end
end Matrices
