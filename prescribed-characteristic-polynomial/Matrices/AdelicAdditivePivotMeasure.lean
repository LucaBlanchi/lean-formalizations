module

public import Matrices.AdelicAdditivePivot

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem additiveLocalUnit_open (v : HeightOneSpectrum (𝓞 K)) :
    MeasurableSet {x : AdeleRing (𝓞 K) K | Valued.v (x.2 v) = 1} := by
  have hc : Continuous (fun x : AdeleRing (𝓞 K) K => x.2 v) :=
    (RestrictedProduct.continuous_eval v).comp continuous_snd
  have hv : IsOpen {x : AdeleRing (𝓞 K) K | Valued.v (x.2 v) ≤ 1} :=
    (Valued.isOpen_integer _).preimage hc
  have he : {x : AdeleRing (𝓞 K) K | Valued.v (x.2 v) = 1} =
      {x : AdeleRing (𝓞 K) K | Valued.v (x.2 v) ≤ 1} \ additiveSmall v := by
    ext x
    simp [additiveSmall,le_antisymm_iff]
  rw [he]
  exact hv.measurableSet.diff (additiveSmall_open v).measurableSet

theorem additivePivotCoeff_measurable (a b : Fin n) :
    Measurable (fun x : AdelicVector K n => additivePivotCoeff (x a) (x b)) := by
  have hR := finite_places_countable (𝓞 K) K
  have hC := finite_adic_secondCountable (𝓞 K) K
  have hS (v : HeightOneSpectrum (𝓞 K)) : SecondCountableTopology (v.adicCompletionIntegers K) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let m (v : HeightOneSpectrum (𝓞 K)) : MeasurableSpace (v.adicCompletionIntegers K) := borel _
  have hm (v : HeightOneSpectrum (𝓞 K)) : BorelSpace (v.adicCompletionIntegers K) := ⟨rfl⟩
  have hu : Measurable (fun x : AdelicVector K n => additivePivotChoice (x a) (x b)) := by
    apply Measurable.of_eval
    intro v
    have ha : Measurable (fun x : AdelicVector K n => x a) := measurable_pi_apply a
    have hb : Measurable (fun x : AdelicVector K n => x b) := measurable_pi_apply b
    exact Measurable.ite ((ha (additiveSmall_open v).measurableSet).inter
      (hb (additiveLocalUnit_open v))) measurable_const measurable_const
  exact measurable_const.prodMk ((additiveIntegralMap_embedding (𝓞 K) K).continuous.measurable.comp hu)

end
end Matrices
