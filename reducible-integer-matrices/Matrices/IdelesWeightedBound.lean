module

public import Matrices.IdelesHaarCylinder
public import Matrices.RestrictedChartIntegral
public import Matrices.LIntegralFiniteProduct
public import Matrices.AdicWeightedIntegral

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain Topology Filter MeasureTheory Set
open scoped Classical ENNReal
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
local instance weightedIdeles_countable : Countable (HeightOneSpectrum (𝓞 K)) := finite_places_countable (𝓞 K) K
local instance weightedIdelesSubgroup_borel (v : HeightOneSpectrum (𝓞 K)) :
    BorelSpace (adicUnitCompact K v) :=
  inferInstanceAs (BorelSpace {x : AdicUnit K v // x ∈ adicUnitCompact K v})
local instance weightedIdelesSubgroup_secondCountable (v : HeightOneSpectrum (𝓞 K)) :
    SecondCountableTopology (adicUnitCompact K v) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
local instance weightedIdelesTail_borel (S : Finset (HeightOneSpectrum (𝓞 K))) :
    BorelSpace (RestrictedTail (fun v => AdicUnit K v) (adicUnitCompact K) S) := by
  change BorelSpace (∀ v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}, adicUnitCompact K v.val)
  infer_instance

def idelesCutoffWeight (S : Finset (HeightOneSpectrum (𝓞 K))) (g : RestrictedIdeles K) : ℝ≥0∞ :=
  {g : RestrictedIdeles K | ∀ v ∉ S, g v ∈ adicUnitCompact K v}.indicator
    (fun h => ∏ v : S, adicIntegralWeight K v.val (h v.val)) g

 theorem idelesCutoffWeight_measurable (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Measurable (idelesCutoffWeight K S) := by
  apply Measurable.indicator
  · exact Finset.measurable_prod _ (fun v _ => (adicIntegralWeight_measurable K v.val).comp
      (RestrictedProduct.continuous_eval v.val).measurable)
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun v => MeasurableSet.iInter (fun _ : v ∉ S =>
      (adicUnitCompact_compact_open K v).2.measurableSet.preimage
        (RestrictedProduct.continuous_eval v).measurable))

 theorem idelesCutoffWeight_chart (S : Finset (HeightOneSpectrum (𝓞 K)))
    (z : (∀ v : S, AdicUnit K v.val) × RestrictedTail (fun v => AdicUnit K v) (adicUnitCompact K) S) :
    idelesCutoffWeight K S (restrictedProductChart (fun v => AdicUnit K v) (adicUnitCompact K) S z) =
      ∏ v : S, adicIntegralWeight K v.val (z.1 v) := by
  have hz : ∀ v ∉ S, restrictedProductChart (fun v => AdicUnit K v) (adicUnitCompact K) S z v ∈
      adicUnitCompact K v :=
    (restrictedProductChart_range (fun v => AdicUnit K v) (adicUnitCompact K) S _).mp ⟨z,rfl⟩
  rw [idelesCutoffWeight,Set.indicator_of_mem (show _ ∈ {g : RestrictedIdeles K | ∀ v ∉ S, g v ∈ adicUnitCompact K v} from hz)]
  apply Finset.prod_congr rfl
  intro v _
  rw [restrictedProductChart_apply,dite_eq_left v.property]

 theorem idelesCutoffWeight_bound (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∫⁻ g, idelesCutoffWeight K S g ∂restrictedIdelesHaar K ≤
      ∏ v : S, localResidueCorrection v.val.asIdeal.absNorm := by
  have hK := fun v : HeightOneSpectrum (𝓞 K) => (adicUnitCompact_compact_open K v).2
  rw [restricted_chart_integral (fun v => AdicUnit K v) (adicUnitCompact K) S hK
    (restrictedIdelesHaar K) (idelesCutoffWeight K S) (by
      intro g hg
      apply Set.indicator_of_notMem
      rintro h
      obtain ⟨v,hv,hn⟩ := hg
      exact hn (h v hv)),restrictedIdeles_cylinder]
  simp_rw [idelesCutoffWeight_chart]
  have hf : Measurable (fun x : ∀ v : S, AdicUnit K v.val => ∏ v : S, adicIntegralWeight K v.val (x v)) :=
    Finset.measurable_prod _ (fun v _ => (adicIntegralWeight_measurable K v.val).comp (measurable_pi_apply v))
  rw [lintegral_prod _ (by exact (hf.comp measurable_fst).aemeasurable)]
  simp only [lintegral_const,measure_univ,mul_one]
  rw [lintegral_finite_prod _ (fun v => adicIntegralWeight_measurable K v.val)]
  exact Finset.prod_le_prod (fun v _ => adicIntegralWeight_integral K v.val)

end
end Matrices
