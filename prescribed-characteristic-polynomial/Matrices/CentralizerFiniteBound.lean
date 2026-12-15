module

public import Matrices.CentralizerFiniteOne
public import Matrices.IdelesWeightedBound
public import Matrices.FiniteUnitHaarMap

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain Topology Filter MeasureTheory Set
open scoped Classical ENNReal
noncomputable section
variable (K : Type*) [Field K] [NumberField K]

def finiteOneRestricted : FiniteAdelicGL K 1 ≃ₜ* RestrictedIdeles K :=
  (matrixOneUnitsEquiv (FiniteAdeleRing (𝓞 K) K)).trans (finiteIdelesRestricted K)

 theorem finiteOneRestricted_coord (g : FiniteAdelicGL K 1) (v : HeightOneSpectrum (𝓞 K)) :
    finiteOneRestricted K g v = centralizerFiniteCoord g v := by
  apply Units.ext
  rfl

 theorem centralizerFiniteWeight_le (S : Finset (HeightOneSpectrum (𝓞 K))) (g : FiniteAdelicGL K 1) :
    centralizerFiniteWeight S g ≤ idelesCutoffWeight K S (finiteOneRestricted K g) := by
  by_cases hg : g ∈ centralizerFiniteSupport S
  · have ho : ∀ v ∉ S, finiteOneRestricted K g v ∈ adicUnitCompact K v := by
      intro v hv
      change g.val 0 0 v ∈ v.adicCompletionIntegers K ∧ g.inv 0 0 v ∈ v.adicCompletionIntegers K
      exact ⟨hg.1 v,hg.2 v hv⟩
    rw [centralizerFiniteWeight,Set.indicator_of_mem hg,idelesCutoffWeight,Set.indicator_of_mem (show _ ∈ {x : RestrictedIdeles K | ∀ v ∉ S, x v ∈ adicUnitCompact K v} from ho)]
    apply le_of_eq
    rw [←Finset.prod_coe_sort]
    apply Finset.prod_congr rfl
    intro v _
    rw [adicIntegralWeight,Set.indicator_of_mem (show (finiteOneRestricted K g v.val).val ∈
      v.val.adicCompletionIntegers K from hg.1 v.val),one_mul,finiteOneRestricted_coord]
  · rw [centralizerFiniteWeight,Set.indicator_of_notMem hg]
    exact bot_le

 theorem centralizer_finite_bound (S : Finset (HeightOneSpectrum (𝓞 K))) :
    CentralizerFiniteBound (K:=K) S := by
  have hm : Measurable (fun x : FiniteAdelicGL K 1 =>
      matrixOneUnitsEquiv (FiniteAdeleRing (𝓞 K) K) x) :=
    (matrixOneUnitsEquiv (FiniteAdeleRing (𝓞 K) K)).continuous.measurable
  have hn : Measurable (fun x : FiniteIdeles K => finiteIdelesRestricted K x) :=
    (finiteIdelesRestricted K).continuous.measurable
  have he : MeasurableEmbedding (fun x : FiniteAdelicGL K 1 => finiteOneRestricted K x) :=
    (finiteOneRestricted K).toHomeomorph.measurableEmbedding
  have hmap : Measure.map (fun x : FiniteAdelicGL K 1 => finiteOneRestricted K x)
      (finiteAdelicHaar K 1) = restrictedIdelesHaar K := by
    change Measure.map ((fun x : FiniteIdeles K => finiteIdelesRestricted K x) ∘
      (fun x : FiniteAdelicGL K 1 => matrixOneUnitsEquiv (FiniteAdeleRing (𝓞 K) K) x))
      (finiteAdelicHaar K 1) = _
    rw [←Measure.map_map hn hm,finiteUnitHaar_map]
    rfl
  unfold CentralizerFiniteBound
  calc
    _ ≤ ∫⁻ g, idelesCutoffWeight K S (finiteOneRestricted K g) ∂finiteAdelicHaar K 1 :=
      lintegral_mono (centralizerFiniteWeight_le K S)
    _ = ∫⁻ g, idelesCutoffWeight K S g ∂restrictedIdelesHaar K := by
      rw [←hmap,he.lintegral_map]
    _ ≤ _ := by
      rw [←Finset.prod_coe_sort]
      exact idelesCutoffWeight_bound K S

end
end Matrices
