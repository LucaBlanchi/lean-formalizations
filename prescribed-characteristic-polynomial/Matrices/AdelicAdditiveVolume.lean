module

public import Matrices.AdelicAdditiveArch
public import Matrices.AdelicAdditiveCountable

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory
open scoped Classical ENNReal NNReal
noncomputable section

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [NumberField K]
  [Algebra R K] [IsFractionRing R K] [Infinite R] [Ring.HasFiniteQuotients R]

/-- Covolume-one measure D^(-1/2) dx₀ on the additive adele group. -/
def additiveAdeleHaar : Measure (AdeleRing R K) :=
  (adelicSqrtDiscr K)⁻¹ • (additiveArchHaar K).prod (additiveFiniteHaar R K)

instance additiveAdeleHaar_haar : (additiveAdeleHaar R K).IsAddHaarMeasure := by
  let μ : Measure (AdeleRing R K) := (additiveArchHaar K).prod (additiveFiniteHaar R K)
  have hh : μ.IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (additiveArchHaar K) (additiveFiniteHaar R K)
  unfold additiveAdeleHaar
  exact Measure.IsAddHaarMeasure.smul μ (ENNReal.inv_ne_zero.mpr (adelicSqrtDiscr_ne_top K))
    (ENNReal.inv_ne_top.mpr (adelicSqrtDiscr_ne_zero K))

theorem additiveAdeleHaar_rectangle (s : Set (InfiniteAdeleRing K)) (t : Set (FiniteAdeleRing R K)) :
    additiveAdeleHaar R K {x | x.1 ∈ s ∧ x.2 ∈ t} =
      (adelicSqrtDiscr K)⁻¹ * (additiveArchHaar K s * additiveFiniteHaar R K t) := by
  exact congrArg ((adelicSqrtDiscr K)⁻¹ * ·) (Measure.prod_prod s t)

theorem additiveAdeleHaar_mixed (s : Set (mixedEmbedding.mixedSpace K)) (hs : MeasurableSet s) :
    additiveAdeleHaar R K {x | additiveInfinityHomeomorph K x.1 ∈ s ∧
        x.2 ∈ Set.range (additiveIntegralMap R K)} =
      (adelicSqrtDiscr K)⁻¹ * (2 ^ InfinitePlace.nrComplexPlaces K * volume s) := by
  refine (additiveAdeleHaar_rectangle R K (additiveInfinityHomeomorph K ⁻¹' s)
    (Set.range (additiveIntegralMap R K))).trans ?_
  rw [additiveArchHaar_apply K s hs,additiveFiniteHaar_integral,mul_one]

theorem additiveAdeleHaar_cell : additiveAdeleHaar R K (additiveAdeleCell R K) = 1 := by
  rw [additiveAdeleCell,additiveAdeleHaar_rectangle,additiveArchHaar_cell,additiveFiniteHaar_integral,
    mul_one,ENNReal.inv_mul_cancel (adelicSqrtDiscr_ne_zero K) (adelicSqrtDiscr_ne_top K)]

end
end Matrices
