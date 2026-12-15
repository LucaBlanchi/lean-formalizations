module

public import Matrices.AdelicAdditiveArchCoordinates
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

namespace Matrices.Prescribed
open NumberField Matrix Module MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable {K : Type} [Field K] [NumberField K] {n a : ℕ}
    (u : (Fin n → ℚ) ≃ₗ[ℚ] (Fin a → K))

theorem archCoordinates_volume (g : ArchAdelicGL K a) (S : Set (Fin a → InfiniteAdeleRing K)) :
    additiveArchVector K a (g.val.mulVec '' S) =
      ENNReal.ofReal |(archAction u g).val.det| * additiveArchVector K a S := by
  let μ := additiveArchVector K a
  let ν := μ.map (archCoordinates u)
  have hμ : μ.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have hh : ν.IsAddHaarMeasure := AddEquiv.isAddHaarMeasure_map μ (archCoordinates u)
    (archCoordinates_continuous u) (archCoordinates_symm_continuous u)
  let h : (Fin a → InfiniteAdeleRing K) ≃ᵐ (Fin n → ℝ) :=
    ⟨(archCoordinates u).toEquiv,(archCoordinates_continuous u).measurable,
      (archCoordinates_symm_continuous u).measurable⟩
  have he (A : Set (Fin a → InfiniteAdeleRing K)) : μ A = ν (h '' A) :=
    (congrArg μ (Set.preimage_image_eq _ h.injective).symm).trans (h.map_apply _).symm
  have eq : h '' (g.val.mulVec '' S) = (archAction u g).val.toLin' '' (h '' S) := by
    rw [Set.image_image,Set.image_image]
    exact congrArg (· '' S) (funext (archCoordinates_mulVec u g))
  change μ _ = _ * μ _
  rw [he,he S,eq,Measure.addHaar_image_linearMap,LinearMap.det_toLin']

end
end Matrices.Prescribed
