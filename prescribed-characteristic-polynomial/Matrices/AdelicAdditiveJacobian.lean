module

public import Matrices.AdelicAdditiveBlichfeldt
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

namespace Matrices
open MeasureTheory
open scoped ENNReal
noncomputable section

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [SecondCountableTopology E] [LocallyCompactSpace E] [MeasurableSpace E]
  [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {F : Set E}

theorem additive_image_scale (hF : μ F = 1) (e : E ≃+ E) (he : Continuous e)
    (hi : Continuous e.symm) (S : Set E) : μ (e '' S) = μ (e '' F) * μ S := by
  let ν := Measure.map e.symm μ
  have hh : ν.IsAddHaarMeasure := AddEquiv.isAddHaarMeasure_map μ e.symm hi he
  let f : E ≃ᵐ E := ⟨e.symm.toEquiv,hi.measurable,he.measurable⟩
  have h (A : Set E) : μ (e '' A) = ν A := by
    rw [show e '' A = e.symm ⁻¹' A from e.toEquiv.image_eq_preimage_symm _]
    exact (f.map_apply A).symm
  rw [h S,h F,Measure.isAddLeftInvariant_eq_smul ν μ,Measure.smul_apply,Measure.smul_apply,hF]
  simp

theorem additive_image_invariant {Γ : AddSubgroup E} [Countable Γ]
    (hs : ExactCell Γ F) (hm : MeasurableSet F) (hF : μ F = 1) (e : E ≃+ E)
    (he : Continuous e) (hi : Continuous e.symm) (hg : Γ.map e.toAddMonoidHom = Γ) (S : Set E) :
    μ (e '' S) = μ S := by
  have h := exactCell_addEquiv hs e
  rw [hg] at h
  have hm' : MeasurableSet (e '' F) := by
    rw [show e '' F = e.symm ⁻¹' F from e.toEquiv.image_eq_preimage_symm _]
    exact hi.measurable hm
  have hu := (exactCell_fundamental h hm' μ).measure_eq (exactCell_fundamental hs hm μ)
  rw [additive_image_scale μ hF e he hi,hu,hF,one_mul]

end
end Matrices
