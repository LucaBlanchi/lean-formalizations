module

public import Matrices.LocalScalarCompact

@[expose] public section

namespace Matrices
open Set MeasureTheory
open scoped ENNReal
noncomputable section

variable {F : Type*} [CommRing F] [TopologicalSpace F] [IsTopologicalRing F]
    [SecondCountableTopology F] [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace F]
    (ν : Measure F) [ν.IsAddHaarMeasure] (O : Set F) (hO : ν O = 1)

 theorem localScalarModule_inv (c : Fˣ) :
    localScalarModule ν O hO c⁻¹ = (localScalarModule ν O hO c)⁻¹ := by
  have hh := congrArg (localScalarModule ν O hO) (mul_inv_cancel c)
  rw [map_mul,map_one] at hh
  exact eq_inv_of_mul_eq_one_right hh

 theorem localScalarModule_map (c : Fˣ) :
    Measure.map (scalarAddEquiv c) ν =
      ENNReal.ofReal ((localScalarModule ν O hO c)⁻¹) • ν := by
  have hme : MeasurableEquiv F F := ⟨(scalarAddEquiv c).toEquiv,
    (scalarAddEquiv_continuous c).measurable,(scalarAddEquiv_continuous c⁻¹).measurable⟩
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply (scalarAddEquiv_continuous c).measurable hS,Measure.smul_apply,smul_eq_mul]
  have he : (scalarAddEquiv c) ⁻¹' S = scalarAddEquiv c⁻¹ '' S :=
    (scalarAddEquiv c).toEquiv.image_symm_eq_preimage S |>.symm
  rw [he,localScalarModule_scale ν O hO,localScalarModule_inv ν O hO]

end
end Matrices
