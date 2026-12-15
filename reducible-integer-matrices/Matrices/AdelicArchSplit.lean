module

public import Matrices.MatrixPiTopology
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Matrices.AdelicProductHaar
public import Matrices.AdelicAdditiveInfinity

@[expose] public section

namespace Matrices
open NumberField NumberField.InfinitePlace Matrix
noncomputable section

variable (K : Type*) [Field K] [NumberField K] (n : ℕ)

abbrev RealPlaces := {v : InfinitePlace K // IsReal v}
abbrev ComplexPlaces := {v : InfinitePlace K // IsComplex v}
abbrev ArchPlacesGL := (RealPlaces K → GL (Fin n) ℝ) ×
    (ComplexPlaces K → GL (Fin n) ℂ)

def archGLSplit : ArchAdelicGL K n ≃ₜ* ArchPlacesGL K n := by
  let e := matrixMapContinuousEquiv (InfiniteAdeleRing.ringEquiv_mixedSpace K)
    (additiveInfinityHomeomorph K).continuous (additiveInfinityHomeomorph K).symm.continuous n
  let e' := matrixProductContinuousEquiv (RealPlaces K → ℝ) (ComplexPlaces K → ℂ) n
  let er := (Units.mapContinuousMulEquiv (matrixPiContinuousEquiv
    (fun _ : RealPlaces K => ℝ) n)).trans ContinuousMulEquiv.piUnits
  let ec := (Units.mapContinuousMulEquiv (matrixPiContinuousEquiv
    (fun _ : ComplexPlaces K => ℂ) n)).trans ContinuousMulEquiv.piUnits
  exact ((Units.mapContinuousMulEquiv e).trans (Units.mapContinuousMulEquiv e')).trans
    ((productUnitsContinuousEquiv (Matrix (Fin n) (Fin n) (RealPlaces K → ℝ))
      (Matrix (Fin n) (Fin n) (ComplexPlaces K → ℂ))).trans
        (continuousMulEquivProd er ec))

end
end Matrices
