module

public import Matrices.AdelicMatrixTopology
public import Matrices.RestrictedUnitsTopology

@[expose] public section

namespace Matrices
open Matrix Filter
noncomputable section

variable {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)]
    [∀ i, TopologicalSpace (R i)] [∀ i, IsTopologicalRing (R i)]
    (B : ∀ i, Subring (R i)) (n : ℕ)

def glRestrictedContinuousEquiv (hB : ∀ i, IsOpen (B i : Set (R i))) :
    (Matrix (Fin n) (Fin n) (RestrictedProduct R (fun i => (B i : Set (R i))) cofinite))ˣ ≃ₜ*
      RestrictedProduct (fun i => (Matrix (Fin n) (Fin n) (R i))ˣ)
        (fun i => (((B i).matrix (n := Fin n)).toSubmonoid.units :
          Set (Matrix (Fin n) (Fin n) (R i))ˣ)) cofinite := by
  have hO : Fact (∀ i, IsOpen (((B i).matrix (n := Fin n)).toSubmonoid :
      Set (Matrix (Fin n) (Fin n) (R i)))) := by
    constructor
    intro i
    change IsOpen {M : Matrix (Fin n) (Fin n) (R i) | ∀ j k, M j k ∈ B i}
    simp only [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_iInter_of_finite
    intro k
    exact (hB i).preimage ((continuous_apply k).comp (continuous_apply j))
  exact (Units.mapContinuousMulEquiv (matrixRestrictedContinuousEquiv R B n hB)).trans
    (restrictedUnitsContinuousEquiv (fun i => Matrix (Fin n) (Fin n) (R i))
      (fun i => ((B i).matrix (n := Fin n)).toSubmonoid))

end
end Matrices
