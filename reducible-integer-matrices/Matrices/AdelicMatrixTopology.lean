module

public import Matrices.AdelicMatrixRestricted
public import Matrices.AdelicPiRestricted
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

namespace Matrices
open Matrix Filter
noncomputable section

variable {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)]
    [∀ i, TopologicalSpace (R i)] (B : ∀ i, Subring (R i)) (n : ℕ)

theorem matrixRestricted_continuous (hB : ∀ i, IsOpen (B i : Set (R i))) :
    Continuous (matrixRestrictedEquiv R B n cofinite) := by
  let U := fun i => (Fin n × Fin n) → R i
  let V := fun i => Matrix (Fin n) (Fin n) (R i)
  let A := fun i => {x : U i | ∀ j, x j ∈ B i}
  let D := fun i => ((B i).matrix (n := Fin n) : Set (V i))
  have hφ : ∀ᶠ i in cofinite, Set.MapsTo (Function.curry : U i → V i) (A i) (D i) :=
    .of_forall fun _ _ h j k => h (j,k)
  have hm := RestrictedProduct.mapAlong_continuous U V id tendsto_id
    (fun _ => Function.curry) hφ (fun _ => Homeomorph.piCurry.continuous)
  have he := (piRestricted_continuous (J := Fin n × Fin n) R
    (fun i => (B i : Set (R i))) hB).comp
    (Homeomorph.piCurry (X := Fin n) (Y := Fin n)).symm.continuous
  exact hm.comp he

theorem matrixRestricted_symm_continuous :
    Continuous (matrixRestrictedEquiv R B n cofinite).symm := by
  let U := fun i => Matrix (Fin n) (Fin n) (R i)
  let V := fun i => (Fin n × Fin n) → R i
  let A := fun i => ((B i).matrix (n := Fin n) : Set (U i))
  let D := fun i => {x : V i | ∀ j, x j ∈ B i}
  have hφ : ∀ᶠ i in cofinite, Set.MapsTo (Function.uncurry : U i → V i) (A i) (D i) :=
    .of_forall fun _ _ h j => h j.1 j.2
  have hm := RestrictedProduct.mapAlong_continuous U V id tendsto_id
    (fun _ => Function.uncurry) hφ (fun _ => Homeomorph.piCurry.symm.continuous)
  exact Homeomorph.piCurry.continuous.comp
    ((piRestricted_symm_continuous (J := Fin n × Fin n) R
      (fun i => (B i : Set (R i)))).comp hm)

end
end Matrices

namespace Matrices
open Matrix Filter
noncomputable section

variable {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)]
    [∀ i, TopologicalSpace (R i)] (B : ∀ i, Subring (R i)) (n : ℕ)

def matrixRestrictedContinuousEquiv (hB : ∀ i, IsOpen (B i : Set (R i))) :
    Matrix (Fin n) (Fin n) (RestrictedProduct R (fun i => (B i : Set (R i))) cofinite) ≃ₜ*
      RestrictedProduct (fun i => Matrix (Fin n) (Fin n) (R i))
        (fun i => ((B i).matrix (n := Fin n) : Set (Matrix (Fin n) (Fin n) (R i)))) cofinite where
  toMulEquiv := (matrixRestrictedEquiv R B n cofinite).toMulEquiv
  continuous_toFun := matrixRestricted_continuous R B n hB
  continuous_invFun := matrixRestricted_symm_continuous R B n

end
end Matrices
