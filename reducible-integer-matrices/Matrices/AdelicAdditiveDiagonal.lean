module

public import Matrices.AdelicAdditiveLocal
public import Matrices.AdelicAdditiveModulus

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal NNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def adelicScalarModule : (AdeleRing (𝓞 K) K)ˣ →* ℝ where
  toFun a := adelicAdditiveModule (additiveDiag (n:=1) (fun _ => a))
  map_one' := by
    have hh : additiveDiag (n:=1) (fun _ => (1:(AdeleRing (𝓞 K) K)ˣ)) = 1 := by
      apply Units.ext
      simp [additiveDiag]
    rw [hh,map_one]
  map_mul' a b := by
    rw [← map_mul]
    congr 1
    apply Units.ext
    simp [additiveDiag,diagonal_mul_diagonal]

theorem adelicAdditiveModule_diagonal_prod (u : Fin n → (AdeleRing (𝓞 K) K)ˣ) :
    adelicAdditiveModule (additiveDiag u) =
      ∏ i, (additiveAdeleHaar (𝓞 K) K ((fun x => (u i).val * x) ''
        additiveAdeleCell (𝓞 K) K)).toReal := by
  change (adelicVectorHaar K n (adelicVectorAction (additiveDiag u) '' adelicVectorCell K n)).toReal = _
  have hh : ⇑(adelicVectorAction (additiveDiag u)) =
      Pi.map (fun i x => (u i).val * x) := by
    funext x i
    simp [adelicVectorAction, additiveDiag, mulVec, dotProduct, diagonal_apply]
  rw [hh,adelicVectorCell,Set.piMap_image_univ_pi,adelicVectorHaar,Measure.pi_pi,ENNReal.toReal_prod]

theorem adelicScalarModule_apply (a : (AdeleRing (𝓞 K) K)ˣ) :
    adelicScalarModule a = (additiveAdeleHaar (𝓞 K) K
      ((fun x => a.val * x) '' additiveAdeleCell (𝓞 K) K)).toReal := by
  simpa [adelicScalarModule] using adelicAdditiveModule_diagonal_prod (n:=1) (fun _ => a)

theorem adelicAdditiveModule_diagonal (u : Fin n → (AdeleRing (𝓞 K) K)ˣ) :
    adelicAdditiveModule (additiveDiag u) =
      adelicScalarModule (GeneralLinearGroup.det (additiveDiag u)) := by
  have hh : GeneralLinearGroup.det (additiveDiag u) = ∏ i, u i := by
    apply Units.ext
    change (diagonal (fun i => (u i).val)).det = _
    simp [det_diagonal]
  rw [hh,map_prod,adelicAdditiveModule_diagonal_prod]
  simp_rw [adelicScalarModule_apply]

end
end Matrices
