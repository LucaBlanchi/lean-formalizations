module

public import Proofs.HaarGroup
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Haar
open MeasureTheory Filter Topology Module
open scoped InnerProductSpace RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A B : Submodule ℝ E} {x y z u v : E} {a b c d t r s L γ p η : ℝ}

def extend (A : Submodule ℝ E) (U : Rot A) : E →L[ℝ] E :=
  A.subtypeL.comp (U.val.comp A.orthogonalProjectionOnto) + (1-A.starProjection)

theorem extend_apply (A : Submodule ℝ E) (U : Rot A) (x : E) :
    extend A U x = ((act (E:=A) U (A.orthogonalProjectionOnto x)):E) + (x-A.starProjection x) := rfl

theorem extend_left (A : Submodule ℝ E) (U : Rot A) (x : E) :
    extend A U⁻¹ (extend A U x) = x := by
  have hp : A.orthogonalProjectionOnto (extend A U x) = act U (A.orthogonalProjectionOnto x) := by
    rw [extend_apply,map_add,map_sub,A.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.starProjection_apply,A.orthogonalProjectionOnto_mem_subspace_eq_self,
      sub_self,add_zero]
  rw [extend_apply A U⁻¹,hp,act_inv,Submodule.starProjection_apply,hp,extend_apply,
    Submodule.starProjection_apply]
  abel

theorem extend_star (A : Submodule ℝ E) (U : Rot A) :
    star (extend A U) = extend A U⁻¹ := by
  apply ContinuousLinearMap.ext;intro x
  apply ext_inner_right ℝ;intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    extend_apply,extend_apply,inner_add_right,inner_add_left,inner_sub_left,inner_sub_right,
    A.inner_starProjection_left_eq_right,←A.inner_orthogonalProjectionOnto_eq_of_mem_right,
    ←A.inner_orthogonalProjectionOnto_eq_of_mem_left,act_adj,inv_inv]

def lift (A : Submodule ℝ E) (U : Rot A) : Rot E :=
  ⟨extend A U,by
    constructor
    · rw [extend_star]
      exact ContinuousLinearMap.ext fun x => extend_left A U x
    rw [extend_star]
    have hh := extend_left A U⁻¹
    rw [inv_inv] at hh
    exact ContinuousLinearMap.ext hh⟩

theorem continuous_lift (A : Submodule ℝ E) : Continuous (lift A) := by
  apply continuous_induced_rng.mpr
  change Continuous (extend A)
  unfold extend
  exact (continuous_const.clm_comp (continuous_subtype_val.clm_comp continuous_const)).add
    continuous_const

end Haar

end ManovaMoments
