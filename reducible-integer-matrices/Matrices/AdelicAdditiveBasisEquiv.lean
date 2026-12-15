module

public import Matrices.AdelicAdditiveBasis

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace Set Filter Module
open scoped Classical Topology
noncomputable section

variable (K : Type*) [Field K] [NumberField K]

theorem finiteSynthesis_coordinates (x : FiniteAdd K) :
    finiteSynthesis K (finiteCoordinates K x) = x := by
  refine (finiteLevel_dense K).induction_on (p:=fun x => finiteSynthesis K (finiteCoordinates K x) = x)
    x (isClosed_eq ((finiteSynthesis_continuous K).comp (finiteCoordinates_continuous K)) continuous_id) ?_
  intro a
  rw [show finiteCoordinates K (algebraMap K (FiniteAdd K) a) =
      fun i => algebraMap ℚ (FiniteAdd ℚ) ((finiteIntegralBasis K).equivFun a i) from
        funext (finiteCoordinates_diagonal K a),finiteSynthesis_diagonal,LinearEquiv.symm_apply_apply]

theorem finiteCoordinates_synthesis (u : FiniteIndex K → FiniteAdd ℚ) :
    finiteCoordinates K (finiteSynthesis K u) = u := by
  refine (DenseRange.piMap (fun _ : FiniteIndex K => finiteLevel_dense ℚ)).induction_on
    (p:=fun u => finiteCoordinates K (finiteSynthesis K u) = u)
    u (isClosed_eq ((finiteCoordinates_continuous K).comp (finiteSynthesis_continuous K)) continuous_id) ?_
  intro a
  funext i
  change finiteCoordinates K (finiteSynthesis K (fun j => algebraMap ℚ (FiniteAdd ℚ) (a j))) i = _
  rw [finiteSynthesis_diagonal,finiteCoordinates_diagonal]
  exact congrArg (fun z => algebraMap ℚ (FiniteAdd ℚ) (z i))
    ((finiteIntegralBasis K).equivFun.apply_symm_apply a)

def finiteBasisEquiv : (FiniteIndex K → FiniteAdd ℚ) ≃+ FiniteAdd K where
  toFun := finiteSynthesis K
  invFun := finiteCoordinates K
  left_inv := finiteCoordinates_synthesis K
  right_inv := finiteSynthesis_coordinates K
  map_add' u v := by simp [finiteSynthesis,add_mul,Finset.sum_add_distrib]

theorem finiteBasisEquiv_continuous : Continuous (finiteBasisEquiv K) := finiteSynthesis_continuous K

theorem finiteBasisEquiv_symm_continuous : Continuous (finiteBasisEquiv K).symm :=
  finiteCoordinates_continuous K

theorem finiteBasisEquiv_apply (u : FiniteIndex K → FiniteAdd ℚ) :
    finiteBasisEquiv K u = ∑ i, finiteExtensionMap K (u i) *
      algebraMap K (FiniteAdd K) (finiteIntegralBasis K i) := rfl

theorem finiteBasisEquiv_smul (t : FiniteAdd ℚ) (u : FiniteIndex K → FiniteAdd ℚ) :
    finiteBasisEquiv K (fun i => t * u i) = finiteExtensionMap K t * finiteBasisEquiv K u := by
  simp [finiteBasisEquiv_apply,Finset.mul_sum,mul_assoc]

theorem finiteBasisEquiv_diagonal (u : FiniteIndex K → ℚ) :
    finiteBasisEquiv K (fun i => algebraMap ℚ (FiniteAdd ℚ) (u i)) =
      algebraMap K (FiniteAdd K) ((finiteIntegralBasis K).equivFun.symm u) :=
  finiteSynthesis_diagonal K u

end
end Matrices
