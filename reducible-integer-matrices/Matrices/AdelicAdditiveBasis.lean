module

public import Matrices.AdelicAdditiveExtensionMap

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace Set Filter Module
open scoped Classical Topology
noncomputable section

variable (K : Type*) [Field K] [NumberField K]

abbrev FiniteIndex (K : Type*) [Field K] [NumberField K] := Fin (finrank ℚ K)

def finiteIntegralBasis : Basis (FiniteIndex K) ℚ K :=
  (integralBasis K).reindex (Fintype.equivFinOfCardEq (finrank_eq_card_basis (integralBasis K)).symm)

theorem finiteIntegralBasis_mem (i : FiniteIndex K) :
    finiteIntegralBasis K i ∈ (algebraMap (𝓞 K) K).range := by
  rw [finiteIntegralBasis,Basis.reindex_apply,integralBasis_apply]
  exact ⟨_,rfl⟩

theorem finiteCoord_compatible (i : FiniteIndex K) :
    FiniteCompatible ((finiteIntegralBasis K).coord i) := by
  apply finiteCompatible_linear
  intro a
  change (finiteIntegralBasis K).repr _ i ∈ _
  rw [finiteIntegralBasis,Basis.repr_reindex_apply,integralBasis_repr_apply]
  exact ⟨_,(Rat.ringOfIntegersEquiv_symm_apply_coe _).trans (map_intCast (algebraMap ℤ ℚ) _).symm⟩

def finiteCoordinates (x : FiniteAdd K) (i : FiniteIndex K) : FiniteAdd ℚ :=
  (finiteCoord_compatible K i).extension x

theorem finiteCoordinates_continuous : Continuous (finiteCoordinates K) :=
  continuous_pi fun i => (finiteCoord_compatible K i).continuous

@[simp] theorem finiteCoordinates_diagonal (a : K) (i : FiniteIndex K) :
    finiteCoordinates K (algebraMap K (FiniteAdd K) a) i =
      algebraMap ℚ (FiniteAdd ℚ) ((finiteIntegralBasis K).repr a i) :=
  (finiteCoord_compatible K i).on_diagonal a

def finiteSynthesis (u : FiniteIndex K → FiniteAdd ℚ) : FiniteAdd K :=
  ∑ i, finiteExtensionMap K (u i) * algebraMap K (FiniteAdd K) (finiteIntegralBasis K i)

theorem finiteSynthesis_continuous : Continuous (finiteSynthesis K) :=
  continuous_finsetSum _ fun i _ =>
    ((finiteExtensionMap_continuous K).comp (continuous_apply i)).mul continuous_const

theorem finiteSynthesis_diagonal (u : FiniteIndex K → ℚ) :
    finiteSynthesis K (fun i => algebraMap ℚ (FiniteAdd ℚ) (u i)) =
      algebraMap K (FiniteAdd K) ((finiteIntegralBasis K).equivFun.symm u) := by
  rw [Basis.equivFun_symm_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [finiteExtensionMap_diagonal,Algebra.smul_def,map_mul]

end
end Matrices
