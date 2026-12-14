module

public import AiMath.QuantumHammingPreparationProgram

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

 theorem ancillaTarget_expand (a b:ℝ) :
    ancillaTarget a b=(a:ℂ) •ket false+(b:ℂ) •ket true := by
  ext flag
  cases flag <;>simp [ancillaTarget,ket_apply]

 theorem ancillaPreparation_inverse_true_false (a b:ℝ) (h:a^2+b^2=1) :
    ((ancillaPreparation a b h).symm (ket true)).ofLp false=(b:ℂ) := by
  have he:=(ancillaPreparation a b h).inner_map_map (ket false)
    ((ancillaPreparation a b h).symm (ket true))
  rw [LinearIsometryEquiv.apply_symm_apply,ancillaPreparation_zero] at he
  simpa [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_bool,
    ancillaTarget,ket_apply] using he.symm

 theorem ancillaPreparation_inverse_expand (a b:ℝ) (h:a^2+b^2=1) :
    (ancillaPreparation a b h).symm (ket true)=
      (b:ℂ) •ket false+
      (((ancillaPreparation a b h).symm (ket true)).ofLp true) •ket true := by
  ext flag
  cases flag <;>simp [ket_apply,ancillaPreparation_inverse_true_false]

 theorem preparationAncilla_product (n:ℕ) (a b:ℝ) (h:a^2+b^2=1)
    (u:EuclideanSpace ℂ Bool) (v:EuclideanSpace ℂ (MatchingWalkPort n)) :
    preparationAncilla n a b h (prodState u v)=prodState (ancillaPreparation a b h u) v := by
  rw [preparationAncilla,tensorUnitary_prodState]
  rfl

 theorem preparationAncilla_inverse_product (n:ℕ) (a b:ℝ) (h:a^2+b^2=1)
    (u:EuclideanSpace ℂ Bool) (v:EuclideanSpace ℂ (MatchingWalkPort n)) :
    (preparationAncilla n a b h).symm (prodState u v)=
      prodState ((ancillaPreparation a b h).symm u) v := by
  apply (preparationAncilla n a b h).injective
  rw [LinearIsometryEquiv.apply_symm_apply,preparationAncilla_product,LinearIsometryEquiv.apply_symm_apply]

 theorem preparationA_radial_initial (n j:ℕ) (x:Cube n) (a b:ℝ) (h:a^2+b^2=1)
    (hj:j<min (colorSet x false).card (colorSet x true).card) :
    preparationA n a b h x (preparationRadialState n j x false true)=
      ((radialMu n j x:ℂ)*(a:ℂ)) •preparationRadialState n j x false true+
      ((radialMu n j x:ℂ)*(b:ℂ)) •preparationRadialState n j x true true+
      ((radialBeta n j x:ℂ)*(a:ℂ)) •preparationRadialState n (j+1) x false false+
      ((radialBeta n j x:ℂ)*(b:ℂ)) •preparationRadialState n (j+1) x true false := by
  change preparationAncilla n a b h (preparationSampler n x _)=_
  rw [preparationSampler_radial_up n j x false hj,map_add,map_smul,map_smul]
  simp only [preparationRadialState,preparationAncilla_product,ancillaPreparation_zero,
    ancillaTarget_expand,prodState_add_left,prodState_smul_left,smul_add,smul_smul]
  abel

 theorem preparationA_inverse_radial_success (n j:ℕ) (x:Cube n) (a b:ℝ) (h:a^2+b^2=1)
    (hj:j<min (colorSet x false).card (colorSet x true).card) :
    let γ:=((ancillaPreparation a b h).symm (ket true)).ofLp true
    (preparationA n a b h x).symm (preparationRadialState n (j+1) x true false)=
      ((b:ℂ)*(radialBeta n j x:ℂ)) •preparationRadialState n j x false true-
      ((b:ℂ)*(radialMu n j x:ℂ)) •preparationRadialState n (j+1) x false false+
      (γ*(radialBeta n j x:ℂ)) •preparationRadialState n j x true true-
      (γ*(radialMu n j x:ℂ)) •preparationRadialState n (j+1) x true false := by
  dsimp only
  change (preparationSampler n x).symm ((preparationAncilla n a b h).symm
    (prodState (ket true) (matchingRadialPhysicalState n (j+1) x false)))=_
  rw [preparationSampler_symm,preparationAncilla_inverse_product,ancillaPreparation_inverse_expand,
    prodState_add_left,prodState_smul_left,prodState_smul_left,map_add,map_smul,map_smul]
  rw [show prodState (ket false) (matchingRadialPhysicalState n (j+1) x false)=
    preparationRadialState n (j+1) x false false from rfl,
    show prodState (ket true) (matchingRadialPhysicalState n (j+1) x false)=
    preparationRadialState n (j+1) x true false from rfl,
    preparationSampler_radial_down n j x false hj,preparationSampler_radial_down n j x true hj]
  simp only [smul_sub,smul_smul]
  simp [ket_apply]
  all_goals module


#print axioms preparationA_radial_initial
#print axioms preparationA_inverse_radial_success
end AiMath.Quantum.Hamming
