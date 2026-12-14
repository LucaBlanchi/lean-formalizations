module

public import AiMath.QuantumHammingPreparationColumns

@[expose] public section

set_option maxRecDepth 3000
namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

 theorem preparationA_success_reflection (n j:ℕ) (x:Cube n) (a b:ℝ) (h:a^2+b^2=1)
    (hj:j<min (colorSet x false).card (colorSet x true).card) :
    let A:=preparationA n a b h x
    let u:=preparationRadialState n j x false true
    let g:=preparationRadialState n (j+1) x true false
    preparationSuccessReflection n (A u)=A u-
      (2*((radialBeta n j x:ℂ)*(b:ℂ))) •g := by
  dsimp only
  rw [preparationA_radial_initial n j x a b h hj]
  simp only [map_add,map_smul,preparationSuccessReflection_radial]
  norm_num
  module

 theorem preparationA_inverse_input_reflection (n j:ℕ) (x:Cube n) (a b:ℝ) (h:a^2+b^2=1)
    (hj:j<min (colorSet x false).card (colorSet x true).card) :
    let A:=preparationA n a b h x
    let u:=preparationRadialState n j x false true
    let g:=preparationRadialState n (j+1) x true false
    preparationInputReflection n (A.symm g)=A.symm g-
      (2*((radialBeta n j x:ℂ)*(b:ℂ))) •u := by
  dsimp only
  rw [preparationA_inverse_radial_success n j x a b h hj]
  simp only [map_sub,map_add,map_smul,preparationInputReflection_radial]
  norm_num
  module

 theorem preparationGrover_apply (n:ℕ) (a b:ℝ) (h:a^2+b^2=1) (x:Cube n)
    (v:EuclideanSpace ℂ (PreparationPort n)) :
    preparationGrover n a b h x v= -preparationA n a b h x
      (preparationInputReflection n ((preparationA n a b h x).symm (preparationSuccessReflection n v))) := by
  change knownPredicatePhase (fun _=>true) _=_
  ext p
  rw [knownPredicatePhase_apply]
  rfl

theorem signed_reflection_pair_actions {κ:Type*} [Fintype κ]
    (A R S G:EuclideanSpace ℂ κ≃ₗᵢ[ℂ]EuclideanSpace ℂ κ)
    (u g:EuclideanSpace ℂ κ) (s:ℂ)
    (hG:∀v,G v= -A (R (A.symm (S v))))
    (hI:R u= -u) (hS:S g= -g)
    (hIS:R (A.symm g)=A.symm g-(2*s) •u)
    (hSA:S (A u)=A u-(2*s) •g) :
    G g=g-(2*s) •(A u) ∧G (A u)=(1-4*s^2) •(A u)+(2*s) •g := by
  constructor
  · rw [hG,hS,map_neg,map_neg,hIS,map_neg,map_sub,map_smul,
      LinearIsometryEquiv.apply_symm_apply]
    module
  · rw [hG,hSA,map_sub,map_smul,LinearIsometryEquiv.symm_apply_apply,
      map_sub,map_smul,hI,hIS,map_sub,map_smul,map_neg,map_sub,map_smul,
      LinearIsometryEquiv.apply_symm_apply]
    module

/-- The actual two-reflection circuit preserves the plane spanned by the
prepared vector and accepted radial vector; no global invariance is assumed. -/
theorem preparationGrover_pair_actions (n j:ℕ) (x:Cube n) (a b:ℝ) (h:a^2+b^2=1)
    (hj:j<min (colorSet x false).card (colorSet x true).card) :
    let A:=preparationA n a b h x
    let u:=preparationRadialState n j x false true
    let g:=preparationRadialState n (j+1) x true false
    let s:ℂ:=(radialBeta n j x:ℂ)*(b:ℂ)
    preparationGrover n a b h x g=g-(2*s) •(A u) ∧
      preparationGrover n a b h x (A u)=(1-4*s^2) •(A u)+(2*s) •g := by
  apply signed_reflection_pair_actions (preparationA n a b h x)
    (preparationInputReflection n) (preparationSuccessReflection n)
    (preparationGrover n a b h x)
  · exact preparationGrover_apply n a b h x
  · simpa using preparationInputReflection_radial n j x false true
  · simpa using preparationSuccessReflection_radial n (j+1) x true false
  · exact preparationA_inverse_input_reflection n j x a b h hj
  · exact preparationA_success_reflection n j x a b h hj

#print axioms preparationGrover_pair_actions
end AiMath.Quantum.Hamming
