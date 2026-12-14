module

public import AiMath.QuantumHammingPreparationReflections
public import AiMath.QuantumHammingPlaneRotation

@[expose] public section

set_option maxRecDepth 3000
set_option maxHeartbeats 800000
namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

 theorem knownPhase_projector_of_action {κ:Type*} [Fintype κ]
    (p:κ→Bool) (z g:EuclideanSpace ℂ κ) (a:ℂ)
    (h:knownPredicatePhase p z=z-(2*a) •g) :
    predProj p z=a •g := by
  ext i
  have he:=congrArg (fun v:EuclideanSpace ℂ κ=>v.ofLp i) h
  rw [knownPredicatePhase_apply] at he
  rw [predProj_apply]
  change (if p i then z.ofLp i else 0)=a*g.ofLp i
  change (if p i then -z.ofLp i else z.ofLp i)=z.ofLp i-(2*a)*g.ofLp i at he
  cases hp:p i <;>simp only [hp,Bool.false_eq_true,ite_false,ite_true] at he ⊢ <;>
    linear_combination (-1/2:ℂ)*he

/-- Exact accepted component of the physical capped amplification circuit.
The angle describes the real input-dependent amplitude, but the implementing
program and all its free gates depend only on a,b,m,n. -/
theorem preparationAmplified_projection (n j:ℕ) (x:Cube n) (a b:ℝ) (h:a^2+b^2=1)
    (hj:j<min (colorSet x false).card (colorSet x true).card)
    (θ:ℝ) (hs:radialBeta n j x*b=Real.sin θ) (hc:Real.cos θ≠0) (m:ℕ) :
    let A:=preparationA n a b h x
    let G:=preparationGrover n a b h x
    let u:=preparationRadialState n j x false true
    let g:=preparationRadialState n (j+1) x true false
    predProj (preparationSuccessPredicate n) (G^[m] (A u))=
      (Real.sin ((2*(m:ℝ)+1)*θ):ℂ) •g := by
  dsimp only
  let A:=preparationA n a b h x
  let G:=preparationGrover n a b h x
  let u:=preparationRadialState n j x false true
  let g:=preparationRadialState n (j+1) x true false
  let rest:EuclideanSpace ℂ (PreparationPort n):=
    (Real.cos θ:ℂ)⁻¹ •(A u-(Real.sin θ:ℂ) •g)
  have hs':(radialBeta n j x:ℂ)*(b:ℂ)=(Real.sin θ:ℂ):=by exact_mod_cast hs
  have hc':(Real.cos θ:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hc
  have hv:A u=(Real.sin θ:ℂ) •g+(Real.cos θ:ℂ) •rest := by
    calc
      A u=(Real.sin θ:ℂ) •g+(A u-(Real.sin θ:ℂ) •g) := by abel
      _ = _ := congrArg (fun z=>(Real.sin θ:ℂ) •g+z)
        (smul_inv_smul₀ hc' (A u-(Real.sin θ:ℂ) •g)).symm
  obtain ⟨hg,hvG⟩:=preparationGrover_pair_actions n j x a b h hj
  change G g=g-(2*((radialBeta n j x:ℂ)*(b:ℂ))) •(A u) at hg
  change G (A u)=(1-4*((radialBeta n j x:ℂ)*(b:ℂ))^2) •(A u)+
    (2*((radialBeta n j x:ℂ)*(b:ℂ))) •g at hvG
  rw [hs'] at hg hvG
  have hrot:=amplification_plane_rotation G (A u) g rest θ hc hv hg hvG m
  have hSR:preparationSuccessReflection n rest=rest := by
    have hSg:preparationSuccessReflection n g= -g := by
      simpa [g] using preparationSuccessReflection_radial n (j+1) x true false
    have hSA:=preparationA_success_reflection n j x a b h hj
    change preparationSuccessReflection n (A u)=A u-
      (2*((radialBeta n j x:ℂ)*(b:ℂ))) •g at hSA
    rw [hs'] at hSA
    dsimp only [rest]
    rw [map_smul,map_sub,map_smul,hSA,hSg]
    module
  apply knownPhase_projector_of_action
  change preparationSuccessReflection n (G^[m] (A u))=_
  rw [hrot,map_add,map_smul,map_smul,hSR]
  have hSg:preparationSuccessReflection n g= -g := by
    simpa [g] using preparationSuccessReflection_radial n (j+1) x true false
  rw [hSg]
  module

#print axioms preparationAmplified_projection
end AiMath.Quantum.Hamming
