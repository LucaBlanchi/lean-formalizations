module

public import AiMath.QuantumHammingSampledField
public import AiMath.QuantumHammingPreparationSampler
public import AiMath.QuantumHammingRealWalk
public import AiMath.QuantumHammingRadialScalarBridge

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity
attribute [local instance] Classical.propDecidable
noncomputable section

/-- Semantic unitary of the already implemented real-stencil walk. This
input dependence is solely the sampler oracle; it is not a free gate. -/
def matchingRealWalkOperator (n : ℕ) (x : Cube n) :
    EuclideanSpace ℂ (MatchingWalkPort n)≃ₗᵢ[ℂ]EuclideanSpace ℂ (MatchingWalkPort n) :=
  (matchingFreeCoinPhase n).trans ((matchingSamplerOperator n x).trans (matchingFreeCoin n))

 theorem matchingRealWalkOperator_apply (n : ℕ) (x : Cube n)
    (v : EuclideanSpace ℂ (MatchingWalkPort n)) :
    matchingRealWalkOperator n x v=matchingRealWalk n x v := by
  change matchingFreeCoin n (matchingSamplerOperator n x (matchingFreeCoinPhase n v))=_
  rw [matchingSamplerOperator_apply]
  rfl

 theorem sampledPhysicalField_expansion (n : ℕ) (x : Cube n) (u : ℝ→ℝ×ℝ) :
    sampledPhysicalField n x u=
      ∑j:Fin (min (colorSet x false).card (colorSet x true).card+1),
        (((u (j.val:ℝ)).1:ℂ) •matchingRadialPhysicalState n j.val x true+
        ((u (j.val:ℝ)).2:ℂ) •matchingRadialPhysicalState n j.val x false) := by
  change (∑r:RadialIndex n x,(sampledRadialField n x u).ofLp r •matchingRadialFrame n x r)=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Fintype.sum_bool]
  simp only [sampledRadialField,matchingRadialFrame,PiLp.toLp_apply]
  abel

 theorem fin_pair_split_left {E : Type*} [AddCommMonoid E] (m : ℕ) (f g : ℕ→E)
    (hf : f m=0) (hg : g 0=0) :
    (∑j:Fin (m+1),(f j.val+g j.val))=∑j:Fin m,(f j.val+g (j.val+1)) := by
  have hfSum : (∑j:Fin (m+1),f j.val)=(∑j:Fin m,f j.val)+f m := by
    simpa using Fin.sum_univ_castSucc (fun j:Fin (m+1)=>f j.val)
  have hgSum : (∑j:Fin (m+1),g j.val)=g 0+∑j:Fin m,g (j.val+1) := by
    simpa using Fin.sum_univ_succ (fun j:Fin (m+1)=>g j.val)
  rw [Finset.sum_add_distrib,hfSum,hgSum,hf,hg,add_zero,zero_add,Finset.sum_add_distrib]

 theorem fin_pair_split_right {E : Type*} [AddCommMonoid E] (m : ℕ) (f g : ℕ→E)
    (hf : f 0=0) (hg : g m=0) :
    (∑j:Fin (m+1),(f j.val+g j.val))=∑j:Fin m,(f (j.val+1)+g j.val) := by
  have hfSum : (∑j:Fin (m+1),f j.val)=f 0+∑j:Fin m,f (j.val+1) := by
    simpa using Fin.sum_univ_succ (fun j:Fin (m+1)=>f j.val)
  have hgSum : (∑j:Fin (m+1),g j.val)=(∑j:Fin m,g j.val)+g m := by
    simpa using Fin.sum_univ_castSucc (fun j:Fin (m+1)=>g j.val)
  rw [Finset.sum_add_distrib,hfSum,hgSum,hf,hg,add_zero,zero_add,Finset.sum_add_distrib]

/-- Exact finite sampling correspondence for the actual real walk. The
first two zeros remove its two unavailable boundary columns; the last two
remove raw stencil values outside the finite radial coordinate interval.
No claim about the carrier-removed walk or an infinite-lattice unitary is used. -/
theorem matchingRealWalk_sampledPhysicalField (n : ℕ) (x : Cube n) (u : ℝ→ℝ×ℝ)
    (hup : (u (min (colorSet x false).card (colorSet x true).card:ℝ)).1=0)
    (hdown : (u 0).2=0) (hleft : (u (-1)).1=0)
    (hright : (u ((min (colorSet x false).card (colorSet x true).card:ℝ)+1)).2=0) :
    matchingRealWalk n x (sampledPhysicalField n x u)=
      sampledPhysicalField n x (radialStride n (radialBias x) 1 u) := by
  let m:=min (colorSet x false).card (colorSet x true).card
  let f : ℕ→EuclideanSpace ℂ (MatchingWalkPort n) :=fun j=>
    ((u (j:ℝ)).1:ℂ) •matchingRadialPhysicalState n j x true
  let g : ℕ→EuclideanSpace ℂ (MatchingWalkPort n) :=fun j=>
    ((u (j:ℝ)).2:ℂ) •matchingRadialPhysicalState n j x false
  have hin : sampledPhysicalField n x u=∑j:Fin m,(f j.val+g (j.val+1)) := by
    rw [sampledPhysicalField_expansion]
    exact fin_pair_split_left m f g (by simp [f,m,hup]) (by simp [g,hdown])
  let v:=radialStride (n:ℝ) (radialBias x) 1 u
  let F : ℕ→EuclideanSpace ℂ (MatchingWalkPort n) :=fun j=>
    ((v (j:ℝ)).1:ℂ) •matchingRadialPhysicalState n j x true
  let G : ℕ→EuclideanSpace ℂ (MatchingWalkPort n) :=fun j=>
    ((v (j:ℝ)).2:ℂ) •matchingRadialPhysicalState n j x false
  have hv0 : (v 0).1=0 := by simp [v,radialStride,hleft,hdown]
  have hvm : (v (m:ℝ)).2=0 := by simp [v,radialStride,m,hup,hright]
  have hout : sampledPhysicalField n x v=∑j:Fin m,(F (j.val+1)+G j.val) := by
    rw [sampledPhysicalField_expansion]
    exact fin_pair_split_right m F G (by simp [F,hv0]) (by simp [G,hvm])
  rw [←matchingRealWalkOperator_apply,hin,map_sum,hout]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j.val<min (colorSet x false).card (colorSet x true).card :=j.isLt
  dsimp only [f,g]
  rw [map_add,map_smul,map_smul,matchingRealWalkOperator_apply,
    matchingRealWalkOperator_apply,matchingRealWalk_radial_up n j.val x hjm,
    matchingRealWalk_radial_down n j.val x hjm]
  simp only [radialBeta_eq_analytic n j.val x hjm,radialMu_eq_analytic n j.val x hjm.le]
  dsimp only [F,G,v,radialStride]
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul]
  module

#print axioms matchingRealWalkOperator_apply
#print axioms matchingRealWalk_sampledPhysicalField
end
end AiMath.Quantum.Hamming
