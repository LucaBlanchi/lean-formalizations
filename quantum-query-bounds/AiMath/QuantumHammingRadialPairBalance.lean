module

public import AiMath.QuantumHammingRadialFailureBalance
public import AiMath.QuantumHammingRadialFactor

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- The actual ordered-pair output amplitude agrees with the signed
predecessor amplitude of the next normalized layer. -/
theorem radial_pair_balance (n j : ℕ) (x : Cube n)
    (hj : j<min (colorSet x false).card (colorSet x true).card)
    (M : Matching n) (hM : M.val.card=j)
    (i k : Fin (residualCount M)) (hik : i≠k) :
    (matchingLayerFullState n j x).ofLp M*
      (((bitSign (x (residualRoute M i))-bitSign (x (residualRoute M k)))/
        (Real.sqrt 2*(residualCount M:ℝ)):ℝ):ℂ)=
      (radialBeta n j x:ℂ)*mergeCoefficient n (some ⟨M,some (i,k)⟩)*
        (matchingLayerFullState n (j+1) x).ofLp (residualPairSuccessor M i k hik) := by
  have hN : (residualPairSuccessor M i k hik).val.card=j+1 := by
    rw [residualPairSuccessor_card,hM]
  have hcountR : (residualCount M:ℝ)=((n-2*j:ℕ):ℝ) := by
    exact_mod_cast residualCount_layer (⟨M,hM⟩ : Layer n j)
  let s : ℝ :=if residualRoute M i<residualRoute M k then 1 else -1
  have hC : mergeCoefficient n (some ⟨M,some (i,k)⟩)=
      ((s*(Real.sqrt (2*((j+1:ℕ):ℝ)))⁻¹:ℝ):ℂ) := by
    simp only [mergeCoefficient,dif_neg hik,hN]
    by_cases h : residualRoute M i<residualRoute M k <;> simp [s,h]
  have hW : s*hWeight x (residualPairSuccessor M i k hik)=
      hWeight x M*(sign x (residualRoute M i)-sign x (residualRoute M k)) :=
    ordered_successor_weight x M i k hik
  have hF:=radialBeta_predecessor_factor n j x hj
  have he : (hWeight x M/Real.sqrt (Lambda n j x))*
      ((sign x (residualRoute M i)-sign x (residualRoute M k))/
        (Real.sqrt 2*((n-2*j:ℕ):ℝ)))=
      radialBeta n j x*(s*(Real.sqrt (2*((j+1:ℕ):ℝ)))⁻¹)*
        (hWeight x (residualPairSuccessor M i k hik)/Real.sqrt (Lambda n (j+1) x)) := by
    calc
      _ = (1/(Real.sqrt 2*((n-2*j:ℕ):ℝ)*Real.sqrt (Lambda n j x)))*
          (hWeight x M*(sign x (residualRoute M i)-sign x (residualRoute M k))) := by
        simp only [div_eq_mul_inv,mul_inv_rev];ring
      _ = (radialBeta n j x/(Real.sqrt (2*((j+1:ℕ):ℝ))*Real.sqrt (Lambda n (j+1) x)))*
          (s*hWeight x (residualPairSuccessor M i k hik)) := by rw [hF,hW]
      _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev];ring
  rw [matchingLayerFullState_apply,if_pos hM,matchingLayerFullState_apply,if_pos hN,hC,hcountR]
  have hh:=congrArg Complex.ofReal he
  push_cast at hh
  simp only [sign,bitSign] at hh ⊢
  convert hh using 1 <;> push_cast <;> ring

#print axioms radial_pair_balance
end AiMath.Quantum.Hamming
