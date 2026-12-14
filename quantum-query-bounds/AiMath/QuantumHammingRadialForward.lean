module

public import AiMath.QuantumHammingSamplerAmplitudes
public import AiMath.QuantumHammingRadialPortValues
public import AiMath.QuantumHammingRadialPairBalance

@[expose] public section

namespace AiMath.Quantum.Hamming
attribute [local instance] Classical.propDecidable

 theorem matchingPhysicalSampler_zero_failure_block (n : ℕ) (x : Cube n)
    (a : Matching n→ℂ) (M : Matching n) (ha : a M=0)
    (p : HammingSamplerPort (residualCount M)) :
    (matchingPhysicalSampler n x (matchingFailureState n a)).ofLp (some ⟨M,p⟩)=0 := by
  rw [matchingPhysicalSampler_block,matchingPortSlice_failure,ha,zero_smul,map_zero]
  have hz : (WithLp.toLp 2 (fun q : HammingSamplerPort (residualCount M)=>
      (optionPhase ((hammingSamplerSignal (residualCount M) q).map (residualRoute M)) x:ℂ)*
        (0 : EuclideanSpace ℂ (HammingSamplerPort (residualCount M))).ofLp q))=0 := by
    ext q
    simp
  rw [hz,map_zero]
  rfl

/-- The first radial reflection column is a theorem about the actual finite
one-query sampler and actual J-embedded weighted layer states. -/
theorem matchingPhysicalSampler_radial_forward (n j : ℕ) (x : Cube n)
    (hj : j<min (colorSet x false).card (colorSet x true).card) :
    matchingPhysicalSampler n x (matchingRadialPhysicalState n j x true)=
      (radialMu n j x:ℂ) •matchingRadialPhysicalState n j x true+
      (radialBeta n j x:ℂ) •matchingRadialPhysicalState n (j+1) x false := by
  let a : Matching n→ℂ:=fun M=>(matchingLayerFullState n j x).ofLp M
  ext p
  change (matchingPhysicalSampler n x (matchingRadialPhysicalState n j x true)).ofLp p=
    (radialMu n j x:ℂ)*(matchingRadialPhysicalState n j x true).ofLp p+
    (radialBeta n j x:ℂ)*(matchingRadialPhysicalState n (j+1) x false).ofLp p
  cases p with
  | none=>rw [matchingPhysicalSampler_dummy,radial_up_dummy_value,radial_down_succ_dummy_value];ring
  | some p=>
    rcases p with ⟨M,p⟩
    conv_lhs=>rw [matchingRadialPhysicalState_up]
    change (matchingPhysicalSampler n x (matchingFailureState n a)).ofLp (some ⟨M,p⟩)=_
    by_cases hM : M.val.card=j
    · have hr : 0<residualCount M := by
        rw [show residualCount M=n-2*j from residualCount_layer (⟨M,hM⟩ : Layer n j)]
        exact radial_remaining_pos x hj
      letI : NeZero (residualCount M):=⟨hr.ne'⟩
      rw [matchingPhysicalSampler_failure_nonempty n x a M hr]
      cases p with
      | none=>
        rw [hammingSamplerK_fail_amplitude,radial_up_failure_value,radial_down_failure_value]
        simpa only [a,mul_zero,add_zero] using radial_failure_balance n j x M hM
      | some ik=>
        rcases ik with ⟨i,k⟩
        rw [hammingSamplerK_pair_amplitude,radial_up_pair_value,mul_zero,zero_add]
        by_cases hik : i=k
        · subst k
          rw [radial_down_pair_diagonal]
          simp
        · rw [radial_down_pair_value n (j+1) x M i k hik]
          simpa only [a,mul_assoc] using radial_pair_balance n j x hj M hM i k hik
    · have ha : a M=0 := by simp only [a,matchingLayerFullState_apply,if_neg hM]
      rw [matchingPhysicalSampler_zero_failure_block n x a M ha]
      cases p with
      | none=>
        rw [radial_up_failure_value,radial_down_failure_value]
        simp only [matchingLayerFullState_apply,if_neg hM,mul_zero,add_zero]
      | some ik=>
        rcases ik with ⟨i,k⟩
        rw [radial_up_pair_value,mul_zero,zero_add]
        by_cases hik : i=k
        · subst k
          rw [radial_down_pair_diagonal,mul_zero]
        · rw [radial_down_pair_value n (j+1) x M i k hik,matchingLayerFullState_apply]
          have hNext : (residualPairSuccessor M i k hik).val.card≠j+1 := by
            rw [residualPairSuccessor_card]
            omega
          rw [if_neg hNext,mul_zero,mul_zero]

#print axioms matchingPhysicalSampler_radial_forward
end AiMath.Quantum.Hamming
