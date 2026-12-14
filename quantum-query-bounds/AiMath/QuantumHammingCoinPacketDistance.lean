module

public import AiMath.QuantumHammingEstimatedCoinWord
public import AiMath.QuantumHammingCoinEstimate

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section

theorem finite_orthogonal_sum_norm_sq {J E : Type*} [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : J → E)
    (horth : ∀ i j, i ≠ j → inner ℂ (v i) (v j)=0) :
    ‖∑ j, v j‖^2=∑ j, ‖v j‖^2 := by
  have hi : inner ℂ (∑ j, v j) (∑ j, v j)=∑ j, inner ℂ (v j) (v j) := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum]
    apply Finset.sum_eq_single i
    · intro j _ hji
      exact horth i j (Ne.symm hji)
    · simp
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ E,hi]
  simp only [map_sum,inner_self_eq_norm_sq_to_K]
  apply Finset.sum_congr rfl
  intro j _
  change Complex.re ((‖v j‖:ℂ)^2)=‖v j‖^2
  simp [pow_two]

def coinDifferenceVector (n : ℕ) (x : Cube n) (bhat : ℝ) (j : ℕ) :
    EuclideanSpace ℂ (MatchingWalkPort n) :=
  (((chiUp n bhat j-chiUp n (radialBias x) j:ℝ):ℂ) • matchingRadialPhysicalState n j x true)+
  (((chiDown n bhat j-chiDown n (radialBias x) j:ℝ):ℂ) • matchingRadialPhysicalState n j x false)

theorem coinDifferenceVector_orthogonal {n i j : ℕ} (x : Cube n) (bhat : ℝ) (hij : i ≠ j) :
    inner ℂ (coinDifferenceVector n x bhat i) (coinDifferenceVector n x bhat j)=0 := by
  simp only [coinDifferenceVector,inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,
    matchingRadialPhysicalState_inner_of_layer_ne n i j x hij,mul_zero,zero_mul,add_zero]

theorem coinDifferenceVector_norm_le {n j : ℕ} (x : Cube n) (bhat eps : ℝ)
    (hsite : j ≤ min (colorSet x false).card (colorSet x true).card)
    (hcoin : |chiUp n bhat j-chiUp n (radialBias x) j|+
      |chiDown n bhat j-chiDown n (radialBias x) j| ≤ eps) :
    ‖coinDifferenceVector n x bhat j‖ ≤ eps := by
  unfold coinDifferenceVector
  refine (norm_add_le _ _).trans ?_
  simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs,
    matchingRadialPhysicalState_norm n j x true hsite,
    matchingRadialPhysicalState_norm n j x false hsite,mul_one] using hcoin

theorem weighted_orthogonal_sum_norm_sq_le {J E : Type*} [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (coeff : J → ℝ) (v : J → E) (eps : ℝ) (heps : 0 ≤ eps)
    (hmass : ∑ j, (coeff j)^2=1)
    (horth : ∀ i j, i ≠ j → inner ℂ (v i) (v j)=0)
    (hbound : ∀ j, coeff j ≠ 0 → ‖v j‖ ≤ eps) :
    ‖∑ j, (coeff j:ℂ) • v j‖^2 ≤ eps^2 := by
  have ho : ∀ i j, i ≠ j → inner ℂ ((coeff i:ℂ) • v i) ((coeff j:ℂ) • v j)=0 := by
    intro i j hij
    simp only [inner_smul_left,inner_smul_right,horth i j hij,mul_zero,zero_mul]
  rw [finite_orthogonal_sum_norm_sq _ ho]
  have hterm (j : J) : ‖(coeff j:ℂ) • v j‖^2 ≤ (coeff j)^2*eps^2 := by
    by_cases hz : coeff j=0
    · simp [hz]
    · have hn : ‖(coeff j:ℂ) • v j‖ ≤ |coeff j| * eps := by
        rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hbound j hz) (abs_nonneg _)
      have hh := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) heps)).2 hn
      simpa only [mul_pow,sq_abs] using hh
  calc
    _ ≤ ∑ j, (coeff j)^2*eps^2 := Finset.sum_le_sum (fun j _ => hterm j)
    _ = _ := by rw [←Finset.sum_mul,hmass,one_mul]

theorem estimatedChiPacket_distance_sq_le {n : ℕ} (x : Cube n)
    (coeff : Fin (n+1) → ℝ) (bhat eps : ℝ) (heps : 0 ≤ eps)
    (hmass : ∑ j, (coeff j)^2=1)
    (hsite : ∀ j, coeff j ≠ 0 → j.val ≤ min (colorSet x false).card (colorSet x true).card)
    (hcoin : ∀ j, coeff j ≠ 0 →
      |chiUp n bhat j.val-chiUp n (radialBias x) j.val|+
        |chiDown n bhat j.val-chiDown n (radialBias x) j.val| ≤ eps) :
    ‖estimatedChiPacket n bhat coeff x-estimatedChiPacket n (radialBias x) coeff x‖^2 ≤ eps^2 := by
  have hdifference : estimatedChiPacket n bhat coeff x-
      estimatedChiPacket n (radialBias x) coeff x=
      ∑ j, (coeff j:ℂ) • coinDifferenceVector n x bhat j.val := by
    rw [estimatedChiPacket,estimatedChiPacket,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [coinDifferenceVector]
    push_cast
    module
  rw [hdifference]
  apply weighted_orthogonal_sum_norm_sq_le coeff _ eps heps hmass
  · intro i j hij
    exact coinDifferenceVector_orthogonal x bhat (fun h => hij (Fin.ext h))
  · intro j hj
    exact coinDifferenceVector_norm_le x bhat eps (hsite j hj) (hcoin j hj)

#print axioms estimatedChiPacket_distance_sq_le
end
end AiMath.Quantum.Hamming
