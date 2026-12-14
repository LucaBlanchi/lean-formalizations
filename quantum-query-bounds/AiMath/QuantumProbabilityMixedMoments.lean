module

public import AiMath.QuantumProbabilityMaskSplit

@[expose] public section

namespace AiMath.Quantum
open OdlyzkoPoonen
open scoped BigOperators Classical

theorem mixedAverage_fintype_congr {α : Type*} (I J : Fintype α) (f : α → ℝ) :
    @uniformAverage α I f=@uniformAverage α J f := by
  have h : I=J := Subsingleton.elim I J
  cases h
  rfl

/-- Mixed fourth moment after splitting two orthogonal ±1 masks into their
agreement/disagreement blocks. Independence follows from the actual product
sample space, not from an assumed mixed-moment formula. -/
theorem signSum_plus_minus_fourth_moment {α β : Type*} [Fintype α] [Fintype β]
    (hc : Fintype.card α=Fintype.card β) :
    uniformAverage (fun v : (α → Bool) × (β → Bool) =>
      (fairSignSum v.1+fairSignSum v.2)^4*(fairSignSum v.1-fairSignSum v.2)^4) =
      144*(Fintype.card α:ℝ)^4-672*(Fintype.card α:ℝ)^3+
        1072*(Fintype.card α:ℝ)^2-544*Fintype.card α := by
  have he (z w : ℝ) : (z+w)^4*(z-w)^4 = z^8*w^0-4*(z^6*w^2)+
      6*(z^4*w^4)-4*(z^2*w^6)+z^0*w^8 := by ring
  simp_rw [he]
  simp only [uniformAverage_add, uniformAverage_sub, signMoment_average_mul]
  simp_rw [signSum_product_moments]
  simp only [pow_zero, uniformAverage_const, mul_one, one_mul]
  simp only [fairSignSum_eighth_moment_fintype, fairSignSum_sixth_moment_fintype,
    fairSignSum_fourth_moment_fintype, fairSignSum_second_moment_fintype]
  rw [← hc]
  ring

theorem balanced_mask_mixed_moment {ι : Type*} [Fintype ι] (mask : ι → Bool)
    (hz : fairSignSum mask=0) :
    uniformAverage (fun w : ι → Bool => fairSignSum w^4*maskedSignSum mask w^4) =
      144*(Fintype.card {i : ι // mask i=false}:ℝ)^4-
      672*(Fintype.card {i : ι // mask i=false}:ℝ)^3+
      1072*(Fintype.card {i : ι // mask i=false}:ℝ)^2-
      544*Fintype.card {i : ι // mask i=false} := by
  rw [← uniformAverage_equiv (maskSplitEquiv mask).symm
    (fun w : ι → Bool => fairSignSum w^4*maskedSignSum mask w^4)]
  simp_rw [fairSignSum_maskSplit, maskedSignSum_maskSplit]
  exact (mixedAverage_fintype_congr _ _ _).trans
    (signSum_plus_minus_fourth_moment
      (α:={i : ι // mask i=false}) (β:={i : ι // ¬mask i=false})
      (mask_balanced_of_sum_zero mask hz))

#print axioms balanced_mask_mixed_moment
end AiMath.Quantum
