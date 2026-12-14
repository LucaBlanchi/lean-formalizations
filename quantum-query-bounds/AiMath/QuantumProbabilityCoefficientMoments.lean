module

public import AiMath.QuantumProbabilityMixedMoments
public import AiMath.QuantumProbabilityWalsh

@[expose] public section

namespace AiMath.Quantum
open OdlyzkoPoonen
open scoped BigOperators Classical

noncomputable def differenceMask {ι : Type*} (a b : ι → Bool) : ι → Bool := fun i => a i ^^ b i

theorem signSum_mask_permutation {ι : Type*} [Fintype ι] (a w : ι → Bool) :
    fairSignSum (signMaskEquiv a w)=maskedSignSum a w := by
  unfold fairSignSum maskedSignSum
  apply Finset.sum_congr rfl
  intro i _
  simp [signMaskEquiv, mul_comm]

theorem maskedSignSum_mask_permutation {ι : Type*} [Fintype ι] (a b w : ι → Bool) :
    maskedSignSum (differenceMask a b) (signMaskEquiv a w)=maskedSignSum b w := by
  unfold maskedSignSum
  apply Finset.sum_congr rfl
  intro i _
  cases ha : a i <;> cases hb : b i <;> cases hw : w i <;>
    norm_num [differenceMask,signMaskEquiv,ha,hb,hw]

theorem differenceMask_sum {ι : Type*} [Fintype ι] (a b : ι → Bool) :
    fairSignSum (differenceMask a b)=∑ i, fairSign (a i)*fairSign (b i) := by
  simp [fairSignSum,differenceMask]

theorem maskedSignCoefficient_eq_sum {ι : Type*} [Fintype ι] (a w : ι → Bool) :
    maskedSignCoefficient a w=maskedSignSum a w/(Fintype.card ι:ℝ) := rfl

theorem maskedSignCoefficient_eighth_moment {ι : Type*} [Fintype ι] (a : ι → Bool) :
    uniformAverage (fun w : ι → Bool => maskedSignCoefficient a w^8)=
      (105*(Fintype.card ι:ℝ)^4-420*(Fintype.card ι:ℝ)^3+
        588*(Fintype.card ι:ℝ)^2-272*Fintype.card ι)/(Fintype.card ι:ℝ)^8 := by
  simp_rw [maskedSignCoefficient_eq,div_pow,div_eq_mul_inv]
  rw [uniformAverage_mul_right,
    uniformAverage_equiv (signMaskEquiv a) (fun w => fairSignSum w^8),
    fairSignSum_eighth_moment_fintype]

theorem orthogonal_masks_mixed_moment {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b : ι → Bool) (hz : (∑ i, fairSign (a i)*fairSign (b i))=0) :
    uniformAverage (fun w : ι → Bool => maskedSignCoefficient a w^4*maskedSignCoefficient b w^4)=
      (9*(Fintype.card ι:ℝ)^4-84*(Fintype.card ι:ℝ)^3+
        268*(Fintype.card ι:ℝ)^2-272*Fintype.card ι)/(Fintype.card ι:ℝ)^8 := by
  let d := differenceMask a b
  have hd : fairSignSum d=0 := by rw [differenceMask_sum]; exact hz
  have hc := mask_balanced_of_sum_zero d hd
  have htotal : Fintype.card {i : ι // d i=false}+Fintype.card {i : ι // ¬d i=false}=
      Fintype.card ι := by
    simpa using Fintype.card_congr (Equiv.sumCompl (fun i : ι => d i=false))
  have hm : (Fintype.card ι:ℝ)=2*(Fintype.card {i : ι // d i=false}:ℝ) := by
    rw [← hc] at htotal
    have hnat : Fintype.card ι=2*Fintype.card {i : ι // d i=false} := by omega
    exact_mod_cast hnat
  have hraw : uniformAverage (fun w : ι → Bool => maskedSignSum a w^4*maskedSignSum b w^4)=
      9*(Fintype.card ι:ℝ)^4-84*(Fintype.card ι:ℝ)^3+
        268*(Fintype.card ι:ℝ)^2-272*Fintype.card ι := by
    have he (w : ι → Bool) : maskedSignSum a w^4*maskedSignSum b w^4=
        fairSignSum (signMaskEquiv a w)^4*maskedSignSum d (signMaskEquiv a w)^4 := by
      rw [signSum_mask_permutation,maskedSignSum_mask_permutation]
    simp_rw [he]
    rw [uniformAverage_equiv (signMaskEquiv a)
      (fun w : ι → Bool => fairSignSum w^4*maskedSignSum d w^4), balanced_mask_mixed_moment d hd]
    rw [hm]
    ring
  have hN : (Fintype.card ι:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have he (w : ι → Bool) : maskedSignCoefficient a w^4*maskedSignCoefficient b w^4=
      (maskedSignSum a w^4*maskedSignSum b w^4)/(Fintype.card ι:ℝ)^8 := by
    rw [maskedSignCoefficient_eq_sum,maskedSignCoefficient_eq_sum]
    field_simp <;> ring
  simp_rw [he,div_eq_mul_inv]
  rw [uniformAverage_mul_right,hraw]

#print axioms orthogonal_masks_mixed_moment
end AiMath.Quantum
