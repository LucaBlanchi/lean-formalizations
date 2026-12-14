module

public import AiMath.QuantumProbabilityEighthMoments

@[expose] public section

namespace AiMath.Quantum
open OdlyzkoPoonen
open scoped BigOperators Classical

/-- Split all raw truth-table bits into the positive and negative mask blocks. -/
noncomputable def maskSplitEquiv {ι : Type*} (mask : ι → Bool) :
    (ι → Bool) ≃ (({i : ι // mask i=false} → Bool) × ({i : ι // ¬mask i=false} → Bool)) where
  toFun w := (fun i => w i, fun i => w i)
  invFun v i := if h : mask i=false then v.1 ⟨i,h⟩ else v.2 ⟨i,h⟩
  left_inv w := by
    funext i
    change (if h : mask i=false then w i else w i)=w i
    split_ifs <;> rfl
  right_inv v := by
    apply Prod.ext
    · funext i
      simp [i.property]
    · funext i
      simp [i.property]

noncomputable def maskedSignSum {ι : Type*} [Fintype ι] (mask : ι → Bool) (w : ι → Bool) : ℝ :=
  ∑ i, fairSign (mask i)*fairSign (w i)

theorem fairSignSum_maskSplit {ι : Type*} [Fintype ι] (mask : ι → Bool)
    (v : ({i : ι // mask i=false} → Bool) × ({i : ι // ¬mask i=false} → Bool)) :
    fairSignSum ((maskSplitEquiv mask).symm v)=fairSignSum v.1+fairSignSum v.2 := by
  unfold fairSignSum
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i : ι => mask i=false)]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp [maskSplitEquiv,i.property]
  · apply Finset.sum_congr rfl
    intro i _
    simp [maskSplitEquiv,i.property]

theorem maskedSignSum_maskSplit {ι : Type*} [Fintype ι] (mask : ι → Bool)
    (v : ({i : ι // mask i=false} → Bool) × ({i : ι // ¬mask i=false} → Bool)) :
    maskedSignSum mask ((maskSplitEquiv mask).symm v)=fairSignSum v.1-fairSignSum v.2 := by
  unfold maskedSignSum
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i : ι => mask i=false)]
  have hp (i : {i : ι // mask i=false}) :
      fairSign (mask i)*fairSign (((maskSplitEquiv mask).symm v) i)=fairSign (v.1 i) := by
    simp [maskSplitEquiv,i.property]
  have hm (i : {i : ι // ¬mask i=false}) :
      fairSign (mask i)*fairSign (((maskSplitEquiv mask).symm v) i)= -fairSign (v.2 i) := by
    have hi : mask i=true := by simpa using i.property
    simp [maskSplitEquiv,i.property,hi]
  simp_rw [hp,hm]
  rw [Finset.sum_neg_distrib]
  rfl

theorem maskSignSum_card_difference {ι : Type*} [Fintype ι] (mask : ι → Bool) :
    fairSignSum mask = (Fintype.card {i : ι // mask i=false}:ℝ)-
      (Fintype.card {i : ι // ¬mask i=false}:ℝ) := by
  unfold fairSignSum
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i : ι => mask i=false)]
  have hp (i : {i : ι // mask i=false}) : fairSign (mask i)=1 := by simp [i.property]
  have hm (i : {i : ι // ¬mask i=false}) : fairSign (mask i)= -1 := by
    have hi : mask i=true := by simpa using i.property
    simp [hi]
  simp_rw [hp,hm]
  simp [sub_eq_add_neg]

theorem mask_balanced_of_sum_zero {ι : Type*} [Fintype ι] (mask : ι → Bool)
    (hz : fairSignSum mask=0) :
    Fintype.card {i : ι // mask i=false}=Fintype.card {i : ι // ¬mask i=false} := by
  rw [maskSignSum_card_difference] at hz
  have he : (Fintype.card {i : ι // mask i=false}:ℝ)=
      (Fintype.card {i : ι // ¬mask i=false}:ℝ) := by linarith
  exact_mod_cast he

theorem signSum_product_moments {α β : Type*} [Fintype α] [Fintype β] (k l : ℕ) :
    uniformAverage (fun v : (α → Bool) × (β → Bool) => fairSignSum v.1^k*fairSignSum v.2^l)=
      uniformAverage (fun w : α → Bool => fairSignSum w^k)*
        uniformAverage (fun w : β → Bool => fairSignSum w^l) := by
  rw [uniformAverage_product (fun (a : α → Bool) (b : β → Bool) => fairSignSum a^k*fairSignSum b^l)]
  simp_rw [signMoment_average_mul]
  rw [uniformAverage_mul_right]

#print axioms mask_balanced_of_sum_zero
end AiMath.Quantum
