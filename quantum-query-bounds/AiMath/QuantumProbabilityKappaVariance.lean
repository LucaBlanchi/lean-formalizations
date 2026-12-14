module

public import AiMath.QuantumProbabilityCoefficientMoments

@[expose] public section

namespace AiMath.Quantum
open OdlyzkoPoonen
open scoped BigOperators Classical

noncomputable def diagonalCoefficientMoment (n : ℕ) : ℝ :=
  (105*((2:ℝ)^n)^4-420*((2:ℝ)^n)^3+588*((2:ℝ)^n)^2-272*(2:ℝ)^n)/((2:ℝ)^n)^8
noncomputable def distinctCoefficientMoment (n : ℕ) : ℝ :=
  (9*((2:ℝ)^n)^4-84*((2:ℝ)^n)^3+268*((2:ℝ)^n)^2-272*(2:ℝ)^n)/((2:ℝ)^n)^8

theorem fourier_eighth_moment {n : ℕ} (S : Finset (Fin n)) :
    uniformAverage (fun w : Cube n → Bool => (fourier (fun x => fairSign (w x)) S)^8)=
      diagonalCoefficientMoment n := by
  have h := maskedSignCoefficient_eighth_moment (walshMask S)
  simp_rw [maskedSignCoefficient_walsh] at h
  simp only [Cube,Fintype.card_pi,Fintype.card_bool,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at h
  exact (walshAverage_fintype_congr _ _ _).trans h

theorem fourier_mixed_fourth_moment {n : ℕ} (S T : Finset (Fin n)) (hST : S≠T) :
    uniformAverage (fun w : Cube n → Bool =>
      (fourier (fun x => fairSign (w x)) S)^4*(fourier (fun x => fairSign (w x)) T)^4)=
      distinctCoefficientMoment n := by
  have hz : (∑ x : Cube n, fairSign (walshMask S x)*fairSign (walshMask T x))=0 := by
    simp_rw [fairSign_walshMask]
    rw [walsh_orthogonality, if_neg hST]
  have h := orthogonal_masks_mixed_moment (walshMask S) (walshMask T) hz
  simp_rw [maskedSignCoefficient_walsh] at h
  simp only [Cube,Fintype.card_pi,Fintype.card_bool,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at h
  exact (walshAverage_fintype_congr _ _ _).trans h

theorem fourier_fourth_product_moment {n : ℕ} (S T : Finset (Fin n)) :
    uniformAverage (fun w : Cube n → Bool =>
      (fourier (fun x => fairSign (w x)) S)^4*(fourier (fun x => fairSign (w x)) T)^4)=
      if S=T then diagonalCoefficientMoment n else distinctCoefficientMoment n := by
  by_cases h : S=T
  · subst T
    rw [if_pos rfl]
    have he (w : Cube n → Bool) :
        (fourier (fun x => fairSign (w x)) S)^4*(fourier (fun x => fairSign (w x)) S)^4 =
          (fourier (fun x => fairSign (w x)) S)^8 := by ring
    simp_rw [he]
    exact fourier_eighth_moment S
  · rw [if_neg h]
    exact fourier_mixed_fourth_moment S T h

theorem quantumKappa_second_moment (n : ℕ) :
    uniformAverage (fun w : Cube n → Bool => quantumKappa w^2)=
      (3-2/(2:ℝ)^n)^2+24*(2:ℝ)^n*((2:ℝ)^n-1)*((2:ℝ)^n-2)/((2:ℝ)^n)^4 := by
  let N := (2:ℝ)^n
  have hN : N≠0 := by dsimp [N]; positivity
  have hcard : (Fintype.card (Finset (Fin n)):ℝ)=N := by simp [N]
  have hexp (w : Cube n → Bool) : quantumKappa w^2=N^2*
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        (fourier (fun x => fairSign (w x)) S)^4*(fourier (fun x => fairSign (w x)) T)^4 := by
    have hs : (∑ S : Finset (Fin n), (fourier (fun x => fairSign (w x)) S)^4)^2 =
        ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
          (fourier (fun x => fairSign (w x)) S)^4*(fourier (fun x => fairSign (w x)) T)^4 := by
      rw [pow_two,Finset.sum_mul_sum]
    unfold quantumKappa
    rw [mul_pow,hs]
  simp_rw [hexp]
  rw [signMoment_average_mul]
  simp_rw [uniformAverage_sum, fourier_fourth_product_moment]
  have hrow (S : Finset (Fin n)) :
      (∑ T : Finset (Fin n), if S=T then diagonalCoefficientMoment n else distinctCoefficientMoment n)=
        diagonalCoefficientMoment n+(N-1)*distinctCoefficientMoment n := by
    have he (T : Finset (Fin n)) :
        (if S=T then diagonalCoefficientMoment n else distinctCoefficientMoment n)=
          distinctCoefficientMoment n+(if S=T then diagonalCoefficientMoment n-distinctCoefficientMoment n else 0) := by
      by_cases h : S=T <;> simp [h] <;> ring
    simp_rw [he]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard]
    simp
    ring
  simp_rw [hrow]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard]
  change N^2*(N*(diagonalCoefficientMoment n+(N-1)*distinctCoefficientMoment n)) =
    (3-2/N)^2+24*N*(N-1)*(N-2)/N^4
  unfold diagonalCoefficientMoment distinctCoefficientMoment
  change N^2*(N*((105*N^4-420*N^3+588*N^2-272*N)/N^8+
    (N-1)*((9*N^4-84*N^3+268*N^2-272*N)/N^8))) = _
  field_simp
  ring

/-- The manuscript's explicit fourth-moment variance formula, derived through
actual eighth moments of sign sums on two independent half-blocks. -/
theorem quantumKappa_variance (n : ℕ) :
    uniformAverage (fun w : Cube n → Bool => (quantumKappa w-(3-2/(2:ℝ)^n))^2)=
      24*(2:ℝ)^n*((2:ℝ)^n-1)*((2:ℝ)^n-2)/((2:ℝ)^n)^4 := by
  let m := 3-2/(2:ℝ)^n
  have he (w : Cube n → Bool) : (quantumKappa w-m)^2=
      quantumKappa w^2-(2*m)*quantumKappa w+m^2 := by ring
  change uniformAverage (fun w : Cube n → Bool => (quantumKappa w-m)^2)=_
  simp_rw [he]
  rw [uniformAverage_add,uniformAverage_sub,signMoment_average_mul,uniformAverage_const,
    quantumKappa_second_moment,quantumKappa_expectation]
  dsimp [m]
  ring

#print axioms quantumKappa_variance
end AiMath.Quantum
