module

public import AiMath.QuantumQueryBentClassSums
public import AiMath.QuantumQueryBentSumBound
public import AiMath.QuantumParallelFourierBias

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators symmDiff
open Matrix

noncomputable def parityClassVector {n q : ℕ} (u : RetainedFourier n q→ℝ)
    (A : Finset (Cube n)) : RetainedFourier n q→ℝ :=
  ∑x∈A,walsh Finset.univ x •canonicalParallelState q u x

 theorem retained_ne_univ {n q : ℕ} (hq : q<n) (S : RetainedFourier n q) :
    S.val≠Finset.univ := by
  have hh : S.val.card≤q := by simpa [cutoff] using S.property
  intro he
  rw [he,Finset.card_univ,Fintype.card_fin] at hh
  omega

 theorem parityClassVector_coordinate {n q : ℕ} (hq : q<n)
    (u : RetainedFourier n q→ℝ) (f : Cube n→Bool) (S : RetainedFourier n q) :
    parityClassVector u (positiveSignClass f) S=
      u S*((2:ℝ)^n/2)*fourier (fun x=>bitSign (f x)) (Finset.univ ∆ S.val) := by
  simp only [parityClassVector,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,canonicalParallelState]
  calc
    _ = u S*∑x∈positiveSignClass f,walsh Finset.univ x*walsh S.val x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = _ := by rw [bent_class_coefficient f S.val (retained_ne_univ hq S)]; ring

 theorem parityClassVector_total_zero {n q : ℕ} (hq : q<n)
    (u : RetainedFourier n q→ℝ) :
    parityClassVector u Finset.univ=0 := by
  ext S
  simp only [parityClassVector,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,canonicalParallelState,Pi.zero_apply]
  calc
    _ = u S*∑x,walsh Finset.univ x*walsh S.val x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = 0 := by rw [walsh_orthogonality,if_neg (Ne.symm (retained_ne_univ hq S)),mul_zero]

 theorem parityClassVector_complement {n q : ℕ} (hq : q<n)
    (u : RetainedFourier n q→ℝ) (A : Finset (Cube n)) :
    parityClassVector u Aᶜ= -parityClassVector u A := by
  have hh := Finset.sum_add_sum_compl A
    (fun x=>walsh Finset.univ x •canonicalParallelState q u x)
  change parityClassVector u A+parityClassVector u Aᶜ=parityClassVector u Finset.univ at hh
  rw [parityClassVector_total_zero hq u] at hh
  exact eq_neg_of_add_eq_zero_right hh

 theorem parityClassVector_norm_square {n q : ℕ} (hq : q<n)
    (u : RetainedFourier n q→ℝ) (hunit : ∑S,(u S)^2=1) (f : Cube n→Bool)
    (hflat : ∀S,(fourier (fun x=>bitSign (f x)) S)^2=1/(2:ℝ)^n) :
    parityClassVector u (positiveSignClass f) ⬝ᵥparityClassVector u (positiveSignClass f)=(2:ℝ)^n/4 := by
  have hN : (2:ℝ)^n≠0 := by positivity
  have hp (S : RetainedFourier n q) :
      (parityClassVector u (positiveSignClass f) S)^2=(u S)^2*((2:ℝ)^n/4) := by
    rw [parityClassVector_coordinate hq, mul_pow,mul_pow,hflat]
    field_simp [hN]
    <;> ring
  simp only [dotProduct,←pow_two,hp]
  rw [←Finset.sum_mul,hunit,one_mul]

#print axioms parityClassVector_norm_square
end AiMath.Quantum
