module

public import AiMath.LittlewoodBranchParameters

@[expose] public section

namespace AiMath.Littlewood
open scoped Classical

theorem three_quarters_pow_exp (m : ℕ) :
    (3/4:ℝ)^m≤Real.exp (-(m:ℝ)/4) := by
  have h : (3/4:ℝ)≤Real.exp (-(1/4:ℝ)) := by
    have he := Real.add_one_le_exp (-(1/4:ℝ))
    linarith
  calc
    _ ≤ (Real.exp (-(1/4:ℝ)))^m := pow_le_pow_left₀ (by norm_num) h m
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem one_half_pow_exp (m : ℕ) :
    (1/2:ℝ)^m≤Real.exp (-(m:ℝ)/2) := by
  have h : (1/2:ℝ)≤Real.exp (-(1/2:ℝ)) := by
    have he := Real.add_one_le_exp (-(1/2:ℝ))
    linarith
  calc
    _ ≤ (Real.exp (-(1/2:ℝ)))^m := pow_le_pow_left₀ (by norm_num) h m
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

namespace UniformBranchParameters
variable {σ : ℝ} (p : UniformBranchParameters σ)

/-- The complete prescription count is absorbed by the dense reveal loss,
using one fixed rate for every factor of degree at least alpha*N. -/
theorem dense_prescription_rate (N d : ℕ) (hN : 1≤N) (hscale : 16≤p.alpha*N)
    (hd : p.alpha*N≤d) :
    (Nat.card {w : WindowPrescription N // (windowExceptionSet w).card≤⌊p.eta*N⌋₊}:ℝ)*
      (3/4:ℝ)^((d-1)/2-⌊p.eta*N⌋₊) ≤ Real.exp (-p.alpha*N/32) := by
  have hcount := p.entropy N ⌊p.eta*N⌋₊ hN
    (Nat.floor_le (show 0≤p.eta*(N:ℝ) from mul_nonneg p.eta_pos.le (Nat.cast_nonneg N)))
  have hbudget := p.dense_reveal_budget N d hscale hd
  have hε := mul_le_mul_of_nonneg_right p.epsilon_le_alpha (Nat.cast_nonneg N)
  calc
    _ ≤ Real.exp (p.epsilon*N)*Real.exp (-((((d-1)/2-⌊p.eta*N⌋₊:ℕ):ℝ))/4) :=
      mul_le_mul hcount (three_quarters_pow_exp _) (by positivity) (by positivity)
    _ ≤ _ := by rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith

/-- The random high-activity estimate survives the union over all possible
prescriptions, including all four residue arrays. -/
theorem small_prescription_rate (N : ℕ) (hN : 1≤N) :
    (Nat.card {w : WindowPrescription N // (windowExceptionSet w).card≤⌊p.eta*N⌋₊}:ℝ)*
      (1/2:ℝ)^⌈p.tau*N⌉₊ ≤ Real.exp (-p.alpha*N/32) := by
  have hcount := p.entropy N ⌊p.eta*N⌋₊ hN
    (Nat.floor_le (show 0≤p.eta*(N:ℝ) from mul_nonneg p.eta_pos.le (Nat.cast_nonneg N)))
  have hr := Nat.le_ceil (p.tau*(N:ℝ))
  have hε := mul_le_mul_of_nonneg_right p.epsilon_le_tau (Nat.cast_nonneg N)
  rw [p.tau_eq] at hr hε
  calc
    _ ≤ Real.exp (p.epsilon*N)*Real.exp (-(⌈p.tau*N⌉₊:ℝ)/2) :=
      mul_le_mul hcount (one_half_pow_exp _) (by positivity) (by positivity)
    _ ≤ _ := by rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; rw [p.tau_eq]; nlinarith

end UniformBranchParameters
#print axioms UniformBranchParameters.dense_prescription_rate
#print axioms UniformBranchParameters.small_prescription_rate
end AiMath.Littlewood
