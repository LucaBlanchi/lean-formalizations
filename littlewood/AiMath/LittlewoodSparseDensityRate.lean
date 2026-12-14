module

public import AiMath.LittlewoodSparseBinomialWeight
public import AiMath.LittlewoodSparseDensityCap

@[expose] public section

namespace AiMath.Littlewood
open scoped BigOperators Classical

/-- A finite bound for the precise binomial sum in Lemma 2.1, with explicit
dependence on the support density and no asymptotic hypotheses. -/
theorem sparseBinomialSum_density_bound (N : ℕ) {σ : ℝ} (hσ : 0<σ) (hσ1 : σ≤1) :
    sparseBinomialSum N (Nat.floor (σ*(N:ℝ)))≤
      Real.exp (3*σ+(N:ℝ)*(σ*(3+Real.log 2-(3/2:ℝ)*Real.log σ))) := by
  let S := Nat.floor (σ*(N:ℝ))
  let t := Real.sqrt σ
  let z := σ*t/2
  have ht : 0<t := Real.sqrt_pos.mpr hσ
  have ht1 : t≤1 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by simpa using hσ1⟩
  have hz0 : 0<z := by dsimp [z]; positivity
  have hz1 : z≤1 := by
    have hh := mul_le_mul hσ1 ht1 (by positivity) (by norm_num : (0:ℝ)≤1)
    dsimp [z]
    nlinarith
  have hSn : (S:ℝ)≤σ*(N:ℝ) := Nat.floor_le (by positivity)
  have hS : S≤N+1 := by
    have hn0 : (0:ℝ)≤N := by positivity
    have hh : (S:ℝ)≤(N:ℝ) := hSn.trans (by nlinarith)
    have : S≤N := by exact_mod_cast hh
    omega
  have hw := sparseBinomialSum_weighted N S hS σ t (2*σ*(N+1:ℝ)) hσ ht hz1
    (fun k hk => sparse_density_magnitude_cap N k hσ
      ((show (k:ℝ)≤S by exact_mod_cast hk).trans hSn))
  have hweighted : sparseBinomialSum N S*z^S≤Real.exp (3*σ*(N+1:ℝ)) := by
    calc
      _ ≤ Real.exp (2*σ*(N+1:ℝ))*(1+σ)^(N+1) := hw
      _ ≤ Real.exp (2*σ*(N+1:ℝ))*(Real.exp σ)^(N+1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp σ]) (N+1)) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add]; push_cast; congr 1; ring
  have hlogz : Real.log z=(3/2:ℝ)*Real.log σ-Real.log 2 := by
    dsimp [z,t]
    rw [Real.log_div (mul_ne_zero hσ.ne' ht.ne') (by norm_num),
      Real.log_mul hσ.ne' ht.ne',Real.log_sqrt hσ.le]
    ring
  have hzlog : Real.log z≤0 := Real.log_nonpos hz0.le hz1
  calc
    _ ≤ Real.exp (3*σ*(N+1:ℝ))/z^S := (le_div_iff₀ (pow_pos hz0 S)).mpr hweighted
    _ = Real.exp (3*σ*(N+1:ℝ)-(S:ℝ)*Real.log z) := by
      rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_log hz0]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonpos_right hSn hzlog
      rw [hlogz] at hh
      nlinarith

#print axioms sparseBinomialSum_density_bound
end AiMath.Littlewood
