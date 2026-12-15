module

public import Matrices.UniformFiniteProduct

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain Finset Real
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

 theorem finite_norm_square_sum_le (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∑ v ∈ S, 1/(v.asIdeal.absNorm:ℝ)^2 ≤
      (Module.finrank ℤ (𝓞 K):ℝ) * ∑' q : ℕ, 1/(q:ℝ)^2 := by
  let f (v : HeightOneSpectrum (𝓞 K)) := v.asIdeal.absNorm
  let b (q : ℕ) := 1/(q:ℝ)^2
  have hb : Summable b := Real.summable_one_div_nat_pow.mpr (by decide)
  rw [←sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem f hi)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb.sum_le_tsum (S.image f)
    (fun q _ => by positivity)) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro q _
  let t := S.filter (fun v => f v=q)
  have he (v) (hv : v∈t) : v.asIdeal.absNorm=q := (mem_filter.mp hv).2
  rw [sum_congr (s₂:=t) rfl (g:=fun _ => b q) (fun v hv => by rw [he v hv]),sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast additiveNorm_fiber t q he) (by positivity)

 theorem finite_norm_product_lower (a : ℕ) (ha : 2 ≤ a)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    exp (-2*(Module.finrank ℤ (𝓞 K):ℝ)*(∑' q : ℕ, 1/(q:ℝ)^2)) ≤
      ∏ v ∈ S, (1-1/(v.asIdeal.absNorm:ℝ)^a) := by
  have hcmp (v : HeightOneSpectrum (𝓞 K)) :
      1/(v.asIdeal.absNorm:ℝ)^a ≤ 1/(v.asIdeal.absNorm:ℝ)^2 := by
    have hq : (1:ℝ) < v.asIdeal.absNorm := by exact_mod_cast additiveNorm_gt v
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hq.le ha)
  have hsum : ∑ v ∈ S, 1/(v.asIdeal.absNorm:ℝ)^a ≤
      (Module.finrank ℤ (𝓞 K):ℝ) * ∑' q : ℕ, 1/(q:ℝ)^2 :=
    (sum_le_sum (fun v _ => hcmp v)).trans (finite_norm_square_sum_le S)
  refine (exp_le_exp.mpr (by nlinarith [hsum])).trans (product_one_sub_lower S _ ?_)
  intro v _
  have hq : (2:ℝ) ≤ v.asIdeal.absNorm := by
    exact_mod_cast (show 2 ≤ v.asIdeal.absNorm by have h := additiveNorm_gt v;omega)
  have hb : 1/(v.asIdeal.absNorm:ℝ)^2 ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  exact ⟨by positivity,(hcmp v).trans hb⟩

end
end Matrices
