module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Littlewood

theorem log_one_sub_cubic_error {u : ℝ} (hu : |u|≤1/2) :
    |Real.log (1-u)+u+u^2/2+u^3/3|≤2*u^4 := by
  have hlt : |u|<1 := by linarith
  have hden : 0<1-|u| := by linarith
  have h := Real.abs_log_sub_add_sum_range_le hlt 3
  norm_num [Finset.sum_range_succ] at h
  have hu4 : |u|^4=u^4 := by
    simp only [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs]
  have hb : |u|^4/(1-|u|)≤2*u^4 := by
    rw [hu4]
    apply (div_le_iff₀ hden).mpr
    calc
      _ = (2*u^4)*(1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  convert h.trans hb using 1
  congr 1
  ring

/-- The quadratic entropy approximation with a uniform quartic remainder. -/
theorem symmetric_binomial_entropy_error {u : ℝ} (hu : |u|≤1/2) :
    |(1+u)*Real.log (1+u)+(1-u)*Real.log (1-u)-u^2|≤5*u^4 := by
  let Rp := Real.log (1+u)-u+u^2/2-u^3/3
  let Rm := Real.log (1-u)+u+u^2/2+u^3/3
  have hp : |Rp|≤2*u^4 := by
    have hh := log_one_sub_cubic_error (u:= -u) (by simpa only [abs_neg] using hu)
    have he : Real.log (1-(-u))+(-u)+(-u)^2/2+(-u)^3/3=Rp := by
      dsimp [Rp]
      rw [sub_neg_eq_add]
      ring
    rw [he,show (-u)^4=u^4 by ring] at hh
    exact hh
  have hm : |Rm|≤2*u^4 := log_one_sub_cubic_error hu
  have hpos : 0≤1+u ∧ 0≤1-u := by
    have hh := abs_le.mp hu
    constructor <;> linarith
  have he : (1+u)*Real.log (1+u)+(1-u)*Real.log (1-u)-u^2=
      (1+u)*Rp+(1-u)*Rm+(2/3:ℝ)*u^4 := by dsimp [Rp,Rm]; ring
  rw [he]
  calc
    _ ≤ |(1+u)*Rp|+|(1-u)*Rm|+|(2/3:ℝ)*u^4| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
    _ = (1+u)*|Rp|+(1-u)*|Rm|+(2/3:ℝ)*u^4 := by
      rw [abs_mul,abs_mul,abs_of_nonneg hpos.1,abs_of_nonneg hpos.2,
        abs_of_nonneg (by positivity : 0≤(2/3:ℝ)*u^4)]
    _ ≤ (1+u)*(2*u^4)+(1-u)*(2*u^4)+(2/3:ℝ)*u^4 := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hp hpos.1)
        (mul_le_mul_of_nonneg_left hm hpos.2)) (le_refl _)
    _ ≤ _ := by
      have hh : 0≤u^4 := by positivity
      nlinarith

theorem log_one_sub_square_bound {u : ℝ} (hu : |u|≤1/2) :
    |Real.log (1-u^2)|≤2*u^2 := by
  have hu2 : u^2≤1/4 := by nlinarith [sq_abs u,abs_nonneg u]
  have hlt : |u^2|<1 := by rw [abs_of_nonneg (sq_nonneg u)]; linarith
  have hh := Real.abs_log_sub_add_sum_range_le hlt 0
  simp only [Finset.range_zero,Finset.sum_empty,zero_add,zero_add, pow_one,
    abs_of_nonneg (sq_nonneg u)] at hh
  apply hh.trans
  apply (div_le_iff₀ (by linarith : 0<1-u^2)).mpr
  nlinarith [sq_nonneg u]

#print axioms symmetric_binomial_entropy_error
#print axioms log_one_sub_square_bound
end AiMath.Littlewood
