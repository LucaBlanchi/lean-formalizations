module

public import AiMath.QuantumHammingConsistencyError
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

def interiorGap (n b x : ℝ) : ℝ := (n-2*x-|b|)/2

theorem interiorGap_pos {n b x : ℝ} (hb : |b|<n-2*x) : 0 < interiorGap n b x := by
  dsimp [interiorGap]
  linarith

/-- Exact quantitative clearance inequality for the actual speed. -/
theorem radius_mul_beta_sq_ge_gap {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    2*interiorGap n b x≤(n-2*x)*(beta n b x)^2 := by
  let r := n-2*x
  let d := |b|
  have hrp : 0<r := hr
  have hrd : 0<r-d := sub_pos.mpr hb
  have hm : mu n b x*r=b := by
    dsimp [mu,r]
    exact div_mul_cancel₀ _ hr.ne'
  have hbsq : b^2=(mu n b x)^2*r^2 := by
    calc
      _ = (mu n b x*r)^2 := congrArg (fun z : ℝ => z^2) hm.symm
      _ = _ := by ring
  have hn : (beta n b x)^2*r^2+b^2=r^2 := by
    calc
      _ = ((beta n b x)^2+(mu n b x)^2)*r^2 := by rw [hbsq]; ring
      _ = _ := by rw [beta_sq_add_mu_sq hr hb]; ring
  have hd : d^2=b^2 := sq_abs b
  have he : r*(r*(beta n b x)^2-(r-d))=d*(r-d) := by nlinarith only [hn,hd]
  have hp : 0≤r*(r*(beta n b x)^2-(r-d)) := by
    rw [he]
    exact mul_nonneg (abs_nonneg b) hrd.le
  have hinner : 0≤r*(beta n b x)^2-(r-d) := by
    by_contra hh
    have hneg : r*(beta n b x)^2-(r-d)<0 := lt_of_not_ge hh
    have := mul_neg_of_pos_of_neg hrp hneg
    linarith
  dsimp [interiorGap]
  change _≤r*(beta n b x)^2
  dsimp [r,d] at hinner
  linarith

theorem radius_mul_beta_ge_gap {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    2*interiorGap n b x≤(n-2*x)*beta n b x := by
  have hB := beta_pos hr hb
  have hB1 := beta_le_one hr hb
  have hs : (beta n b x)^2≤beta n b x := by nlinarith
  exact (radius_mul_beta_sq_ge_gap hr hb).trans (mul_le_mul_of_nonneg_left hs hr.le)

theorem inverse_speed_radius_le_gap {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    1/((n-2*x)*(beta n b x)^2)≤1/(2*interiorGap n b x) := by
  have hδ := interiorGap_pos hb
  have hB := beta_pos hr hb
  apply (div_le_div_iff₀ (mul_pos hr (sq_pos_of_pos hB)) (by positivity)).2
  simpa only [one_mul] using radius_mul_beta_sq_ge_gap hr hb

theorem rotationRate_abs_le_gap {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    |rotationRate n b x|≤beta n b x/(2*interiorGap n b x) := by
  have hB := beta_pos hr hb
  have hM := (mu_abs_lt_one hr hb).le
  have ha : |rotationRate n b x|=
      |mu n b x| *beta n b x*(1/((n-2*x)*(beta n b x)^2)) := by
    dsimp [rotationRate,mu]
    rw [abs_div,abs_mul,abs_pow,abs_of_pos hr,abs_of_pos hB,
      abs_div,abs_of_pos hr]
    field_simp [hr.ne',hB.ne']
  rw [ha]
  calc
    _ ≤ beta n b x*(1/((n-2*x)*(beta n b x)^2)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hM hB.le
    _ ≤ beta n b x*(1/(2*interiorGap n b x)) :=
      mul_le_mul_of_nonneg_left (inverse_speed_radius_le_gap hr hb) hB.le
    _ = _ := by ring

/-- Actual first spatial derivative bound, retaining the crucial speed
factor even close to the wall. -/
theorem beta_deriv_abs_le_gap {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    |deriv (beta n b) x|≤beta n b x/interiorGap n b x := by
  have ha := rotationRate_abs_le_gap hr hb
  have hM := (mu_abs_lt_one hr hb).le
  have hm := mul_le_mul_of_nonneg_left hM (abs_nonneg (rotationRate n b x))
  rw [(hasDerivAt_beta_rotation hr hb).deriv]
  have hnorm : |-2*rotationRate n b x*mu n b x|=
      2*|rotationRate n b x| *|mu n b x| := by simp [abs_mul]
  rw [hnorm]
  calc
    _ ≤ 2*(beta n b x/(2*interiorGap n b x)) := by nlinarith
    _ = _ := by field_simp [(interiorGap_pos hb).ne']

theorem mu_deriv_abs_le_gap {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    |deriv (mu n b) x|≤beta n b x/interiorGap n b x := by
  have ha := rotationRate_abs_le_gap hr hb
  have hB := beta_pos hr hb
  have hB1 := beta_le_one hr hb
  have hm := mul_le_mul_of_nonneg_left hB1 (abs_nonneg (rotationRate n b x))
  rw [(hasDerivAt_mu_rotation hr hb).deriv]
  have hnorm : |2*rotationRate n b x*beta n b x|=
      2*|rotationRate n b x| *beta n b x := by simp [abs_mul,abs_of_pos hB]
  rw [hnorm]
  calc
    _ ≤ 2*(beta n b x/(2*interiorGap n b x)) := by nlinarith
    _ = _ := by field_simp [(interiorGap_pos hb).ne']

theorem first_coefficient_derivative_bound {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    |deriv (beta n b) x|+|deriv (mu n b) x|≤2*beta n b x/interiorGap n b x := by
  have hB := beta_deriv_abs_le_gap hr hb
  have hM := mu_deriv_abs_le_gap hr hb
  calc
    _ ≤ beta n b x/interiorGap n b x+beta n b x/interiorGap n b x := add_le_add hB hM
    _ = _ := by ring

#print axioms first_coefficient_derivative_bound

end
end AiMath.Quantum.Hamming
