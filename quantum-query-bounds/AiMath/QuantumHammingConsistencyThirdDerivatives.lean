module

public import AiMath.QuantumHammingConsistencyCurvature

@[expose] public section

set_option maxHeartbeats 600000

namespace AiMath.Quantum.Hamming
open Filter Topology
noncomputable section

private theorem interior_nhds {n b x : ℝ} (hb : |b|<n-2*x) :
    ∀ᶠ y : ℝ in 𝓝 x, 0<n-2*y ∧ |b|<n-2*y := by
  have hc : Continuous (fun y : ℝ => n-2*y) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hd : {y : ℝ | |b|<n-2*y} ∈ 𝓝 x := (isOpen_lt continuous_const hc).mem_nhds hb
  filter_upwards [hd] with y hy
  exact ⟨(abs_nonneg b).trans_lt hy,hy⟩

theorem beta_deriv_two_formula {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    deriv (deriv (beta n b)) x=
      (-12*b^2)/(beta n b x*(n-2*x)^4)+
        (-4*b^4)/((beta n b x)^3*(n-2*x)^6) := by
  rw [beta_deriv_two_scaled hr hb]
  dsimp [mu]
  field_simp [hr.ne',(beta_pos hr hb).ne'] <;> ring

theorem mu_deriv_two_formula {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    deriv (deriv (mu n b)) x=8*b/(n-2*x)^3 := by
  rw [mu_deriv_two_scaled hr hb]
  dsimp [mu]
  field_simp [hr.ne'] <;> ring

def betaThirdFormula (n b x : ℝ) : ℝ :=
  (-96*b^2)/(beta n b x*(n-2*x)^5)+
    (-72*b^4)/((beta n b x)^3*(n-2*x)^7)+
    (-24*b^6)/((beta n b x)^5*(n-2*x)^9)

/-- Actual third derivative, obtained by differentiating the actual
second derivative on an open interior neighbourhood. -/
theorem hasDerivAt_deriv_two_beta {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    HasDerivAt (deriv (deriv (beta n b))) (betaThirdFormula n b x) x := by
  have hB := beta_pos hr hb
  have hR : HasDerivAt (fun y : ℝ => n-2*y) (-2) x := by
    convert (hasDerivAt_const x n).sub ((hasDerivAt_id x).const_mul 2) using 1
    · ext y; simp [mul_comm]
    · ring
  have hB1 : HasDerivAt (beta n b) (-2*b^2/(beta n b x*(n-2*x)^3)) x := by
    convert hasDerivAt_beta_rotation hr hb using 1
    dsimp [rotationRate,mu]
    field_simp [hr.ne',hB.ne'] <;> ring
  have hd1 := hB1.mul (hR.pow 4)
  have hd2 := (hB1.pow 3).mul (hR.pow 6)
  have h1 := (hasDerivAt_const x (-12*b^2)).div hd1
    (mul_ne_zero hB.ne' (pow_ne_zero 4 hr.ne'))
  have h2 := (hasDerivAt_const x (-4*b^4)).div hd2
    (mul_ne_zero (pow_ne_zero 3 hB.ne') (pow_ne_zero 6 hr.ne'))
  have hh := h1.add h2
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply,zero_mul,zero_sub] at hh
  have ht : HasDerivAt
      (fun y : ℝ => (-12*b^2)/(beta n b y*(n-2*y)^4)+
        (-4*b^4)/((beta n b y)^3*(n-2*y)^6)) (betaThirdFormula n b x) x := by
    convert hh using 1 <;> first | rfl |
      (dsimp [betaThirdFormula]; field_simp [hr.ne',hB.ne'] <;> ring)
  apply ht.congr_of_eventuallyEq
  filter_upwards [interior_nhds hb] with y hy
  exact beta_deriv_two_formula hy.1 hy.2

theorem hasDerivAt_deriv_two_mu {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    HasDerivAt (deriv (deriv (mu n b))) (48*b/(n-2*x)^4) x := by
  have hR : HasDerivAt (fun y : ℝ => n-2*y) (-2) x := by
    convert (hasDerivAt_const x n).sub ((hasDerivAt_id x).const_mul 2) using 1
    · ext y; simp [mul_comm]
    · ring
  have hh := (hasDerivAt_const x (8*b)).div (hR.pow 3) (pow_ne_zero 3 hr.ne')
  simp only [Pi.pow_apply] at hh
  have ht : HasDerivAt (fun y : ℝ => 8*b/(n-2*y)^3) (48*b/(n-2*x)^4) x := by
    convert hh using 1 <;> first | rfl | (field_simp [hr.ne'] <;> ring)
  apply ht.congr_of_eventuallyEq
  filter_upwards [interior_nhds hb] with y hy
  exact mu_deriv_two_formula hy.1 hy.2

#print axioms hasDerivAt_deriv_two_beta
#print axioms hasDerivAt_deriv_two_mu

end
end AiMath.Quantum.Hamming
