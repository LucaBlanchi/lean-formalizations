module

public import AiMath.QuantumHammingConsistencyThirdBounds

@[expose] public section

namespace AiMath.Quantum.Hamming
open Filter Topology
noncomputable section

def angularLogRate (n b x : ℝ) : ℝ :=
  4/(n-2*x)-deriv (beta n b) x/beta n b x

def angularLogRatePrime (n b x : ℝ) : ℝ :=
  8/(n-2*x)^2-deriv (deriv (beta n b)) x/beta n b x+
    (deriv (beta n b) x/beta n b x)^2

def angularSecond (n b x : ℝ) : ℝ :=
  rotationRate n b x*((angularLogRate n b x)^2+angularLogRatePrime n b x)

theorem rotationRatePrime_eq_logRate {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    rotationRatePrime n b x=rotationRate n b x*angularLogRate n b x := by
  dsimp [angularLogRate]
  rw [(hasDerivAt_beta_rotation hr hb).deriv]
  dsimp [rotationRatePrime,rotationRate,mu]
  field_simp [hr.ne',(beta_pos hr hb).ne'] <;> ring

theorem hasDerivAt_angularLogRate {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    HasDerivAt (angularLogRate n b) (angularLogRatePrime n b x) x := by
  have hR : HasDerivAt (fun y : ℝ => n-2*y) (-2) x := by
    convert (hasDerivAt_const x n).sub ((hasDerivAt_id x).const_mul 2) using 1
    · ext y; simp [mul_comm]
    · ring
  have hB : HasDerivAt (beta n b) (deriv (beta n b) x) x := by
    convert hasDerivAt_beta_rotation hr hb using 1
    exact (hasDerivAt_beta_rotation hr hb).deriv
  have hB2 : HasDerivAt (deriv (beta n b)) (deriv (deriv (beta n b)) x) x := by
    convert hasDerivAt_deriv_beta hr hb using 1
    exact (hasDerivAt_deriv_beta hr hb).deriv
  have hh := ((hasDerivAt_const x (4:ℝ)).div hR hr.ne').sub
    (hB2.div hB (beta_pos hr hb).ne')
  convert hh using 1 <;> first | rfl |
    (dsimp [angularLogRatePrime]; field_simp [hr.ne',(beta_pos hr hb).ne'] <;> ring)

private theorem interior_nhds {n b x : ℝ} (hb : |b|<n-2*x) :
    ∀ᶠ y : ℝ in 𝓝 x, 0<n-2*y ∧ |b|<n-2*y := by
  have hc : Continuous (fun y : ℝ => n-2*y) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hd : {y : ℝ | |b|<n-2*y} ∈ 𝓝 x := (isOpen_lt continuous_const hc).mem_nhds hb
  filter_upwards [hd] with y hy
  exact ⟨(abs_nonneg b).trans_lt hy,hy⟩

theorem hasDerivAt_deriv_rotationRate {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    HasDerivAt (deriv (rotationRate n b)) (angularSecond n b x) x := by
  have hh := (hasDerivAt_rotationRate hr hb).mul (hasDerivAt_angularLogRate hr hb)
  have heq : deriv (rotationRate n b) =ᶠ[𝓝 x]
      (fun y => rotationRate n b y*angularLogRate n b y) := by
    filter_upwards [interior_nhds hb] with y hy
    exact ((hasDerivAt_rotationRate hy.1 hy.2).deriv).trans
      (rotationRatePrime_eq_logRate hy.1 hy.2)
  have hg := hh.congr_of_eventuallyEq heq
  convert hg using 1
  dsimp [angularSecond]
  rw [rotationRatePrime_eq_logRate hr hb]
  ring

theorem hasDerivAt_rotationRatePrime {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    HasDerivAt (rotationRatePrime n b) (angularSecond n b x) x := by
  apply (hasDerivAt_deriv_rotationRate hr hb).congr_of_eventuallyEq
  filter_upwards [interior_nhds hb] with y hy
  exact (hasDerivAt_rotationRate hy.1 hy.2).deriv.symm

#print axioms hasDerivAt_angularLogRate
#print axioms hasDerivAt_deriv_rotationRate
#print axioms hasDerivAt_rotationRatePrime

end
end AiMath.Quantum.Hamming
