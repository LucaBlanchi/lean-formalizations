module

public import AiMath.QuantumHammingConsistencyRotation

@[expose] public section

namespace AiMath.Quantum.Hamming
open Filter Topology

private theorem interior_nhds {n b x : ℝ} (hb : |b|<n-2*x) :
    ∀ᶠ y : ℝ in 𝓝 x, 0<n-2*y ∧ |b|<n-2*y := by
  have hc : Continuous (fun y : ℝ => n-2*y) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hd : {y : ℝ | |b|<n-2*y} ∈ 𝓝 x := (isOpen_lt continuous_const hc).mem_nhds hb
  filter_upwards [hd] with y hy
  exact ⟨(abs_nonneg b).trans_lt hy,hy⟩

/-- Source mu''=2a' beta-4a² mu, for the actual rational coefficient. -/
theorem hasDerivAt_deriv_mu {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    HasDerivAt (deriv (mu n b))
      (2*rotationRatePrime n b x*beta n b x-
        4*(rotationRate n b x)^2*mu n b x) x := by
  have hh := ((hasDerivAt_rotationRate hr hb).const_mul 2).mul
    (hasDerivAt_beta_rotation hr hb)
  have heq : deriv (mu n b) =ᶠ[𝓝 x] (fun y => 2*rotationRate n b y*beta n b y) := by
    filter_upwards [interior_nhds hb] with y hy
    exact (hasDerivAt_mu_rotation hy.1 hy.2).deriv
  have hg := hh.congr_of_eventuallyEq heq
  convert hg using 1 <;> first | rfl | ring

/-- Source beta''=-2a' mu-4a² beta, with no derivative relation assumed. -/
theorem hasDerivAt_deriv_beta {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    HasDerivAt (deriv (beta n b))
      (-2*rotationRatePrime n b x*mu n b x-
        4*(rotationRate n b x)^2*beta n b x) x := by
  have hh := ((hasDerivAt_rotationRate hr hb).const_mul (-2)).mul
    (hasDerivAt_mu_rotation hr hb)
  have heq : deriv (beta n b) =ᶠ[𝓝 x] (fun y => -2*rotationRate n b y*mu n b y) := by
    filter_upwards [interior_nhds hb] with y hy
    exact (hasDerivAt_beta_rotation hy.1 hy.2).deriv
  have hg := hh.congr_of_eventuallyEq heq
  convert hg using 1 <;> first | rfl | ring

#print axioms hasDerivAt_deriv_mu
#print axioms hasDerivAt_deriv_beta

end AiMath.Quantum.Hamming
