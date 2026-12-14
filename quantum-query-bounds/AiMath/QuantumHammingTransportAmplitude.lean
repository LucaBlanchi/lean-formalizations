module

public import AiMath.QuantumHammingConsistencyThirdDerivatives
public import AiMath.QuantumHammingConsistencySmooth

@[expose] public section

set_option maxHeartbeats 600000
namespace AiMath.Quantum.Hamming
open Filter Topology
noncomputable section

def transportAmplitude (n b x : ℝ) : ℝ := 1/Real.sqrt (beta n b x)

private theorem interior_nhds {n b x : ℝ} (hb : |b| < n-2*x) :
    ∀ᶠ y : ℝ in 𝓝 x, 0<n-2*y ∧ |b|<n-2*y := by
  have hc : Continuous (fun y : ℝ => n-2*y) := continuous_const.sub (continuous_const.mul continuous_id)
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hb] with y hy
  exact ⟨(abs_nonneg b).trans_lt hy,hy⟩

theorem contDiffAt_transportAmplitude {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    ContDiffAt ℝ ⊤ (transportAmplitude n b) x := by
  have hp := beta_pos hr hb
  exact contDiffAt_const.div ((contDiffAt_beta hr hb).sqrt hp.ne') (Real.sqrt_pos.2 hp).ne'

theorem hasDerivAt_transportAmplitude {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    HasDerivAt (transportAmplitude n b)
      (-deriv (beta n b) x/(2*beta n b x*Real.sqrt (beta n b x))) x := by
  have hp := beta_pos hr hb
  have hs := Real.sqrt_pos.2 hp
  have hB := (hasDerivAt_beta hr hb).differentiableAt.hasDerivAt
  have h := (hasDerivAt_const x (1:ℝ)).div (hB.sqrt hp.ne') hs.ne'
  convert h using 1
  · rfl
  · try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.neg_apply,Function.comp_apply]
    have he := Real.sq_sqrt hp.le
    generalize Real.sqrt (beta n b x)=s at *
    rw [← he]
    field_simp [hs.ne'] <;> ring

theorem hasDerivAt_deriv_transportAmplitude {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    HasDerivAt (deriv (transportAmplitude n b))
      ((3*(deriv (beta n b) x)^2/(4*(beta n b x)^2) -
          deriv (deriv (beta n b)) x/(2*beta n b x))/Real.sqrt (beta n b x)) x := by
  have hp := beta_pos hr hb
  have hs := Real.sqrt_pos.2 hp
  have hB := (hasDerivAt_beta hr hb).differentiableAt.hasDerivAt
  have hB1 := (hasDerivAt_deriv_beta hr hb).differentiableAt.hasDerivAt
  have hS := hB.sqrt hp.ne'
  have hd := (hB.const_mul 2).mul hS
  have hh := hB1.neg.div hd (by
    change 2*beta n b x*Real.sqrt (beta n b x) ≠ 0
    positivity)
  have heq : deriv (transportAmplitude n b) =ᶠ[𝓝 x]
      (fun y => -deriv (beta n b) y/(2*beta n b y*Real.sqrt (beta n b y))) := by
    filter_upwards [interior_nhds hb] with y hy
    exact (hasDerivAt_transportAmplitude hy.1 hy.2).deriv
  have h := hh.congr_of_eventuallyEq heq
  convert h using 1
  · try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.neg_apply,Function.comp_apply]
    have he := Real.sq_sqrt hp.le
    generalize Real.sqrt (beta n b x)=s at *
    rw [← he]
    field_simp [hs.ne'] <;> ring

theorem hasDerivAt_deriv_two_transportAmplitude {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    HasDerivAt (deriv (deriv (transportAmplitude n b)))
      ((-15*(deriv (beta n b) x)^3/(8*(beta n b x)^3) +
          9*deriv (beta n b) x*deriv (deriv (beta n b)) x/(4*(beta n b x)^2) -
          deriv (deriv (deriv (beta n b))) x/(2*beta n b x))/Real.sqrt (beta n b x)) x := by
  have hp := beta_pos hr hb
  have hs := Real.sqrt_pos.2 hp
  have hB := (hasDerivAt_beta hr hb).differentiableAt.hasDerivAt
  have hB1 := (hasDerivAt_deriv_beta hr hb).differentiableAt.hasDerivAt
  have hB2 := (hasDerivAt_deriv_two_beta hr hb).differentiableAt.hasDerivAt
  have hS := hB.sqrt hp.ne'
  have h1 := ((hB1.pow 2).const_mul 3).div ((hB.pow 2).const_mul 4) (by
    change 4*(beta n b x)^2 ≠ 0
    positivity)
  have h2 := hB2.div (hB.const_mul 2) (by positivity)
  have hh := (h1.sub h2).div hS hs.ne'
  have heq : deriv (deriv (transportAmplitude n b)) =ᶠ[𝓝 x]
      (fun y => (3*(deriv (beta n b) y)^2/(4*(beta n b y)^2) -
        deriv (deriv (beta n b)) y/(2*beta n b y))/Real.sqrt (beta n b y)) := by
    filter_upwards [interior_nhds hb] with y hy
    exact (hasDerivAt_deriv_transportAmplitude hy.1 hy.2).deriv
  have h := hh.congr_of_eventuallyEq heq
  convert h using 1
  · try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.neg_apply,Function.comp_apply]
    have he := Real.sq_sqrt hp.le
    generalize Real.sqrt (beta n b x)=s at *
    rw [← he]
    field_simp [hs.ne'] <;> ring

#print axioms hasDerivAt_transportAmplitude
#print axioms hasDerivAt_deriv_transportAmplitude
#print axioms hasDerivAt_deriv_two_transportAmplitude
end
end AiMath.Quantum.Hamming
