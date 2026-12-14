module

public import AiMath.QuantumHammingTransportEquation
public import AiMath.QuantumHammingConsistencySecondCoin
public import AiMath.QuantumHammingConsistencySmooth

@[expose] public section

set_option maxHeartbeats 600000
namespace AiMath.Quantum.Hamming
open Filter Topology
noncomputable section

def transportCoordinate (n b t x : ℝ) : ℝ :=
  remainingTime |b| ((n-|b|)/2-x)+t

private theorem interior_nhds {n b x : ℝ} (hb : |b|<n-2*x) :
    ∀ᶠ y : ℝ in 𝓝 x, 0<n-2*y ∧ |b|<n-2*y := by
  have hc : Continuous (fun y : ℝ => n-2*y) := continuous_const.sub (continuous_const.mul continuous_id)
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hb] with y hy
  exact ⟨(abs_nonneg b).trans_lt hy,hy⟩

theorem contDiffAt_transportCoordinate {n b t x : ℝ} (hb : |b|<n-2*x) :
    ContDiffAt ℝ ⊤ (transportCoordinate n b t) x := by
  let w := (n-|b|)/2
  have hq : 0 < w-x := by dsimp [w]; linarith
  have hp : 0 < (w-x)*(w-x+|b|) := mul_pos hq (by linarith [abs_nonneg b])
  have hc : ContDiffAt ℝ ⊤ (fun y : ℝ => w-y) x := contDiffAt_const.sub contDiffAt_id
  change ContDiffAt ℝ ⊤
    (fun y : ℝ => Real.sqrt ((w-y)*(w-y+|b|))+t) x
  exact ((hc.mul (hc.add (contDiffAt_const :
    ContDiffAt ℝ ⊤ (fun _ : ℝ => |b|) x))).sqrt hp.ne').add
      (contDiffAt_const : ContDiffAt ℝ ⊤ (fun _ : ℝ => t) x)

theorem hasDerivAt_transportCoordinate {n b t x : ℝ} (hb : |b|<n-2*x) :
    HasDerivAt (transportCoordinate n b t) (-(1/beta n b x)) x :=
  (hasDerivAt_remainingCoordinate hb).add_const t

theorem hasDerivAt_deriv_transportCoordinate {n b t x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    HasDerivAt (deriv (transportCoordinate n b t))
      (deriv (beta n b) x/(beta n b x)^2) x := by
  have hp := beta_pos hr hb
  have hB := (hasDerivAt_beta hr hb).differentiableAt.hasDerivAt
  have hh := ((hasDerivAt_const x (1:ℝ)).div hB hp.ne').neg
  have heq : deriv (transportCoordinate n b t) =ᶠ[𝓝 x] (fun y => -(1/beta n b y)) := by
    filter_upwards [interior_nhds hb] with y hy
    exact (hasDerivAt_transportCoordinate hy.2).deriv
  have h := hh.congr_of_eventuallyEq heq
  convert h using 1
  · try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Function.comp_apply]
    field_simp [hp.ne'] <;> ring

theorem hasDerivAt_deriv_two_transportCoordinate {n b t x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    HasDerivAt (deriv (deriv (transportCoordinate n b t)))
      (deriv (deriv (beta n b)) x/(beta n b x)^2 -
        2*(deriv (beta n b) x)^2/(beta n b x)^3) x := by
  have hp := beta_pos hr hb
  have hB := (hasDerivAt_beta hr hb).differentiableAt.hasDerivAt
  have hB1 := (hasDerivAt_deriv_beta hr hb).differentiableAt.hasDerivAt
  have hh := hB1.div (hB.pow 2) (pow_ne_zero 2 hp.ne')
  have heq : deriv (deriv (transportCoordinate n b t)) =ᶠ[𝓝 x]
      (fun y => deriv (beta n b) y/(beta n b y)^2) := by
    filter_upwards [interior_nhds hb] with y hy
    exact (hasDerivAt_deriv_transportCoordinate hy.1 hy.2).deriv
  have h := hh.congr_of_eventuallyEq heq
  convert h using 1
  · try dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Function.comp_apply]
    field_simp [hp.ne'] <;> ring

#print axioms hasDerivAt_transportCoordinate
#print axioms hasDerivAt_deriv_transportCoordinate
#print axioms hasDerivAt_deriv_two_transportCoordinate
end
end AiMath.Quantum.Hamming
