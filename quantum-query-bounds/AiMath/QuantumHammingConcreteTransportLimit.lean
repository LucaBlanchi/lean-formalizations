module

public import AiMath.QuantumHammingConcreteTransport

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section
open Filter Topology
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

/-- The packet scale is chosen before the dimension and the coarse label.
The whole transport assertion concerns specified states under the already
constructed physical walk, with no imported counting-algorithm premise. -/
theorem eventual_concreteTransportDefect (alpha : ℝ) (ha : 0<alpha) (ha1 : alpha≤1)
    (ew : ℝ) (hew : 0<ew) :
    ∃ L : ℝ, 4≤L ∧ ∀ᶠ n : ℕ in atTop, ∀ bhat : ℝ,
      coarseBiasBound n bhat≤(1-alpha)*(n:ℝ) →
      concreteTransportDefect n
        (packetWidth L (cubeScale n) (coarseBiasBound n bhat)) bhat ew := by
  obtain ⟨C,hC,hfinite⟩ := concrete_transport_uniform_bound
  let K := 8/alpha+1
  let A := 288*localSpatialErrorConstant C K+localTimeErrorConstant C K
  have hCsp : 0≤localSpatialErrorConstant C K := by
    unfold localSpatialErrorConstant
    positivity
  have hCt : 0≤localTimeErrorConstant C K := by
    unfold localTimeErrorConstant
    positivity
  have hA : 0≤A := by dsimp [A]; positivity
  let L := 4+Real.sqrt (2*A/ew)
  have hL : 4≤L := by dsimp [L]; linarith [Real.sqrt_nonneg (2*A/ew)]
  have hLp : 0<L := by linarith only [hL]
  have hsq : 2*A/ew≤L^2 := by
    have hs := Real.sq_sqrt (show 0≤2*A/ew by positivity)
    have hp := Real.sqrt_nonneg (2*A/ew)
    dsimp [L]
    nlinarith only [hs,hp]
  have hAlarge : A/L^2≤ew/2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hLp)).2
    have hm := (div_le_iff₀ hew).1 hsq
    nlinarith only [hm]
  have hinv : Tendsto (fun n : ℕ => (cubeScale n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_cubeScale
  have hlog := tendsto_log_over_cubeScale.add (hinv.const_mul 4)
  have htail : Tendsto (fun n : ℕ =>
      16*localSpatialErrorConstant C K*(Real.log (n:ℝ)+4)/(L*cubeScale n)) atTop (𝓝 0) := by
    have hh := hlog.const_mul (16*localSpatialErrorConstant C K/L)
    simp only [mul_zero,add_zero] at hh
    convert hh using 1
    ext n
    ring
  have hsmall : ∀ᶠ n : ℕ in atTop,
      16*localSpatialErrorConstant C K*(Real.log (n:ℝ)+4)/(L*cubeScale n)<ew/2 :=
    (tendsto_order.1 htail).2 _ (by positivity)
  refine ⟨L,hL,?_⟩
  filter_upwards [eventual_uniform_packet_parameters ha ha1 hL,hsmall,
    eventually_ge_atTop (1:ℕ)] with n hnparam htailn hn
  intro bhat hD
  have hnpos : 0<n := by omega
  have hDlow : 4*(cubeScale n)^2≤coarseBiasBound n bhat := by
    unfold coarseBiasBound
    linarith [abs_nonneg bhat]
  obtain ⟨hs,hsize,hell,hDim,hceil,hEta⟩ := hnparam (coarseBiasBound n bhat) hDlow hD
  have hf := hfinite alpha L ha ha1 hL n hnpos bhat
    ((le_max_left L (8/alpha)).trans hs) hell hsize hDim hD
  intro x hx
  have hh := hf x hx
  have hbound :
      (288*localSpatialErrorConstant C (8/alpha+1)+localTimeErrorConstant C (8/alpha+1))/L^2+
        16*localSpatialErrorConstant C (8/alpha+1)*(Real.log (n:ℝ)+4)/(L*cubeScale n)≤ew := by
    change A/L^2+16*localSpatialErrorConstant C K*(Real.log (n:ℝ)+4)/(L*cubeScale n)≤ew
    linarith only [hAlarge,htailn]
  exact hh.trans hbound

#print axioms eventual_concreteTransportDefect
end
end AiMath.Quantum.Hamming
