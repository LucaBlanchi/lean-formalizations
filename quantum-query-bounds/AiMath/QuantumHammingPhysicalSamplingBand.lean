module

public import AiMath.QuantumHammingPhysicalSampling
public import AiMath.QuantumHammingLocalErrorSupport

@[expose] public section

namespace AiMath.Quantum.Hamming
attribute [local instance] Classical.propDecidable
noncomputable section

private theorem sampling_band_zero {a c z : ℝ} {u : ℝ→ℝ×ℝ}
    (hu : vectorErrorBand a c u) (hz : z<a ∨ c<z) : u z=0 := by
  by_contra hn
  have h:=hu z hn
  rcases hz with hz|hz <;> linarith

 theorem matchingRealWalk_sampledPhysicalField_band {n : ℕ} (x : Cube n)
    {a c : ℝ} {u : ℝ→ℝ×ℝ} (hu : vectorErrorBand a c u)
    (ha : 0<a) (hc : c<(min (colorSet x false).card (colorSet x true).card:ℝ)) :
    matchingRealWalk n x (sampledPhysicalField n x u)=
      sampledPhysicalField n x (radialStride n (radialBias x) 1 u) := by
  apply matchingRealWalk_sampledPhysicalField
  · rw [sampling_band_zero hu (Or.inr hc)]
    rfl
  · rw [sampling_band_zero hu (Or.inl ha)]
    rfl
  · rw [sampling_band_zero hu (Or.inl (by linarith : (-1:ℝ)<a))]
    rfl
  · rw [sampling_band_zero hu (Or.inr (by linarith :
      c<(min (colorSet x false).card (colorSet x true).card:ℝ)+1))]
    rfl

/-- The two-step stencil is the literal square of the already implemented
physical walk on an interior-supported field. The first step enlarges the
support by at most one; it is not assumed to preserve a false global carrier
or finite-boundary correspondence. -/
theorem matchingRealWalk_twice_sampledPhysicalField {n : ℕ} (x : Cube n)
    {a c : ℝ} {u : ℝ→ℝ×ℝ} (hu : vectorErrorBand a c u)
    (ha : 1<a) (hc : c<(min (colorSet x false).card (colorSet x true).card:ℝ)-1) :
    matchingRealWalk n x (matchingRealWalk n x (sampledPhysicalField n x u))=
      sampledPhysicalField n x
        (radialStride n (radialBias x) 1 (radialStride n (radialBias x) 1 u)) := by
  rw [matchingRealWalk_sampledPhysicalField_band x hu (by linarith) (by linarith)]
  have hv : vectorErrorBand (a-1) (c+1) (radialStride n (radialBias x) 1 u) := by
    simpa only [abs_one] using radialStride_errorBand (n:=(n:ℝ)) (b:=radialBias x) (h:=1) hu
  exact matchingRealWalk_sampledPhysicalField_band x hv (by linarith) (by linarith)

 theorem sampledPhysicalField_stride_norm {n : ℕ} (x : Cube n)
    {a c : ℝ} {u : ℝ→ℝ×ℝ} (hu : vectorErrorBand a c u)
    (ha : 0<a) (hc : c<(min (colorSet x false).card (colorSet x true).card:ℝ)) :
    ‖sampledPhysicalField n x (radialStride n (radialBias x) 1 u)‖=
      ‖sampledPhysicalField n x u‖ := by
  rw [←matchingRealWalk_sampledPhysicalField_band x hu ha hc,
    ←matchingRealWalkOperator_apply]
  exact (matchingRealWalkOperator n x).norm_map _

#print axioms matchingRealWalk_sampledPhysicalField_band
#print axioms matchingRealWalk_twice_sampledPhysicalField
#print axioms sampledPhysicalField_stride_norm
end
end AiMath.Quantum.Hamming
