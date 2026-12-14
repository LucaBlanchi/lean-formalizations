module

public import AiMath.QuantumHammingPhysicalSamplingBand
public import AiMath.QuantumHammingLocalErrorGlobalIdentity
public import AiMath.QuantumHammingDimensionGeometry

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section
open scoped ContDiff BigOperators
attribute [local instance] Classical.propDecidable

theorem sampledPhysicalField_add (n : ℕ) (x : Cube n) (u v : ℝ → ℝ × ℝ) :
    sampledPhysicalField n x (u+v)=sampledPhysicalField n x u+sampledPhysicalField n x v := by
  simp only [sampledPhysicalField,sampledRadialField_add,map_add]

theorem sampledPhysicalField_sub (n : ℕ) (x : Cube n) (u v : ℝ → ℝ × ℝ) :
    sampledPhysicalField n x (u-v)=sampledPhysicalField n x u-sampledPhysicalField n x v := by
  simp only [sampledPhysicalField,sampledRadialField_sub]
  exact (matchingRadialEmbedding n x).map_sub _ _

/-- The actual two-step physical defect equals the sampled residual. -/
theorem matchingRealWalk_two_step_packet_defect {n : ℕ} (x : Cube n)
    {t p q : ℝ} {F : ℝ → ℝ} (ht : t < p)
    (hband : ∀ z, F z ≠ 0 → p ≤ z ∧ z ≤ q)
    (hleft : 1 < ((n:ℝ)-|radialBias x|)/2-inverseRemainingTime |radialBias x| (q-t))
    (hclear : 2 < inverseRemainingTime |radialBias x| (p-t)) (hF : ContDiff ℝ ∞ F) :
    let u := vectorPacket (n:ℝ) (radialBias x) (zeroExtendedTransportProfile n (radialBias x) F t)
    matchingRealWalk n x (matchingRealWalk n x (sampledPhysicalField n x u))-
      sampledPhysicalField n x (vectorPacket n (radialBias x)
        (zeroExtendedTransportProfile n (radialBias x) F (t+2)))=
      sampledPhysicalField n x (fun y => actualSecondError n (radialBias x) y
        (zeroExtendedTransportProfile n (radialBias x) F t))+
      sampledPhysicalField n x (vectorTwoStepRemainder n (radialBias x) u)-
      sampledPhysicalField n x (vectorPacket n (radialBias x)
        (timeSecondRemainder n (radialBias x) F t)) := by
  let u := vectorPacket (n:ℝ) (radialBias x) (zeroExtendedTransportProfile n (radialBias x) F t)
  have hu := vectorPacket_errorBand (n:=(n:ℝ)) (b:=radialBias x)
    (f:=zeroExtendedTransportProfile n (radialBias x) F t)
    (fun z hz => zeroExtendedTransportProfile_support (n:=(n:ℝ)) (b:=radialBias x) ht hband hz)
  have hc : ((n:ℝ)-|radialBias x|)/2-inverseRemainingTime |radialBias x| (p-t)<
      ((min (colorSet x false).card (colorSet x true).card:ℕ):ℝ)-1 := by
    rw [radialMinority_eq_wall]
    linarith
  change matchingRealWalk n x (matchingRealWalk n x (sampledPhysicalField n x u))-_=_
  rw [matchingRealWalk_twice_sampledPhysicalField x hu hleft (by simpa only [Nat.cast_min] using hc),
    ←sampledPhysicalField_sub]
  have he : (radialStride n (radialBias x) 1 (radialStride n (radialBias x) 1 u)-
      vectorPacket n (radialBias x) (zeroExtendedTransportProfile n (radialBias x) F (t+2)))=
      ((fun y => actualSecondError n (radialBias x) y (zeroExtendedTransportProfile n (radialBias x) F t))+
      vectorTwoStepRemainder n (radialBias x) u)-
      vectorPacket n (radialBias x) (timeSecondRemainder n (radialBias x) F t) := by
    funext y
    exact radialStride_two_step_transport_global ht hband hclear hF y
  rw [he,sampledPhysicalField_sub,sampledPhysicalField_add]

/-- The normalized coin contributes no norm factor on an interior band. -/
theorem sampledPhysicalPacket_norm_sq_of_band {n : ℕ} (x : Cube n)
    {a c : ℝ} {f : ℝ → ℝ} (hf : scalarErrorBand a c f)
    (hc : c < ((n:ℝ)-|radialBias x|)/2) :
    ‖sampledPhysicalField n x (vectorPacket n (radialBias x) f)‖^2=
      ∑ j : Fin (min (colorSet x false).card (colorSet x true).card+1), (f (j.val:ℝ))^2 := by
  rw [sampledPhysicalField_norm_sq]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hz : f (j.val:ℝ)=0
  · simp [vectorPacket,packetUp,packetDown,hz]
  · have hb : |radialBias x| < (n:ℝ)-2*(j.val:ℝ) := by
      have hh := hf (j.val:ℝ) hz
      linarith
    have hr : 0 < (n:ℝ)-2*(j.val:ℝ) := (abs_nonneg _).trans_lt hb
    have hn := chi_norm_sq hr hb
    change (chiUp n (radialBias x) (j.val:ℝ)*f (j.val:ℝ))^2+
      (chiDown n (radialBias x) (j.val:ℝ)*f (j.val:ℝ))^2=(f (j.val:ℝ))^2
    calc
      _ = ((chiUp n (radialBias x) (j.val:ℝ))^2+
          (chiDown n (radialBias x) (j.val:ℝ))^2)*(f (j.val:ℝ))^2 := by ring
      _ = _ := by rw [hn,one_mul]

#print axioms matchingRealWalk_two_step_packet_defect
#print axioms sampledPhysicalPacket_norm_sq_of_band
end
end AiMath.Quantum.Hamming
