module

public import AiMath.QuantumHammingLocalErrorSupport
public import AiMath.QuantumHammingLocalErrorE2
public import AiMath.QuantumHammingLocalErrorStencilNorm

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section
open scoped ContDiff

private theorem pair_zero_of_l1_zero {v : ℝ × ℝ} (hv : realPairL1 v=0) : v=0 := by
  have hu : |v.1|=0 := by dsimp [realPairL1] at hv; nlinarith [abs_nonneg v.1,abs_nonneg v.2]
  have hd : |v.2|=0 := by dsimp [realPairL1] at hv; nlinarith [abs_nonneg v.1,abs_nonneg v.2]
  ext
  · exact abs_eq_zero.mp hu
  · exact abs_eq_zero.mp hd

/-- The strict-interior two-step identity extends to every real site once
its actual packet is more than two physical sites from the wall. Boundary
values are proved zero from actual support, not from a raw mirrored branch. -/
theorem radialStride_two_step_transport_global {n b t p q : ℝ} {F : ℝ → ℝ}
    (ht : t < p) (hband : ∀ z, F z ≠ 0 → p ≤ z ∧ z ≤ q)
    (hclear : 2 < inverseRemainingTime |b| (p-t)) (hF : ContDiff ℝ ∞ F) (x : ℝ) :
    let u := vectorPacket n b (zeroExtendedTransportProfile n b F t)
    radialStride n b 1 (radialStride n b 1 u) x-
      vectorPacket n b (zeroExtendedTransportProfile n b F (t+2)) x=
      actualSecondError n b x (zeroExtendedTransportProfile n b F t)+
        vectorTwoStepRemainder n b u x-vectorPacket n b (timeSecondRemainder n b F t) x := by
  let a := (n-|b|)/2-inverseRemainingTime |b| (q-t)
  let c := (n-|b|)/2-inverseRemainingTime |b| (p-t)
  let u := vectorPacket n b (zeroExtendedTransportProfile n b F t)
  change radialStride n b 1 (radialStride n b 1 u) x-
    vectorPacket n b (zeroExtendedTransportProfile n b F (t+2)) x=_
  by_cases hb : |b| < n-2*x
  · exact radialStride_two_step_transport_identity hb hF
  · have hx : (n-|b|)/2 ≤ x := by linarith
    have hfband : scalarErrorBand a c (zeroExtendedTransportProfile n b F t) := by
      intro y hy
      exact zeroExtendedTransportProfile_support ht hband hy
    have huband : vectorErrorBand a c u := vectorPacket_errorBand hfband
    have hRband : vectorErrorBand (a-2) (c+2) (vectorTwoStepRemainder n b u) :=
      vectorTwoStepRemainder_errorBand huband
    have hV1 := radialStride_errorBand (n:=n) (b:=b) (h:=1) huband
    have hV2 := radialStride_errorBand (n:=n) (b:=b) (h:=1) hV1
    have hVVband : vectorErrorBand (a-2) (c+2)
        (radialStride n b 1 (radialStride n b 1 u)) := by
      simpa only [abs_one,sub_sub,add_assoc,show (1:ℝ)+1=2 by norm_num] using hV2
    have hVVzero : radialStride n b 1 (radialStride n b 1 u) x=0 := by
      by_contra hn
      have hh := (hVVband x hn).2
      dsimp [c] at hh
      linarith
    have hRzero : vectorTwoStepRemainder n b u x=0 := by
      by_contra hn
      have hh := (hRband x hn).2
      dsimp [c] at hh
      linarith
    have hEnorm : zeroExtendedSecondErrorNorm n b F t x=0 := by
      by_contra hn
      have hh := (zeroExtendedSecondErrorNorm_support ht hband hn).2
      linarith
    have hEzero : actualSecondError n b x (zeroExtendedTransportProfile n b F t)=0 := by
      apply pair_zero_of_l1_zero
      exact hEnorm
    have hFzero : vectorPacket n b (zeroExtendedTransportProfile n b F (t+2)) x=0 := by
      simp [vectorPacket,zeroExtendedTransportProfile,not_lt.mpr hx]
    have hTzero : vectorPacket n b (timeSecondRemainder n b F t) x=0 := by
      simp [vectorPacket,timeSecondRemainder,zeroExtendedTransportProfile,not_lt.mpr hx]
    rw [hVVzero,hRzero,hEzero,hFzero,hTzero]
    simp

#print axioms radialStride_two_step_transport_global
end
end AiMath.Quantum.Hamming
