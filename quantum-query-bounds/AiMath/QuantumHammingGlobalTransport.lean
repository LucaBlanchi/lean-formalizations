module

public import AiMath.QuantumHammingLocalErrorCombined
public import AiMath.QuantumHammingHybrid
public import AiMath.QuantumHammingErrorSumStride

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section
open scoped ContDiff BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

/-- The two-step hybrid evolution is the literal even iterate of the
implemented one-query physical walk. -/
theorem matchingRealWalk_twoStep_evolution {n : ℕ} (x : Cube n)
    (v : EuclideanSpace ℂ (MatchingWalkPort n)) (J : ℕ) :
    isometricEvolution ((matchingRealWalkOperator n x).toLinearIsometry.comp (matchingRealWalkOperator n x).toLinearIsometry) v J=
      (matchingRealWalk n x)^[2*J] v := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [isometricEvolution,ih]
    change matchingRealWalkOperator n x (matchingRealWalkOperator n x
      ((matchingRealWalk n x)^[2*J] v))=_
    rw [matchingRealWalkOperator_apply,matchingRealWalkOperator_apply]
    rw [show 2*(J+1)=2+2*J by omega,Function.iterate_add_apply]
    rfl

/-- Global error for the actual physical walk, obtained from the proved
local physical defect and weighted characteristic summation. The lower
integral endpoint is explicitly inv(p-2-2J), including the two-site shift.
No bound on local defects or accumulated error is an input. -/
theorem matchingRealWalk_transport_error {n : ℕ} (x : Cube n)
    {J : ℕ} {p q ell C K : ℝ} {F : ℝ → ℝ}
    (hell : 8 ≤ ell) (hstop : ell ≤ p-((2*J:ℕ):ℝ)) (hJn : J ≤ n)
    (hpq : p ≤ q) (hK : 0 ≤ K) (hwidth : q-p+2 ≤ K*ell)
    (hdell : |radialBias x| ≤ ell^2)
    (hclear : 8 ≤ inverseRemainingTime |radialBias x| ell)
    (hleft : 1 < ((n:ℝ)-|radialBias x|)/2-inverseRemainingTime |radialBias x| q)
    (ha : 1 ≤ inverseRemainingTime |radialBias x| (p-2-((2*J:ℕ):ℝ)))
    (hbn : inverseRemainingTime |radialBias x| (p-2) ≤ (n:ℝ))
    (hmargin : (ell/2)^2/(|radialBias x|+ell/2) ≤
      inverseRemainingTime |radialBias x| (p-2-((2*J:ℕ):ℝ)))
    (hC : 0 ≤ C) (hband : ∀ z, F z ≠ 0 → p ≤ z ∧ z ≤ q)
    (hF : ContDiff ℝ ∞ F)
    (hjets : ∀ i ≤ 3, ∀ z, |iteratedDeriv i F z| ≤ C/(ell^i*Real.sqrt ell)) :
    let packet := fun t : ℝ => sampledPhysicalField n x (vectorPacket n (radialBias x)
      (zeroExtendedTransportProfile n (radialBias x) F t))
    let eff := ell/2
    ‖(matchingRealWalk n x)^[2*J] (packet 0)-packet ((2*J:ℕ):ℝ)‖ ≤
      8*localSpatialErrorConstant C K*
        ((n:ℝ)/eff^3+Real.log (n:ℝ)/eff+4*|radialBias x|^2/eff^4+
          4*|radialBias x|/eff^2+4/eff)+localTimeErrorConstant C K*(n:ℝ)/ell^3 := by
  let packet := fun t : ℝ => sampledPhysicalField n x (vectorPacket n (radialBias x)
    (zeroExtendedTransportProfile n (radialBias x) F t))
  let errors := fun k : ℕ => 4*localSpatialErrorConstant C K*
    (remainingSpeed |radialBias x| ((p-2)-((2*k:ℕ):ℝ))*
      uniformErrorEnvelope ell |radialBias x|
        (inverseRemainingTime |radialBias x| ((p-2)-((2*k:ℕ):ℝ))))+
      localTimeErrorConstant C K/ell^3
  let W2 := (matchingRealWalkOperator n x).toLinearIsometry.comp (matchingRealWalkOperator n x).toLinearIsometry
  have hellpos : 0<ell := by linarith only [hell]
  have hCsp : 0 ≤ localSpatialErrorConstant C K := by
    unfold localSpatialErrorConstant
    positivity
  have hCt : 0 ≤ localTimeErrorConstant C K := by
    unfold localTimeErrorConstant
    positivity
  have hlocal : ∀ k<J, ‖W2 (packet ((2*k:ℕ):ℝ))-packet ((2*(k+1):ℕ):ℝ)‖≤errors k := by
    intro k hk
    have hkR : ((2*k:ℕ):ℝ)+2 ≤ ((2*J:ℕ):ℝ) := by
      exact_mod_cast (show 2*k+2 ≤ 2*J by omega)
    have htime : 0 ≤ ((2*k:ℕ):ℝ) := Nat.cast_nonneg _
    have halocal : ell ≤ p-(((2*k:ℕ):ℝ)+2) := by linarith only [hstop,hkR]
    have hapos : 0 < p-(((2*k:ℕ):ℝ)+2) := hellpos.trans_le halocal
    have hclearLocal : 8 ≤ inverseRemainingTime |radialBias x| (p-(((2*k:ℕ):ℝ)+2)) :=
      hclear.trans (inverseRemainingTime_mono (d:=|radialBias x|) hellpos.le halocal)
    have hqtime : 0 ≤ q-((2*k:ℕ):ℝ) := by linarith only [hpq,hapos]
    have hmono := inverseRemainingTime_mono (d:=|radialBias x|) hqtime
      (show q-((2*k:ℕ):ℝ)≤q by linarith only [htime])
    have hleftLocal : 1 < ((n:ℝ)-|radialBias x|)/2-
        inverseRemainingTime |radialBias x| (q-((2*k:ℕ):ℝ)) := by
      linarith only [hleft,hmono]
    have hl := matchingRealWalk_two_step_packet_error x (t:=((2*k:ℕ):ℝ))
      (by linarith only [hell] : 2≤ell) halocal hpq hK hwidth hdell hclearLocal hleftLocal
      hC hband hF hjets
    have hcast : ((2*(k+1):ℕ):ℝ)=((2*k:ℕ):ℝ)+2 := by push_cast; ring
    have haeq : p-(((2*k:ℕ):ℝ)+2)=(p-2)-((2*k:ℕ):ℝ) := by ring
    change ‖matchingRealWalkOperator n x (matchingRealWalkOperator n x (packet ((2*k:ℕ):ℝ)))-
      packet ((2*(k+1):ℕ):ℝ)‖≤errors k
    rw [matchingRealWalkOperator_apply,matchingRealWalkOperator_apply]
    simpa only [packet,errors,hcast,haeq,mul_assoc] using hl
  have hh := isometricEvolution_error_le W2 (packet 0)
    (fun k => packet ((2*k:ℕ):ℝ)) J 0 errors (by simp) hlocal
  simp only [zero_add] at hh
  rw [matchingRealWalk_twoStep_evolution] at hh
  have hsum := weightedError_even_integral_bound (ell:=ell) (eff:=ell/2)
    (d:=|radialBias x|) (s:=p-2) (n:=(n:ℝ)) J
    (by linarith only [hell]) (by linarith only [hell]) (abs_nonneg _)
    (by linarith only [hstop,hell]) ha hbn hmargin
  have hJnR : (J:ℝ) ≤ (n:ℝ) := by exact_mod_cast hJn
  have htimeSum : (J:ℝ)*(localTimeErrorConstant C K/ell^3) ≤
      localTimeErrorConstant C K*(n:ℝ)/ell^3 := by
    have hm := mul_le_mul_of_nonneg_right hJnR
      (show 0≤localTimeErrorConstant C K/ell^3 by positivity)
    convert hm using 1 <;> ring
  change ‖(matchingRealWalk n x)^[2*J] (packet 0)-packet ((2*J:ℕ):ℝ)‖≤_
  apply hh.trans
  calc
    (∑ k∈Finset.range J,errors k) =
        4*localSpatialErrorConstant C K*(∑ k∈Finset.range J,
          remainingSpeed |radialBias x| ((p-2)-((2*k:ℕ):ℝ))*
            uniformErrorEnvelope ell |radialBias x|
              (inverseRemainingTime |radialBias x| ((p-2)-((2*k:ℕ):ℝ))))+
        (J:ℝ)*(localTimeErrorConstant C K/ell^3) := by
      simp only [errors,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_const,
        Finset.card_range,nsmul_eq_mul]
    _ ≤ 4*localSpatialErrorConstant C K*
        (2*((n:ℝ)/(ell/2)^3+Real.log (n:ℝ)/(ell/2)+4*|radialBias x|^2/(ell/2)^4+
          4*|radialBias x|/(ell/2)^2+4/(ell/2)))+
        localTimeErrorConstant C K*(n:ℝ)/ell^3 :=
      add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity)) htimeSum
    _ = _ := by ring

#print axioms matchingRealWalk_twoStep_evolution
#print axioms matchingRealWalk_transport_error
end
end AiMath.Quantum.Hamming
