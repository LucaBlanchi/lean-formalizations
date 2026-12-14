module

public import AiMath.QuantumHammingLocalErrorSpatialScale
public import AiMath.QuantumHammingLocalErrorPhysical
public import AiMath.QuantumHammingErrorPotential

@[expose] public section

set_option maxHeartbeats 1500000
namespace AiMath.Quantum.Hamming
noncomputable section
open scoped ContDiff BigOperators
attribute [local instance] Classical.propDecidable

/-- Elementary square-root extraction, used only after an actual finite-grid
square estimate has been proved. -/
theorem sampledPhysicalField_norm_le_of_grid_sq {n : ℕ} (x : Cube n)
    {v : ℝ → ℝ × ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hgrid : (∑ j : Fin (min (colorSet x false).card (colorSet x true).card+1),
      (((v (j.val:ℝ)).1)^2+((v (j.val:ℝ)).2)^2)) ≤ M^2) :
    ‖sampledPhysicalField n x v‖ ≤ M := by
  apply (sq_le_sq₀ (norm_nonneg _) hM).1
  rw [sampledPhysicalField_norm_sq]
  exact hgrid

/-- The actual spatial remainder in the physical Hilbert-space norm. -/
theorem sampled_spatial_remainder_norm_le {n : ℕ} (x : Cube n)
    {t p q ell C K : ℝ} {F : ℝ → ℝ}
    (hell : 2 ≤ ell) (ha : ell ≤ p-t) (hpq : p ≤ q)
    (hK : 0 ≤ K) (hwidth : q-p ≤ K*ell) (hdell : |radialBias x| ≤ ell^2)
    (hclear : 8 ≤ inverseRemainingTime |radialBias x| (p-t)) (hC : 0 ≤ C)
    (hband : ∀ z, F z ≠ 0 → p ≤ z ∧ z ≤ q)
    (hF : ContDiff ℝ ∞ F)
    (hjets : ∀ i ≤ 3, ∀ z, |iteratedDeriv i F z| ≤ C/(ell^i*Real.sqrt ell)) :
    let B := remainingSpeed |radialBias x| (p-t)
    let D := inverseRemainingTime |radialBias x| (p-t)
    let u := vectorPacket n (radialBias x) (zeroExtendedTransportProfile n (radialBias x) F t)
    ‖sampledPhysicalField n x (vectorTwoStepRemainder n (radialBias x) u)‖ ≤
      Real.sqrt (spatialRemainderSquareConstant C K)*B*(1/(ell*B)^3+1/D^2) := by
  let B := remainingSpeed |radialBias x| (p-t)
  let D := inverseRemainingTime |radialBias x| (p-t)
  have hB : 0 < B := remainingSpeed_pos (show 0<p-t by linarith)
  have hD : 0 < D := inverseRemainingTime_pos (abs_nonneg _) (show 0<p-t by linarith)
  have hconst : 0 ≤ spatialRemainderSquareConstant C K := by
    unfold spatialRemainderSquareConstant
    positivity
  apply sampledPhysicalField_norm_le_of_grid_sq x (by positivity)
  have hraw := vectorTwoStepRemainder_actual_grid_scale (N:=min (colorSet x false).card
    (colorSet x true).card+1) (n:=(n:ℝ)) (sigma:=0)
    hell ha hpq hK hwidth hdell hclear hC hband hF hjets
  simp only [add_zero] at hraw
  apply hraw.trans_eq
  simp only [mul_pow,Real.sq_sqrt hconst]

/-- The actual E2 term, with its speed factor outside the bracket. -/
theorem sampled_second_error_norm_le {n : ℕ} (x : Cube n)
    {t p q ell C K : ℝ} {F : ℝ → ℝ}
    (hell : 2 ≤ ell) (ha : ell ≤ p-t) (hpq : p ≤ q)
    (hK : 0 ≤ K) (hwidth : q-p ≤ K*ell) (hdell : |radialBias x| ≤ ell^2)
    (hC : 0 ≤ C) (hband : ∀ z, F z ≠ 0 → p ≤ z ∧ z ≤ q)
    (hF : ContDiff ℝ ∞ F)
    (hjets : ∀ i ≤ 3, ∀ z, |iteratedDeriv i F z| ≤ C/(ell^i*Real.sqrt ell)) :
    let B := remainingSpeed |radialBias x| (p-t)
    let D := inverseRemainingTime |radialBias x| (p-t)
    ‖sampledPhysicalField n x (fun y => actualSecondError n (radialBias x) y
      (zeroExtendedTransportProfile n (radialBias x) F t))‖ ≤
      Real.sqrt ((K*(K+1)+1)*(K+1)^2)*B*
        (4*C/(ell*B*D)+10*C/D^2) := by
  let B := remainingSpeed |radialBias x| (p-t)
  let D := inverseRemainingTime |radialBias x| (p-t)
  have hB : 0 < B := remainingSpeed_pos (show 0<p-t by linarith)
  have hD : 0 < D := inverseRemainingTime_pos (abs_nonneg _) (show 0<p-t by linarith)
  have h0 : ∀ z, |F z| ≤ C/Real.sqrt ell := by
    simpa only [iteratedDeriv_zero,pow_zero,one_mul] using hjets 0 (by omega)
  have h1 : ∀ z, |deriv F z| ≤ C/(ell*Real.sqrt ell) := by
    simpa only [iteratedDeriv_one,pow_one] using hjets 1 (by omega)
  have hconst : 0 ≤ (K*(K+1)+1)*(K+1)^2 := by positivity
  apply sampledPhysicalField_norm_le_of_grid_sq x (by positivity)
  have hraw := zeroExtendedSecondError_grid_scale (N:=min (colorSet x false).card
    (colorSet x true).card+1) (n:=(n:ℝ)) (sigma:=0)
    hell ha hpq hwidth hdell hband hF h0 h1
  simp only [add_zero] at hraw
  apply hraw.trans_eq
  simp only [mul_pow,Real.sq_sqrt hconst]
  ring

/-- The time Taylor term is summed separately as O(ell^-3) per step;
no fictitious spatial-speed prefactor is inserted. -/
theorem sampled_time_remainder_norm_le {n : ℕ} (x : Cube n)
    {t p q ell C K : ℝ} {F : ℝ → ℝ}
    (hell : 2 ≤ ell) (ha : ell ≤ p-(t+2)) (hpq : p ≤ q)
    (hK : 0 ≤ K) (hwidth : q-t-(p-(t+2)) ≤ K*ell)
    (hdell : |radialBias x| ≤ ell^2) (hC : 0 ≤ C)
    (hband : ∀ z, F z ≠ 0 → p ≤ z ∧ z ≤ q)
    (hF : ContDiff ℝ ∞ F)
    (hjets : ∀ i ≤ 3, ∀ z, |iteratedDeriv i F z| ≤ C/(ell^i*Real.sqrt ell)) :
    ‖sampledPhysicalField n x (vectorPacket n (radialBias x)
      (timeSecondRemainder n (radialBias x) F t))‖ ≤
      Real.sqrt ((16/9:ℝ)*(K*(K+1)+1))*C/ell^3 := by
  have hellpos : 0 < ell := by linarith
  have ht : t+2<p := by linarith
  have hapos : 0 < p-(t+2) := by linarith
  have hδ := inverseRemainingTime_pos (abs_nonneg (radialBias x)) hapos
  have hbandTime : scalarErrorBand
      (((n:ℝ)-|radialBias x|)/2-inverseRemainingTime |radialBias x| (q-t))
      (((n:ℝ)-|radialBias x|)/2-inverseRemainingTime |radialBias x| (p-(t+2)))
      (timeSecondRemainder n (radialBias x) F t) :=
    fun z hz => timeSecondRemainder_support ht hpq hband hz
  have hnorm := sampledPhysicalPacket_norm_sq_of_band x hbandTime
    (show ((n:ℝ)-|radialBias x|)/2-inverseRemainingTime |radialBias x| (p-(t+2))<
      ((n:ℝ)-|radialBias x|)/2 by linarith)
  have hraw := timeSecondRemainder_grid_scale (N:=min (colorSet x false).card
    (colorSet x true).card+1) (n:=(n:ℝ)) (sigma:=0)
    hell ha hpq hwidth hdell hband hF (hjets 3 (by omega))
  simp only [add_zero] at hraw
  have hconst : 0 ≤ (16/9:ℝ)*(K*(K+1)+1) := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [hnorm]
  apply hraw.trans_eq
  have hS := Real.sqrt_pos.2 hellpos
  have hSS := Real.sq_sqrt hellpos.le
  simp only [div_pow,mul_pow,Real.sq_sqrt hconst]
  generalize Real.sqrt ell=se at *
  rw [← hSS]
  field_simp [hS.ne',hellpos.ne'] <;> ring

/-- Constants are fixed before all dimensions and times. -/
def localSpatialErrorConstant (C K : ℝ) : ℝ :=
  Real.sqrt (spatialRemainderSquareConstant C K)+
    14*C*Real.sqrt ((K*(K+1)+1)*(K+1)^2)

def localTimeErrorConstant (C K : ℝ) : ℝ :=
  Real.sqrt ((16/9:ℝ)*(K*(K+1)+1))*C

/-- The actual physical two-step error, in exactly the weighted form used
by the characteristic summation. The common endpoint is p-t-2: no two-site
shift is omitted in the comparison between spatial and temporal remainders. -/
theorem matchingRealWalk_two_step_packet_error {n : ℕ} (x : Cube n)
    {t p q ell C K : ℝ} {F : ℝ → ℝ}
    (hell : 2 ≤ ell) (ha : ell ≤ p-(t+2)) (hpq : p ≤ q)
    (hK : 0 ≤ K) (hwidth : q-p+2 ≤ K*ell) (hdell : |radialBias x| ≤ ell^2)
    (hclear : 8 ≤ inverseRemainingTime |radialBias x| (p-(t+2)))
    (hleft : 1 < ((n:ℝ)-|radialBias x|)/2-inverseRemainingTime |radialBias x| (q-t))
    (hC : 0 ≤ C) (hband : ∀ z, F z ≠ 0 → p ≤ z ∧ z ≤ q)
    (hF : ContDiff ℝ ∞ F)
    (hjets : ∀ i ≤ 3, ∀ z, |iteratedDeriv i F z| ≤ C/(ell^i*Real.sqrt ell)) :
    let B := remainingSpeed |radialBias x| (p-(t+2))
    let D := inverseRemainingTime |radialBias x| (p-(t+2))
    let u := vectorPacket n (radialBias x) (zeroExtendedTransportProfile n (radialBias x) F t)
    ‖matchingRealWalk n x (matchingRealWalk n x (sampledPhysicalField n x u))-
      sampledPhysicalField n x (vectorPacket n (radialBias x)
        (zeroExtendedTransportProfile n (radialBias x) F (t+2)))‖ ≤
      4*localSpatialErrorConstant C K*B*uniformErrorEnvelope ell |radialBias x| D+
        localTimeErrorConstant C K/ell^3 := by
  let B := remainingSpeed |radialBias x| (p-(t+2))
  let D := inverseRemainingTime |radialBias x| (p-(t+2))
  let G := Real.sqrt ((K*(K+1)+1)*(K+1)^2)
  let S := Real.sqrt (spatialRemainderSquareConstant C K)
  let u := vectorPacket n (radialBias x) (zeroExtendedTransportProfile n (radialBias x) F t)
  have hellpos : 0<ell := by linarith
  have hapos : 0<p-(t+2) := by linarith
  have hB : 0<B := remainingSpeed_pos hapos
  have hD : 0<D := inverseRemainingTime_pos (abs_nonneg _) hapos
  have hband' : ∀ z, F z≠0 → p-2≤z ∧ z≤q := by
    intro z hz
    have hh := hband z hz
    constructor <;> linarith
  have ha' : ell≤p-2-t := by linarith only [ha]
  have hpq' : p-2≤q := by linarith only [hpq]
  have hwidth' : q-(p-2)≤K*ell := by linarith only [hwidth]
  have hclear' : 8 ≤ inverseRemainingTime |radialBias x| (p-2-t) := by
    convert hclear using 1 <;> ring
  have hR := sampled_spatial_remainder_norm_le x hell ha' hpq' hK hwidth'
    hdell hclear' hC hband' hF hjets
  have hE := sampled_second_error_norm_le x hell ha' hpq' hK hwidth'
    hdell hC hband' hF hjets
  have hT := sampled_time_remainder_norm_le x hell ha hpq hK
    (show q-t-(p-(t+2))≤K*ell by linarith only [hwidth]) hdell hC hband hF hjets
  have hEq : p-2-t=p-(t+2) := by ring
  simp only [hEq] at hR hE
  have hdef := matchingRealWalk_two_step_packet_defect x
    (show t<p-2 by linarith only [ha,hell]) hband' hleft
    (show 2 < inverseRemainingTime |radialBias x| (p-2-t) by linarith only [hclear']) hF
  have hb : |radialBias x| < (n:ℝ)-2*(((n:ℝ)-|radialBias x|)/2-D) := by linarith only [hD]
  have henv := localError_le_uniformErrorEnvelope (n:=(n:ℝ)) (b:=radialBias x)
    (x:=((n:ℝ)-|radialBias x|)/2-D) hellpos hb
  rw [beta_inverseRemainingTime hapos] at henv
  have hgap : interiorGap (n:ℝ) (radialBias x)
      (((n:ℝ)-|radialBias x|)/2-D)=D := by unfold interiorGap; ring
  rw [hgap] at henv
  let H := 1/(ell*B)^3+1/(D*ell*B)+1/D^2
  have hH : 0≤H := by dsimp [H]; positivity
  have hspace : 0≤S+14*C*G := by dsimp [S,G]; positivity
  have hcombined : G*B*(4*C/(ell*B*D)+10*C/D^2)+
      S*B*(1/(ell*B)^3+1/D^2) ≤ (S+14*C*G)*B*H := by
    have hG : 0≤G := Real.sqrt_nonneg _
    have hS : 0≤S := Real.sqrt_nonneg _
    have hpos : 0 ≤ S*B/(D*ell*B)+14*C*G*B/(ell*B)^3+
        10*C*G*B/(D*ell*B)+4*C*G*B/D^2 := by positivity
    apply sub_nonneg.mp
    convert hpos using 1 <;> dsimp [H] <;> ring
  change ‖matchingRealWalk n x (matchingRealWalk n x (sampledPhysicalField n x u))-_‖≤_
  rw [hdef]
  calc
    _ ≤ (‖sampledPhysicalField n x (fun y => actualSecondError n (radialBias x) y
          (zeroExtendedTransportProfile n (radialBias x) F t))‖+
        ‖sampledPhysicalField n x (vectorTwoStepRemainder n (radialBias x) u)‖)+
        ‖sampledPhysicalField n x (vectorPacket n (radialBias x)
          (timeSecondRemainder n (radialBias x) F t))‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (G*B*(4*C/(ell*B*D)+10*C/D^2)+S*B*(1/(ell*B)^3+1/D^2))+
        localTimeErrorConstant C K/ell^3 :=
      add_le_add (add_le_add hE hR) hT
    _ ≤ (S+14*C*G)*B*H+localTimeErrorConstant C K/ell^3 := add_le_add hcombined le_rfl
    _ ≤ 4*localSpatialErrorConstant C K*B*uniformErrorEnvelope ell |radialBias x| D+
        localTimeErrorConstant C K/ell^3 := by
      change H ≤ 4*uniformErrorEnvelope ell |radialBias x| D at henv
      have hm := mul_le_mul_of_nonneg_left henv (mul_nonneg hspace hB.le)
      have hm' : (S+14*C*G)*B*H ≤
          4*localSpatialErrorConstant C K*B*uniformErrorEnvelope ell |radialBias x| D := by
        convert hm using 1 <;> unfold localSpatialErrorConstant <;> dsimp [S,G] <;> ring
      exact add_le_add hm' le_rfl

#print axioms sampled_spatial_remainder_norm_le
#print axioms sampled_second_error_norm_le
#print axioms sampled_time_remainder_norm_le
#print axioms matchingRealWalk_two_step_packet_error
end
end AiMath.Quantum.Hamming
