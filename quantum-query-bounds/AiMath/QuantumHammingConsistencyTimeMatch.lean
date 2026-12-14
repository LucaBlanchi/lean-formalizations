module

public import AiMath.QuantumHammingConsistencyTransport
public import AiMath.QuantumHammingTransportDerivatives
public import AiMath.QuantumHammingTransportSmooth
public import AiMath.QuantumHammingConsistencyTimeTaylor

@[expose] public section

set_option maxHeartbeats 800000
namespace AiMath.Quantum.Hamming
noncomputable section
open scoped ContDiff

/-- The actual first spatial transport generator equals the first time
jet, by the already checked PDE. -/
theorem transportFirstScalar_profile {n b t x : ℝ} {F : ℝ → ℝ}
    (hb : |b| < n-2*x) (hF : ContDiff ℝ ∞ F) :
    transportFirstScalar n b (transportProfile n b F t) x=
      deriv F (transportCoordinate n b t x)/Real.sqrt (beta n b x) := by
  have hFd : HasDerivAt F (deriv F (transportCoordinate n b t x))
      (transportCoordinate n b t x) := (hF.differentiable (by simp) _).hasDerivAt
  have he := transportProfile_equation hb hFd
  rw [(hasDerivAt_transportProfile_time hFd).deriv] at he
  unfold transportFirstScalar
  convert he.symm using 1 <;> ring

/-- The second spatial generator equals the second time jet. This follows
from actual f_x,f_xx formulas; no interchange of unproved mixed derivatives
and no assumed L-squared consistency identity is needed. -/
theorem transportSecondScalar_profile {n b t x : ℝ} {F : ℝ → ℝ}
    (hb : |b| < n-2*x) (hF : ContDiff ℝ ∞ F) :
    transportSecondScalar n b (transportProfile n b F t) x=
      deriv (deriv F) (transportCoordinate n b t x)/Real.sqrt (beta n b x) := by
  have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hb
  have hB := beta_pos hr hb
  have hS := Real.sqrt_pos.2 hB
  have hsquare := Real.sq_sqrt hB.le
  have hFd : HasDerivAt F (deriv F (transportCoordinate n b t x))
      (transportCoordinate n b t x) := (hF.differentiable (by simp) _).hasDerivAt
  unfold transportSecondScalar
  rw [transportProfile_deriv_two_formula hr hb hF,
    (hasDerivAt_transportProfile_space hb hFd).deriv]
  dsimp [transportProfile,transportCoordinate]
  generalize Real.sqrt (beta n b x)=s at *
  rw [← hsquare]
  field_simp [hS.ne'] <;> ring

theorem transportFirstScalar_zeroExtended {n b t x : ℝ} {F : ℝ → ℝ}
    (hb : |b| < n-2*x) (hF : ContDiff ℝ ∞ F) :
    transportFirstScalar n b (zeroExtendedTransportProfile n b F t) x=
      zeroExtendedTransportProfile n b (deriv F) t x := by
  have he := zeroExtendedTransportProfile_eventuallyEq (F:=F) (t:=t) hb
  have hx : x < (n-|b|)/2 := by linarith
  calc
    _ = transportFirstScalar n b (transportProfile n b F t) x := by
      simp only [transportFirstScalar,he.eq_of_nhds,he.deriv_eq]
    _ = _ := by
      rw [transportFirstScalar_profile hb hF]
      simp only [zeroExtendedTransportProfile,hx,ite_true,transportProfile,transportCoordinate]

theorem transportSecondScalar_zeroExtended {n b t x : ℝ} {F : ℝ → ℝ}
    (hb : |b| < n-2*x) (hF : ContDiff ℝ ∞ F) :
    transportSecondScalar n b (zeroExtendedTransportProfile n b F t) x=
      zeroExtendedTransportProfile n b (deriv (deriv F)) t x := by
  have he := zeroExtendedTransportProfile_eventuallyEq (F:=F) (t:=t) hb
  have hx : x < (n-|b|)/2 := by linarith
  calc
    _ = transportSecondScalar n b (transportProfile n b F t) x := by
      simp only [transportSecondScalar,he.eq_of_nhds,he.deriv_eq,he.deriv.deriv_eq]
    _ = _ := by
      rw [transportSecondScalar_profile hb hF]
      simp only [zeroExtendedTransportProfile,hx,ite_true,transportProfile,transportCoordinate]

/-- The complete actual two-step residual in the strict interior. All
first- and second-order terms have been matched to literal time jets.
Uniform norm estimates and the physical finite-walk gauge join are separate. -/
theorem radialStride_two_step_transport_identity {n b t x : ℝ} {F : ℝ → ℝ}
    (hb : |b| < n-2*x) (hF : ContDiff ℝ ∞ F) :
    let u := vectorPacket n b (zeroExtendedTransportProfile n b F t)
    radialStride n b 1 (radialStride n b 1 u) x-
      vectorPacket n b (zeroExtendedTransportProfile n b F (t+2)) x=
      actualSecondError n b x (zeroExtendedTransportProfile n b F t)+
        vectorTwoStepRemainder n b u x-vectorPacket n b (timeSecondRemainder n b F t) x := by
  let f := zeroExtendedTransportProfile n b F t
  let u := vectorPacket n b f
  have he := zeroExtendedTransportProfile_eventuallyEq (F:=F) (t:=t) hb
  have hf : ContDiffAt ℝ 2 f x :=
    ((contDiffAt_transportProfile hb hF).of_le (by simp)).congr_of_eventuallyEq he
  have hC : vectorCoin n b u=u := vectorCoin_zeroExtended_packet_eq n b t F
  have hfirst := vectorFirst_packet_transport hb hf
  have hsecond := vectorSecond_packet_transport hb hf
  rw [transportFirstScalar_zeroExtended hb hF] at hfirst
  rw [transportSecondScalar_zeroExtended hb hF] at hsecond
  have hex := congrFun (radialStride_two_step_eigen_expansion hC) x
  dsimp only [Pi.add_apply,vectorCoin] at hex
  have hgroup : radialStride n b 1 (radialStride n b 1 u) x=
      u x+(coinAt n b x (vectorFirst n b u x)+vectorFirst n b u x)+
        (coinAt n b x (vectorSecond n b u x)+vectorSecond n b u x+
          vectorFirst n b (vectorFirst n b u) x)+vectorTwoStepRemainder n b u x := by
    rw [hex]
    abel
  rw [hfirst,hsecond] at hgroup
  change radialStride n b 1 (radialStride n b 1 u) x-
    vectorPacket n b (zeroExtendedTransportProfile n b F (t+2)) x=_
  rw [hgroup]
  ext <;> dsimp [u,f,vectorPacket,timeSecondRemainder] <;> ring

#print axioms transportFirstScalar_profile
#print axioms transportSecondScalar_profile
#print axioms transportFirstScalar_zeroExtended
#print axioms transportSecondScalar_zeroExtended
#print axioms radialStride_two_step_transport_identity
end
end AiMath.Quantum.Hamming
