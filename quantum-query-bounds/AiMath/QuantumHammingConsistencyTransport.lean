module

public import AiMath.QuantumHammingConsistencyTwoStep
public import AiMath.QuantumHammingConsistencySecondCoin
public import AiMath.QuantumHammingConsistencyError

@[expose] public section

set_option maxHeartbeats 800000
namespace AiMath.Quantum.Hamming
open Filter Topology
noncomputable section

def firstOrderJet (B M U D a F0 F1 : ℝ) : ℝ × ℝ :=
  let z := D1Jet B (-2*a*M) (2*a*B) (packetJet0 U D F0) (packetJet1 U D a F0 F1)
  (B*z.1+M*z.2+z.1,M*z.1-B*z.2+z.2)

private theorem first_order_algebra (B M U D a F0 F1 : ℝ)
    (hCircle : B^2+M^2=1) (hUp : B*U+M*D=U) (hDown : M*U-B*D=D) :
    firstOrderJet B M U D a F0 F1=
      (2*U*(-B*F1+a*M*F0),2*D*(-B*F1+a*M*F0)) := by
  ext
  · dsimp [firstOrderJet,D1Jet,packetJet0,packetJet1]
    linear_combination (-B*F1)*hUp+(a*B*F0)*hDown
  · dsimp [firstOrderJet,D1Jet,packetJet0,packetJet1]
    linear_combination (2*a*U*F0)*hCircle-(a*(B+2)*F0)*hUp-(B*F1)*hDown

theorem actual_first_order_jet {n b x : ℝ} (hr : 0 < n-2*x)
    (hb : |b| < n-2*x) (F0 F1 : ℝ) :
    firstOrderJet (beta n b x) (mu n b x) (chiUp n b x) (chiDown n b x)
      (rotationRate n b x) F0 F1=
      (2*chiUp n b x*(-beta n b x*F1+rotationRate n b x*mu n b x*F0),
       2*chiDown n b x*(-beta n b x*F1+rotationRate n b x*mu n b x*F0)) :=
  first_order_algebra _ _ _ _ _ _ _
    (beta_sq_add_mu_sq hr hb) (coin_chi_up hr hb) (coin_chi_down hr hb)

def transportFirstScalar (n b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -beta n b x*deriv f x-deriv (beta n b) x*f x/2

theorem vectorFirst_packet_value {n b x : ℝ} {f : ℝ → ℝ}
    (hb : |b| < n-2*x) (hf : ContDiffAt ℝ 2 f x) :
    vectorFirst n b (vectorPacket n b f) x=
      D1Jet (beta n b x) (-2*rotationRate n b x*mu n b x)
        (2*rotationRate n b x*beta n b x)
        (packetJet0 (chiUp n b x) (chiDown n b x) (f x))
        (packetJet1 (chiUp n b x) (chiDown n b x) (rotationRate n b x) (f x) (deriv f x)) := by
  have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hb
  have hUp : ContDiffAt ℝ 2 (packetUp n b f) x :=
    ((contDiffAt_chiUp hr hb).of_le le_top).mul hf
  have h := differentialFirst_eq_jet hr hb (down:=packetDown n b f)
    (hUp.differentiableAt (by norm_num))
  have hv := actual_packet_jet_values hr hb hf
  rw [hv.1,hv.2.1,(hasDerivAt_beta_rotation hr hb).deriv,
    (hasDerivAt_mu_rotation hr hb).deriv] at h
  exact h

/-- The first-order functional term in the two-step expansion equals the
actual transport generator on an arbitrary locally C2 scalar packet. -/
theorem vectorFirst_packet_transport {n b x : ℝ} {f : ℝ → ℝ}
    (hb : |b| < n-2*x) (hf : ContDiffAt ℝ 2 f x) :
    coinAt n b x (vectorFirst n b (vectorPacket n b f) x)+
      vectorFirst n b (vectorPacket n b f) x=
      (2*chiUp n b x*transportFirstScalar n b f x,
       2*chiDown n b x*transportFirstScalar n b f x) := by
  have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hb
  rw [vectorFirst_packet_value hb hf]
  change firstOrderJet (beta n b x) (mu n b x) (chiUp n b x) (chiDown n b x)
    (rotationRate n b x) (f x) (deriv f x)=_
  rw [actual_first_order_jet hr hb]
  rw [transportFirstScalar,(hasDerivAt_beta_rotation hr hb).deriv]
  ext <;> ring

def transportSecondScalar (n b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (beta n b x)^2*deriv (deriv f) x+
    2*beta n b x*deriv (beta n b) x*deriv f x+
    (beta n b x*deriv (deriv (beta n b)) x/2+(deriv (beta n b) x)^2/4)*f x

/-- Full actual second-order functional term. The finite coefficient
identity is instantiated with genuine derivatives of the packet and all
coefficient derivatives, including beta'' and mu''. -/
theorem vectorSecond_packet_transport {n b x : ℝ} {f : ℝ → ℝ}
    (hb : |b| < n-2*x) (hf : ContDiffAt ℝ 2 f x) :
    coinAt n b x (vectorSecond n b (vectorPacket n b f) x)+
      vectorSecond n b (vectorPacket n b f) x+
      vectorFirst n b (vectorFirst n b (vectorPacket n b f)) x=
      (2*chiUp n b x*transportSecondScalar n b f x+(actualSecondError n b x f).1,
       2*chiDown n b x*transportSecondScalar n b f x+(actualSecondError n b x f).2) := by
  have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hb
  have hu : ContDiffAt ℝ 2 (packetUp n b f) x :=
    ((contDiffAt_chiUp hr hb).of_le le_top).mul hf
  have hd : ContDiffAt ℝ 2 (packetDown n b f) x :=
    ((contDiffAt_chiDown hr hb).of_le le_top).mul hf
  have hz := differentialSecond_eq_jet hr hb (down:=packetDown n b f) hu
  have hw := differentialFirst_square_eq_jet hr hb hu hd
  have hv := actual_packet_jet_values hr hb hf
  simp only [hv.1,hv.2.1,hv.2.2,(hasDerivAt_beta_rotation hr hb).deriv,
    (hasDerivAt_mu_rotation hr hb).deriv,(hasDerivAt_deriv_beta hr hb).deriv,
    (hasDerivAt_deriv_mu hr hb).deriv] at hz hw
  change coinAt n b x (differentialSecond n b (packetUp n b f) (packetDown n b f) x)+
    differentialSecond n b (packetUp n b f) (packetDown n b f) x+
    differentialFirst n b
      (fun y => (differentialFirst n b (packetUp n b f) (packetDown n b f) y).1)
      (fun y => (differentialFirst n b (packetUp n b f) (packetDown n b f) y).2) x=_
  rw [hz,hw]
  change twoStepJet (beta n b x) (mu n b x) (chiUp n b x) (chiDown n b x)
    (rotationRate n b x) (rotationRatePrime n b x) (f x) (deriv f x) (deriv (deriv f) x)=_
  rw [actual_second_order_jet hr hb]
  simp only [transportSecondScalar,actualSecondError,rotatedError,
    transportSecondJet,errorSecondJet,(hasDerivAt_beta_rotation hr hb).deriv,
    (hasDerivAt_mu_rotation hr hb).deriv,(hasDerivAt_deriv_beta hr hb).deriv,
    (hasDerivAt_deriv_mu hr hb).deriv]
#print axioms actual_first_order_jet
#print axioms vectorFirst_packet_transport
#print axioms vectorSecond_packet_transport
end
end AiMath.Quantum.Hamming
