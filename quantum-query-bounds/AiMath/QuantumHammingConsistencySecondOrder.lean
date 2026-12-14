module

public import AiMath.QuantumHammingConsistencySecondCoin
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

/-! Explicit product-rule evaluation of the source's CD2+D2C+D1².
F0,F1,F2 are scalar packet derivatives at one point; a and c are the
actual angular rate and its derivative when instantiated below. These are
finite coefficient identities, not a bound for omitted Taylor remainders. -/

def packetJet0 (U D F0 : ℝ) : ℝ × ℝ := (U*F0,D*F0)
def packetJet1 (U D a F0 F1 : ℝ) : ℝ × ℝ :=
  (U*F1-a*D*F0,D*F1+a*U*F0)
def packetJet2 (U D a c F0 F1 F2 : ℝ) : ℝ × ℝ :=
  (U*F2-2*a*D*F1-a^2*U*F0-c*D*F0,
   D*F2+2*a*U*F1-a^2*D*F0+c*U*F0)

def D1Jet (B B1 M1 : ℝ) (v0 v1 : ℝ × ℝ) : ℝ × ℝ :=
  (-B*v1.1-B1*v0.1-M1*v0.2,-B*v1.2)

def D1JetDeriv (B B1 B2 M1 M2 : ℝ) (v0 v1 v2 : ℝ × ℝ) : ℝ × ℝ :=
  (-B*v2.1-2*B1*v1.1-B2*v0.1-M2*v0.2-M1*v1.2,
   -B*v2.2-B1*v1.2)

def D2Jet (B B1 B2 M2 : ℝ) (v0 v1 v2 : ℝ × ℝ) : ℝ × ℝ :=
  ((B*v2.1+2*B1*v1.1+B2*v0.1+M2*v0.2)/2,-B*v2.2/2)

def twoStepJet (B M U D a c F0 F1 F2 : ℝ) : ℝ × ℝ :=
  let B1 := -2*a*M
  let M1 := 2*a*B
  let B2 := -2*c*M-4*a^2*B
  let M2 := 2*c*B-4*a^2*M
  let v0 := packetJet0 U D F0
  let v1 := packetJet1 U D a F0 F1
  let v2 := packetJet2 U D a c F0 F1 F2
  let w0 := D1Jet B B1 M1 v0 v1
  let w1 := D1JetDeriv B B1 B2 M1 M2 v0 v1 v2
  let z := D2Jet B B1 B2 M2 v0 v1 v2
  (B*z.1+M*z.2+z.1+(D1Jet B B1 M1 w0 w1).1,
   M*z.1-B*z.2+z.2+(D1Jet B B1 M1 w0 w1).2)

def transportSecondJet (B M a c F0 F1 F2 : ℝ) : ℝ :=
  B^2*F2+2*B*(-2*a*M)*F1+
    (B*(-2*c*M-4*a^2*B)/2+(-2*a*M)^2/4)*F0

def errorSecondJet (B M U D a c F0 F1 : ℝ) : ℝ × ℝ :=
  let eB := (-2*a*M)*F1+(-2*c*M-4*a^2*B)*F0/2
  let eM := (2*a*B)*F1+(2*c*B-4*a^2*M)*F0/2
  (U*eB-D*eM,D*eB+U*eM)

private theorem second_order_algebra (B M U D a c F0 F1 F2 : ℝ)
    (hCircle : B^2+M^2=1) (hUp : B*U+M*D=U) (hDown : M*U-B*D=D) :
    twoStepJet B M U D a c F0 F1 F2=
      (2*U*transportSecondJet B M a c F0 F1 F2+(errorSecondJet B M U D a c F0 F1).1,
       2*D*transportSecondJet B M a c F0 F1 F2+(errorSecondJet B M U D a c F0 F1).2) := by
  ext
  · dsimp [twoStepJet,packetJet0,packetJet1,packetJet2,D1Jet,D1JetDeriv,D2Jet,
      transportSecondJet,errorSecondJet]
    linear_combination
      (2*U*a^2*F0)*hCircle+
      ((-3/2:ℝ)*B*a^2*F0-(1/2:ℝ)*B*F2-2*a^2*F0)*hUp+
      (-B*a*F1-(3/2:ℝ)*B*c*F0)*hDown
  · dsimp [twoStepJet,packetJet0,packetJet1,packetJet2,D1Jet,D1JetDeriv,D2Jet,
      transportSecondJet,errorSecondJet]
    linear_combination
      (-2*U*a*F1-U*c*F0-2*D*a^2*F0)*hCircle+
      (5*B*a*F1+(5/2:ℝ)*B*c*F0+2*a*F1+c*F0)*hUp+
      ((-9/2:ℝ)*B*a^2*F0+(1/2:ℝ)*B*F2+2*a^2*F0)*hDown

/-- Full second-order coefficient identity with all frame hypotheses
discharged by the actual interior definitions. In particular E2 contains
F0,F1 only: the F2 contribution is entirely 2 chi L²f. -/
theorem actual_second_order_jet {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) (F0 F1 F2 : ℝ) :
    let B := beta n b x
    let M := mu n b x
    let U := chiUp n b x
    let D := chiDown n b x
    let a := rotationRate n b x
    let c := rotationRatePrime n b x
    twoStepJet B M U D a c F0 F1 F2=
      (2*U*transportSecondJet B M a c F0 F1 F2+(errorSecondJet B M U D a c F0 F1).1,
       2*D*transportSecondJet B M a c F0 F1 F2+(errorSecondJet B M U D a c F0 F1).2) := by
  exact second_order_algebra _ _ _ _ _ _ _ _ _
    (beta_sq_add_mu_sq hr hb) (coin_chi_up hr hb) (coin_chi_down hr hb)

#print axioms actual_second_order_jet

end
end AiMath.Quantum.Hamming
