module

public import AiMath.QuantumHammingConsistencySecondOrder
public import AiMath.QuantumHammingConsistencySmooth
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

def packetUp (n b : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun y => chiUp n b y*f y
def packetDown (n b : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun y => chiDown n b y*f y

theorem packetUp_deriv_value {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x)
    {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    deriv (packetUp n b f) x=
      chiUp n b x*deriv f x-rotationRate n b x*chiDown n b x*f x := by
  have hF := (hf.differentiableAt (by norm_num)).hasDerivAt
  have h := (hasDerivAt_chiUp_rotation hr hb).mul hF
  change deriv (chiUp n b*f) x=_
  rw [h.deriv]
  ring

theorem packetDown_deriv_value {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x)
    {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    deriv (packetDown n b f) x=
      chiDown n b x*deriv f x+rotationRate n b x*chiUp n b x*f x := by
  have hF := (hf.differentiableAt (by norm_num)).hasDerivAt
  have h := (hasDerivAt_chiDown_rotation hr hb).mul hF
  change deriv (chiDown n b*f) x=_
  rw [h.deriv]
  ring

theorem packetUp_deriv_two_value {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x)
    {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    deriv (deriv (packetUp n b f)) x=
      chiUp n b x*deriv (deriv f) x-
      2*rotationRate n b x*chiDown n b x*deriv f x-
      (rotationRate n b x)^2*chiUp n b x*f x-
      rotationRatePrime n b x*chiDown n b x*f x := by
  have hChi : ContDiffAt ℝ 2 (chiUp n b) x := (contDiffAt_chiUp hr hb).of_le (by simp)
  have hh := iteratedDeriv_mul hChi hf
  norm_num [Finset.sum_range_succ,iteratedDeriv_succ,iteratedDeriv_zero] at hh
  rw [(hasDerivAt_chiUp_rotation hr hb).deriv,(hasDerivAt_deriv_chiUp hr hb).deriv] at hh
  convert hh using 1 <;> first | rfl | ring

theorem packetDown_deriv_two_value {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x)
    {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    deriv (deriv (packetDown n b f)) x=
      chiDown n b x*deriv (deriv f) x+
      2*rotationRate n b x*chiUp n b x*deriv f x-
      (rotationRate n b x)^2*chiDown n b x*f x+
      rotationRatePrime n b x*chiUp n b x*f x := by
  have hChi : ContDiffAt ℝ 2 (chiDown n b) x := (contDiffAt_chiDown hr hb).of_le (by simp)
  have hh := iteratedDeriv_mul hChi hf
  norm_num [Finset.sum_range_succ,iteratedDeriv_succ,iteratedDeriv_zero] at hh
  rw [(hasDerivAt_chiDown_rotation hr hb).deriv,(hasDerivAt_deriv_chiDown hr hb).deriv] at hh
  convert hh using 1 <;> first | rfl | ring

/-- Every jet slot used by the finite second-order identity is obtained
from an arbitrary actual C² scalar packet; no packet derivatives are
supplied as independent formal variables in this bridge. -/
theorem actual_packet_jet_values {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x)
    {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    (packetUp n b f x,packetDown n b f x)=packetJet0 (chiUp n b x) (chiDown n b x) (f x) ∧
    (deriv (packetUp n b f) x,deriv (packetDown n b f) x)=
      packetJet1 (chiUp n b x) (chiDown n b x) (rotationRate n b x) (f x) (deriv f x) ∧
    (deriv (deriv (packetUp n b f)) x,deriv (deriv (packetDown n b f)) x)=
      packetJet2 (chiUp n b x) (chiDown n b x) (rotationRate n b x) (rotationRatePrime n b x)
        (f x) (deriv f x) (deriv (deriv f) x) := by
  refine ⟨rfl,?_,?_⟩
  · rw [packetUp_deriv_value hr hb hf,packetDown_deriv_value hr hb hf]
    rfl
  · rw [packetUp_deriv_two_value hr hb hf,packetDown_deriv_two_value hr hb hf]
    rfl

#print axioms actual_packet_jet_values

end
end AiMath.Quantum.Hamming
