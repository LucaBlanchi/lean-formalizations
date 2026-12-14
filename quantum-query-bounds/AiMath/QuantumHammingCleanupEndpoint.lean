module

public import AiMath.QuantumHammingPacketReadout
public import AiMath.QuantumHammingDiscretePacket

@[expose] public section

set_option maxHeartbeats 800000

namespace AiMath.Quantum.Hamming
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section

def cleanupParameter (alpha ell D s : ℝ) : ℝ :=
  8*ell/alpha+16*D/(alpha*s)+2

theorem cleanupParameter_nonneg {alpha ell D s : ℝ} (ha : 0 < alpha)
    (hell : 0 ≤ ell) (hD : 0 ≤ D) (hs : 0 < s) : 0 ≤ cleanupParameter alpha ell D s := by
  unfold cleanupParameter
  positivity

theorem stopping_endpoint_known_parameter {n d D ell alpha s : ℝ}
    (hs : 0 < s) (hscale : n=s^3) (ha : 0 < alpha) (ha1 : alpha ≤ 1)
    (hd : 0 ≤ d) (hdD : d ≤ D) (hDn : D ≤ (1-alpha)*n)
    (hell : 0 ≤ ell) (hellsmall : 6*ell ≤ alpha*n/2) (hgood : D-d ≤ 8*s^2) :
    initialRemaining n d ell-(evenWalkTime n D ell:ℝ) ≤ cleanupParameter alpha ell D s := by
  have hn : 0 < n := by rw [hscale]; positivity
  have hD : 0 ≤ D := hd.trans hdD
  have hsum : 0 ≤ D+d := by positivity
  have hdiff : D^2-d^2 ≤ 16*D*s^2 := by
    have hh := mul_le_mul_of_nonneg_right hgood hsum
    have hi := mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hdD)
    nlinarith only [hh,hi]
  have hratio : (D^2-d^2)/(alpha*n) ≤ 16*D/(alpha*s) := by
    calc
      _ ≤ (16*D*s^2)/(alpha*n) := div_le_div_of_nonneg_right hdiff (by positivity)
      _ = _ := by rw [hscale]; field_simp [ha.ne',hs.ne'] <;> ring
  have he := (stopping_endpoint_bounds hn ha ha1 hd hdD hDn hell hellsmall).2
  dsimp only [cleanupParameter]
  linarith

theorem concretePacket_matching_bad_mass {n : ℕ} (x : Cube n)
    (actual : EuclideanSpace ℂ (MatchingWalkPort n)) {s D ell alpha : ℝ}
    (hs : 0 < s) (hscale : (n:ℝ)=s^3) (ha : 0 < alpha) (ha1 : alpha ≤ 1)
    (hD : |radialBias x| ≤ D) (hDn : D ≤ (1-alpha)*(n:ℝ))
    (hell : 0 < ell) (hellsmall : 6*ell ≤ alpha*(n:ℝ)/2)
    (hgood : D-|radialBias x| ≤ 8*s^2) :
    let F := initialProfile n (radialBias x) (discretePacketProfile (n+1) ell)
    let T := (evenWalkTime n D ell:ℝ)
    let h := cleanupParameter alpha ell D s
    (∑ port, if matchingCleanupGood x (decodeWalkMatching n port) h then 0
      else Complex.normSq (actual.ofLp port)) ≤
      ‖actual-sampledPhysicalPacket n x (zeroExtendedTransportProfile n (radialBias x) F T)‖^2 := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hD
  have hwall : 3*ell ≤ ((n:ℝ)-|radialBias x|)/2 := by nlinarith
  have hgap : 2*ell < ((n:ℝ)-|radialBias x|)/2 := by linarith
  have hprofile : ∀ z, initialProfile n (radialBias x) (discretePacketProfile (n+1) ell) z ≠ 0 →
      initialRemaining n |radialBias x| (2*ell) ≤ z ∧
      z ≤ initialRemaining n |radialBias x| ell := by
    intro z hz
    exact initialProfile_band hgap (fun _ hx => discretePacketProfile_band hell hx) hz
  exact transportedPacket_matching_bad_mass x _ actual
    (cleanupParameter_nonneg ha hell.le hD0 hs) hprofile
    (stopping_endpoint_known_parameter hs hscale ha ha1 (abs_nonneg _) hD hDn hell.le hellsmall hgood)

#print axioms stopping_endpoint_known_parameter
#print axioms concretePacket_matching_bad_mass
end
end AiMath.Quantum.Hamming
