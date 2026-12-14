module

public import AiMath.QuantumHammingRadialReadout
public import AiMath.QuantumHammingEndpointGeometry
public import AiMath.QuantumRecoveryMatching

@[expose] public section

set_option maxHeartbeats 800000

namespace AiMath.Quantum.Hamming
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section

/-- Analysis coordinates only: no input-dependent radial map is used as
a free algorithmic gate. True is up, false is down; there are no carrier phases. -/
def sampledRadialPacket (n : ℕ) (x : Cube n) (f : ℝ → ℝ) :
    EuclideanSpace ℂ (RadialIndex n x) :=
  WithLp.toLp 2 (fun r =>
    (((if r.2 then chiUp (n:ℝ) (radialBias x) (r.1.val:ℝ)
      else chiDown (n:ℝ) (radialBias x) (r.1.val:ℝ))*f (r.1.val:ℝ):ℝ):ℂ))

def sampledPhysicalPacket (n : ℕ) (x : Cube n) (f : ℝ → ℝ) :
    EuclideanSpace ℂ (MatchingWalkPort n) := matchingRadialEmbedding n x (sampledRadialPacket n x f)

theorem sampledRadialPacket_scalar_support {n : ℕ} (x : Cube n) (f : ℝ → ℝ)
    (r : RadialIndex n x) (hne : (sampledRadialPacket n x f).ofLp r ≠ 0) :
    f (r.1.val:ℝ) ≠ 0 := by
  intro hz
  apply hne
  simp [sampledRadialPacket,hz]

theorem matchingCleanupGood_of_remainingTime {n j : ℕ} (x : Cube n) (M : Matching n)
    {h : ℝ} (hC : Colorful x M) (hcard : M.val.card=j)
    (hsite : (j:ℝ) ≤ ((n:ℝ)-|radialBias x|)/2)
    (hh : 0 ≤ h) (htime : initialRemaining n |radialBias x| j ≤ h) :
    matchingCleanupGood x M h := by
  have hjN : 2*j ≤ n := by
    exact_mod_cast (show (2:ℝ)*(j:ℝ) ≤ (n:ℝ) by linarith [abs_nonneg (radialBias x)])
  have hres : (residualCount M:ℝ)=(n:ℝ)-2*(j:ℝ) := by
    rw [recovery_residualCount,hcard,Nat.cast_sub hjN,Nat.cast_mul,Nat.cast_ofNat]
  have hs := initialRemaining_sq (abs_nonneg (radialBias x)) hsite
  have hroot : 0 ≤ initialRemaining n |radialBias x| j := remainingTime_nonneg _ _
  have hbound := mul_self_le_mul_self hroot htime
  refine ⟨hC,?_⟩
  rw [hres]
  have hab := sq_abs (radialBias x)
  nlinarith only [hs,hbound,hab]

/-- The upper edge of the actual transported packet gives precisely the
product promise required by the independently compiled cleanup algorithm. -/
theorem transportedPacket_matching_good {n : ℕ} (x : Cube n) (F : ℝ → ℝ)
    {t p q h : ℝ} (hh : 0 ≤ h)
    (hband : ∀ z, F z ≠ 0 → p ≤ z ∧ z ≤ q) (hqh : q-t ≤ h)
    (r : RadialIndex n x)
    (hne : (sampledRadialPacket n x
      (zeroExtendedTransportProfile n (radialBias x) F t)).ofLp r ≠ 0)
    (M : Matching n) (hC : Colorful x M) (hcard : M.val.card=r.1.val) :
    matchingCleanupGood x M h := by
  have hf := sampledRadialPacket_scalar_support x _ r hne
  have hsite : (r.1.val:ℝ) < ((n:ℝ)-|radialBias x|)/2 := by
    by_contra hz
    exact hf (by simp [zeroExtendedTransportProfile,not_lt.mpr (le_of_not_gt hz)])
  have hF : F (initialRemaining n |radialBias x| r.1.val+t) ≠ 0 := by
    intro hz
    apply hf
    have hz' : F (remainingTime |radialBias x| (((n:ℝ)-|radialBias x|)/2-(r.1.val:ℝ))+t)=0 := by
      simpa only [initialRemaining] using hz
    simp [zeroExtendedTransportProfile,transportProfile,hsite,hz']
  have hg : initialRemaining n |radialBias x| r.1.val ≤ h := by
    linarith [(hband _ hF).2]
  exact matchingCleanupGood_of_remainingTime x M hC hcard hsite.le hh hg

theorem transportedPacket_matching_bad_mass {n : ℕ} (x : Cube n) (F : ℝ → ℝ)
    (actual : EuclideanSpace ℂ (MatchingWalkPort n))
    {t p q h : ℝ} (hh : 0 ≤ h)
    (hband : ∀ z, F z ≠ 0 → p ≤ z ∧ z ≤ q) (hqh : q-t ≤ h) :
    (∑ port, if matchingCleanupGood x (decodeWalkMatching n port) h then 0
      else Complex.normSq (actual.ofLp port)) ≤
      ‖actual-sampledPhysicalPacket n x (zeroExtendedTransportProfile n (radialBias x) F t)‖^2 := by
  exact matching_bad_mass_le_radial_distance x
    (sampledRadialPacket n x (zeroExtendedTransportProfile n (radialBias x) F t)) actual
    (fun M => matchingCleanupGood x M h)
    (fun r hr M hC hcard => transportedPacket_matching_good x F hh hband hqh r hr M hC hcard)

#print axioms matchingCleanupGood_of_remainingTime
#print axioms transportedPacket_matching_good
#print axioms transportedPacket_matching_bad_mass
end
end AiMath.Quantum.Hamming
