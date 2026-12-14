module

public import AiMath.QuantumHammingStoppingTime
public import AiMath.QuantumHammingInitialSupport

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

def initialRemaining (n d site : ℝ) : ℝ := remainingTime d ((n-d)/2-site)

theorem initialRemaining_sq {n d site : ℝ} (hd : 0 ≤ d)
    (hsite : site ≤ (n-d)/2) :
    4*(initialRemaining n d site)^2=(n-2*site)^2-d^2 := by
  have hq : 0 ≤ (n-d)/2-site := by linarith
  have he := Real.sq_sqrt (mul_nonneg hq (show 0 ≤ (n-d)/2-site+d by linarith))
  dsimp only [initialRemaining,remainingTime]
  nlinarith only [he]

theorem initialRemaining_three_eq {n d ell : ℝ} (hd : 0 ≤ d)
    (hDr : d ≤ n-6*ell) : initialRemaining n d (3*ell)=walkSchedule n d ell := by
  have h1 := initialRemaining_sq hd (show 3*ell ≤ (n-d)/2 by linarith)
  have h2 := walkSchedule_sq hd hDr
  have hp := remainingTime_nonneg d ((n-d)/2-3*ell)
  have hq := walkSchedule_nonneg n d ell
  change 0 ≤ initialRemaining n d (3*ell) at hp
  nlinarith only [h1,h2,hp,hq]

theorem walkSchedule_antitone_bias {n d D ell : ℝ} (hd : 0 ≤ d) (hdD : d ≤ D) :
    walkSchedule n D ell ≤ walkSchedule n d ell := by
  unfold walkSchedule
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  apply Real.sqrt_le_sqrt
  nlinarith

/-- The remaining-time coordinate grows at least as fast as physical
distance, including at zero bias. -/
theorem remainingTime_add_gap {d q h : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q) (hh : 0 ≤ h) :
    remainingTime d q+h ≤ remainingTime d (q+h) := by
  have h0 := Real.sq_sqrt (mul_nonneg hq (show 0 ≤ q+d by linarith))
  have h1 := Real.sq_sqrt (mul_nonneg (show 0 ≤ q+h by linarith)
    (show 0 ≤ q+h+d by linarith))
  have hp := remainingTime_nonneg d q
  have hp1 := remainingTime_nonneg d (q+h)
  change (remainingTime d q)^2=q*(q+d) at h0
  change (remainingTime d (q+h))^2=(q+h)*(q+h+d) at h1
  have hupper : 2*remainingTime d q ≤ 2*q+d := by
    nlinarith [sq_nonneg d]
  have hm := mul_nonneg hh (show 0 ≤ 2*q+d-2*remainingTime d q by linarith)
  nlinarith only [h0,h1,hp,hp1,hh,hm]

theorem initial_band_clearance {n d D ell : ℝ} (hd : 0 ≤ d) (hdD : d ≤ D)
    (hell : 0 ≤ ell) (hDr : D ≤ n-6*ell) :
    walkSchedule n D ell+ell ≤ initialRemaining n d (2*ell) := by
  have hq : 0 ≤ (n-d)/2-3*ell := by linarith
  have hh := remainingTime_add_gap hd hq hell
  have he : (n-d)/2-3*ell+ell=(n-d)/2-2*ell := by ring
  rw [he] at hh
  change initialRemaining n d (3*ell)+ell ≤ initialRemaining n d (2*ell) at hh
  rw [initialRemaining_three_eq hd (hdD.trans hDr)] at hh
  linarith [walkSchedule_antitone_bias (n:=n) (ell:=ell) hd hdD]

/-- Difference of squared spectral times controls the stopping-time error
from replacing the true bias by its coarse upper estimate. -/
theorem bias_stopping_discrepancy {n d D ell alpha : ℝ}
    (hn : 0 < n) (ha : 0 < alpha) (ha1 : alpha ≤ 1) (hd : 0 ≤ d)
    (hdD : d ≤ D) (hDn : D ≤ (1-alpha)*n) (hell : 6*ell ≤ alpha*n/2) :
    initialRemaining n d (3*ell)-walkSchedule n D ell ≤ (D^2-d^2)/(alpha*n) := by
  have hD : 0 ≤ D := hd.trans hdD
  have hlower := walkSchedule_lower hn ha ha1 hD hDn hell
  have hDr : D ≤ n-6*ell := by nlinarith [mul_pos ha hn]
  have htstar := initialRemaining_three_eq hd (hdD.trans hDr)
  have hmono := walkSchedule_antitone_bias (n:=n) (ell:=ell) hd hdD
  have hsqD := walkSchedule_sq hD hDr
  have hsqd := walkSchedule_sq hd (hdD.trans hDr)
  have hh := positive_root_difference_bound (walkSchedule_nonneg n D ell)
    hmono (show 0 < alpha*n/4 by positivity) hlower
    (show (walkSchedule n d ell)^2-(walkSchedule n D ell)^2≤(D^2-d^2)/4 by
      nlinarith only [hsqD,hsqd])
  rw [htstar]
  convert hh using 1 <;> field_simp [ha.ne',hn.ne'] <;> ring

theorem initial_band_width {n d D ell alpha : ℝ}
    (hn : 0 < n) (ha : 0 < alpha) (ha1 : alpha ≤ 1) (hd : 0 ≤ d)
    (hdD : d ≤ D) (hDn : D ≤ (1-alpha)*n) (hell : 0 ≤ ell)
    (hellsmall : 6*ell ≤ alpha*n/2) :
    initialRemaining n d ell-initialRemaining n d (3*ell) ≤ 8*ell/alpha := by
  have hD : 0 ≤ D := hd.trans hdD
  have hDr : D ≤ n-6*ell := by nlinarith [mul_pos ha hn]
  have hsite3 : 3*ell ≤ (n-d)/2 := by linarith
  have hsite1 : ell ≤ (n-d)/2 := by linarith
  have hsq1 := initialRemaining_sq hd hsite1
  have hsq3 := initialRemaining_sq hd hsite3
  have hmono : initialRemaining n d (3*ell) ≤ initialRemaining n d ell := by
    apply remainingTime_mono hd (by linarith : 0 ≤ (n-d)/2-3*ell)
    linarith
  have hv : 0 ≤ initialRemaining n d (3*ell) := remainingTime_nonneg _ _
  have hlow : alpha*n/4 ≤ initialRemaining n d (3*ell) := by
    rw [initialRemaining_three_eq hd (hdD.trans hDr)]
    exact (walkSchedule_lower hn ha ha1 hD hDn hellsmall).trans
      (walkSchedule_antitone_bias hd hdD)
  have hdiff : (initialRemaining n d ell)^2-(initialRemaining n d (3*ell))^2≤2*ell*n := by
    nlinarith [sq_nonneg ell]
  have hh := positive_root_difference_bound hv hmono
    (show 0 < alpha*n/4 by positivity) hlow hdiff
  convert hh using 1 <;> field_simp [ha.ne',hn.ne'] <;> ring

theorem stopping_endpoint_bounds {n d D ell alpha : ℝ}
    (hn : 0 < n) (ha : 0 < alpha) (ha1 : alpha ≤ 1) (hd : 0 ≤ d)
    (hdD : d ≤ D) (hDn : D ≤ (1-alpha)*n) (hell : 0 ≤ ell)
    (hellsmall : 6*ell ≤ alpha*n/2) :
    ell ≤ initialRemaining n d (2*ell)-(evenWalkTime n D ell:ℝ) ∧
      initialRemaining n d ell-(evenWalkTime n D ell:ℝ)≤
        8*ell/alpha+(D^2-d^2)/(alpha*n)+2 := by
  have hD : 0 ≤ D := hd.trans hdD
  have hDr : D ≤ n-6*ell := by nlinarith [mul_pos ha hn]
  have hround := evenWalkTime_bounds n D ell
  have hclear := initial_band_clearance hd hdD hell hDr
  have hwidth := initial_band_width hn ha ha1 hd hdD hDn hell hellsmall
  have hdisc := bias_stopping_discrepancy hn ha ha1 hd hdD hDn hellsmall
  constructor <;> linarith

#print axioms initial_band_clearance
#print axioms bias_stopping_discrepancy
#print axioms stopping_endpoint_bounds
end
end AiMath.Quantum.Hamming
