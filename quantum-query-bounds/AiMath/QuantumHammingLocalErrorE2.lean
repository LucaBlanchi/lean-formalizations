module

public import AiMath.QuantumHammingTransportCoordinate
public import AiMath.QuantumHammingTransportGradient
public import AiMath.QuantumHammingConsistencyCurvature
public import AiMath.QuantumHammingTimeGeometry
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

set_option maxHeartbeats 800000
namespace AiMath.Quantum.Hamming
noncomputable section
open scoped ContDiff BigOperators

/-- The actual E2 term for the actual transported packet. Its speed
prefactor is preserved for the subsequent time-to-position summation. -/
theorem actualSecondError_transport_bound {n b t x : ℝ} {F : ℝ → ℝ}
    (hb : |b| < n-2*x) (hF : ContDiff ℝ ∞ F) :
    |(actualSecondError n b x (transportProfile n b F t)).1|+
      |(actualSecondError n b x (transportProfile n b F t)).2| ≤
      beta n b x/Real.sqrt (beta n b x)*
        (4*|deriv F (transportCoordinate n b t x)|/(beta n b x*interiorGap n b x)+
          10*|F (transportCoordinate n b t x)|/(interiorGap n b x)^2) := by
  have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hb
  have hB := beta_pos hr hb
  have hD := interiorGap_pos hb
  have hS := Real.sqrt_pos.2 hB
  have hFd : HasDerivAt F (deriv F (transportCoordinate n b t x))
      (transportCoordinate n b t x) :=
    (hF.differentiable (by simp) _).hasDerivAt
  have hg := transportProfile_gradient_bound hb hFd
  have hp : |transportProfile n b F t x| =
      |F (transportCoordinate n b t x)|/Real.sqrt (beta n b x) := by
    simp only [transportProfile,transportCoordinate,abs_div,abs_of_pos hS]
  calc
    _ ≤ 4*beta n b x/interiorGap n b x*|deriv (transportProfile n b F t) x|+
        6*beta n b x/(interiorGap n b x)^2*|transportProfile n b F t x| :=
      actualSecondError_gap_bound hr hb _
    _ ≤ 4*beta n b x/interiorGap n b x*
        ((|deriv F (transportCoordinate n b t x)|/beta n b x+
          |F (transportCoordinate n b t x)|/interiorGap n b x)/Real.sqrt (beta n b x))+
        6*beta n b x/(interiorGap n b x)^2*
          (|F (transportCoordinate n b t x)|/Real.sqrt (beta n b x)) := by
      rw [hp]
      exact add_le_add (mul_le_mul_of_nonneg_left hg (by positivity)) le_rfl
    _ = _ := by field_simp [hB.ne',hD.ne',hS.ne'] <;> ring

/-- The zero-cut packet has exactly the same actual E2 in the open
physical interior; no global identity for the raw mirrored branch is used. -/
theorem actualSecondError_zeroExtended_eq {n b t x : ℝ} {F : ℝ → ℝ}
    (hb : |b| < n-2*x) :
    actualSecondError n b x (zeroExtendedTransportProfile n b F t)=
      actualSecondError n b x (transportProfile n b F t) := by
  have he := zeroExtendedTransportProfile_eventuallyEq (F:=F) (t:=t) hb
  simp only [actualSecondError,he.eq_of_nhds,he.deriv_eq]

def zeroExtendedSecondErrorNorm (n b : ℝ) (F : ℝ → ℝ) (t x : ℝ) : ℝ :=
  |(actualSecondError n b x (zeroExtendedTransportProfile n b F t)).1|+
    |(actualSecondError n b x (zeroExtendedTransportProfile n b F t)).2|

/-- Support of E2 is obtained from the support of the actual packet and
its actual derivative, not from an assumed localization of the error. -/
theorem zeroExtendedSecondErrorNorm_support {n b t p q x : ℝ} {F : ℝ → ℝ}
    (ht : t < p) (hband : ∀ z, F z ≠ 0 → p ≤ z ∧ z ≤ q)
    (hne : zeroExtendedSecondErrorNorm n b F t x ≠ 0) :
    (n-|b|)/2-inverseRemainingTime |b| (q-t) ≤ x ∧
      x ≤ (n-|b|)/2-inverseRemainingTime |b| (p-t) := by
  let f := zeroExtendedTransportProfile n b F t
  have hfband : ∀ y, f y ≠ 0 →
      (n-|b|)/2-inverseRemainingTime |b| (q-t) ≤ y ∧
        y ≤ (n-|b|)/2-inverseRemainingTime |b| (p-t) :=
    fun y hy => zeroExtendedTransportProfile_support ht hband hy
  have hfdband : ∀ y, deriv f y ≠ 0 →
      (n-|b|)/2-inverseRemainingTime |b| (q-t) ≤ y ∧
        y ≤ (n-|b|)/2-inverseRemainingTime |b| (p-t) := by
    simpa only [iteratedDeriv_one] using iteratedDeriv_support_band hfband 1
  by_contra hout
  have hz : f x=0 := by
    by_contra hh
    exact hout (hfband x hh)
  have hdz : deriv f x=0 := by
    by_contra hh
    exact hout (hfdband x hh)
  apply hne
  change |(actualSecondError n b x f).1|+|(actualSecondError n b x f).2|=0
  simp [actualSecondError,rotatedError,hz,hdz]

/-- A global bound for the actual zero-cut E2. Both the minimum clearance
and speed range come from its explicit support, not from assumptions on
the error or the unknown input's state. -/
theorem zeroExtendedSecondErrorNorm_endpoint_bound {n b t p q x M0 M1 : ℝ}
    {F : ℝ → ℝ} (ht : t < p) (hpq : p ≤ q)
    (hband : ∀ z, F z ≠ 0 → p ≤ z ∧ z ≤ q)
    (hF : ContDiff ℝ ∞ F) (h0 : ∀ z, |F z| ≤ M0) (h1 : ∀ z, |deriv F z| ≤ M1) :
    zeroExtendedSecondErrorNorm n b F t x ≤
      remainingSpeed |b| (q-t)/Real.sqrt (remainingSpeed |b| (p-t))*
        (4*M1/(remainingSpeed |b| (p-t)*inverseRemainingTime |b| (p-t))+
          10*M0/(inverseRemainingTime |b| (p-t))^2) := by
  have ha : 0 < p-t := by linarith
  have hb : 0 < q-t := by linarith
  have hBa := remainingSpeed_pos (d:=|b|) ha
  have hBb := remainingSpeed_pos (d:=|b|) hb
  have hDa := inverseRemainingTime_pos (abs_nonneg b) ha
  have hSa := Real.sqrt_pos.2 hBa
  have hM0 : 0 ≤ M0 := (abs_nonneg _).trans (h0 0)
  have hM1 : 0 ≤ M1 := (abs_nonneg _).trans (h1 0)
  by_cases hz : zeroExtendedSecondErrorNorm n b F t x=0
  · rw [hz]
    positivity
  · have hsupp := zeroExtendedSecondErrorNorm_support ht hband hz
    have hint : |b| < n-2*x := by linarith [hsupp.2]
    have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hint
    have hBx := beta_pos hr hint
    have hDx := interiorGap_pos hint
    have hSx := Real.sqrt_pos.2 hBx
    have hlo := remainingSpeed_le_beta ha hsupp.2
    have hhi := beta_antitone_interior hsupp.1 hint
    rw [beta_inverseRemainingTime hb] at hhi
    have hdelta : inverseRemainingTime |b| (p-t) ≤ interiorGap n b x := by
      dsimp [interiorGap]
      linarith [hsupp.2]
    have hroot := Real.sqrt_le_sqrt hlo
    have hfactor : beta n b x/Real.sqrt (beta n b x) ≤
        remainingSpeed |b| (q-t)/Real.sqrt (remainingSpeed |b| (p-t)) := by
      calc
        _ ≤ remainingSpeed |b| (q-t)/Real.sqrt (beta n b x) :=
          div_le_div_of_nonneg_right hhi hSx.le
        _ ≤ _ := div_le_div_of_nonneg_left hBb.le hSa hroot
    have hinner :
        4*|deriv F (transportCoordinate n b t x)|/(beta n b x*interiorGap n b x)+
          10*|F (transportCoordinate n b t x)|/(interiorGap n b x)^2 ≤
        4*M1/(remainingSpeed |b| (p-t)*inverseRemainingTime |b| (p-t))+
          10*M0/(inverseRemainingTime |b| (p-t))^2 := by
      gcongr
      · exact h1 _
      · exact h0 _
    unfold zeroExtendedSecondErrorNorm
    rw [actualSecondError_zeroExtended_eq hint]
    exact (actualSecondError_transport_bound hint hF).trans
      (mul_le_mul hfactor hinner (by positivity) (by positivity))

/-- The literal finite-grid squared E2 norm, including both coin
coordinates, with concrete characteristic endpoint parameters. -/
theorem zeroExtendedSecondError_grid_bound {N : ℕ} {n b t p q sigma M0 M1 : ℝ}
    {F : ℝ → ℝ} (ht : t < p) (hpq : p ≤ q)
    (hband : ∀ z, F z ≠ 0 → p ≤ z ∧ z ≤ q)
    (hF : ContDiff ℝ ∞ F) (h0 : ∀ z, |F z| ≤ M0) (h1 : ∀ z, |deriv F z| ≤ M1) :
    (∑ j : Fin N,
      (((actualSecondError n b ((j.val:ℝ)+sigma) (zeroExtendedTransportProfile n b F t)).1)^2+
      ((actualSecondError n b ((j.val:ℝ)+sigma) (zeroExtendedTransportProfile n b F t)).2)^2)) ≤
      (inverseRemainingTime |b| (q-t)-inverseRemainingTime |b| (p-t)+1)*
        (remainingSpeed |b| (q-t)/Real.sqrt (remainingSpeed |b| (p-t))*
          (4*M1/(remainingSpeed |b| (p-t)*inverseRemainingTime |b| (p-t))+
            10*M0/(inverseRemainingTime |b| (p-t))^2))^2 := by
  have ha : 0 < p-t := by linarith
  have hb : 0 < q-t := by linarith
  have horder := inverseRemainingTime_mono (d:=|b|) ha.le
    (show p-t ≤ q-t by linarith)
  have hM0 : 0 ≤ M0 := (abs_nonneg _).trans (h0 0)
  have hM1 : 0 ≤ M1 := (abs_nonneg _).trans (h1 0)
  have hBa := remainingSpeed_pos (d:=|b|) ha
  have hBb := remainingSpeed_pos (d:=|b|) hb
  have hDa := inverseRemainingTime_pos (abs_nonneg b) ha
  have hpoint : ∀ x,
      |zeroExtendedSecondErrorNorm n b F t x| ≤
        remainingSpeed |b| (q-t)/Real.sqrt (remainingSpeed |b| (p-t))*
          (4*M1/(remainingSpeed |b| (p-t)*inverseRemainingTime |b| (p-t))+
            10*M0/(inverseRemainingTime |b| (p-t))^2) := by
    intro x
    rw [abs_of_nonneg (by unfold zeroExtendedSecondErrorNorm; positivity)]
    exact zeroExtendedSecondErrorNorm_endpoint_bound ht hpq hband hF h0 h1
  have hgrid := shifted_grid_square_sum_le (N:=N) (σ:=sigma)
    (show (n-|b|)/2-inverseRemainingTime |b| (q-t) ≤
      (n-|b|)/2-inverseRemainingTime |b| (p-t) by linarith)
    (show 0 ≤ remainingSpeed |b| (q-t)/Real.sqrt (remainingSpeed |b| (p-t))*
      (4*M1/(remainingSpeed |b| (p-t)*inverseRemainingTime |b| (p-t))+
        10*M0/(inverseRemainingTime |b| (p-t))^2) by positivity)
    (fun x hx => zeroExtendedSecondErrorNorm_support ht hband hx) hpoint
  have hsq : (∑ j : Fin N,
      (((actualSecondError n b ((j.val:ℝ)+sigma) (zeroExtendedTransportProfile n b F t)).1)^2+
      ((actualSecondError n b ((j.val:ℝ)+sigma) (zeroExtendedTransportProfile n b F t)).2)^2)) ≤
      ∑ j : Fin N, (zeroExtendedSecondErrorNorm n b F t ((j.val:ℝ)+sigma))^2 := by
    apply Finset.sum_le_sum
    intro j _
    unfold zeroExtendedSecondErrorNorm
    have h := mul_nonneg
      (abs_nonneg ((actualSecondError n b ((j.val:ℝ)+sigma)
        (zeroExtendedTransportProfile n b F t)).1))
      (abs_nonneg ((actualSecondError n b ((j.val:ℝ)+sigma)
        (zeroExtendedTransportProfile n b F t)).2))
    nlinarith [sq_abs ((actualSecondError n b ((j.val:ℝ)+sigma)
      (zeroExtendedTransportProfile n b F t)).1),
      sq_abs ((actualSecondError n b ((j.val:ℝ)+sigma)
        (zeroExtendedTransportProfile n b F t)).2)]
  exact hsq.trans (by convert hgrid using 1 <;> ring)

/-- The E2 finite-grid estimate at the actual packet scale. The displayed
speed factor remains outside the local error bracket, as needed for the
weighted characteristic summation. -/
theorem zeroExtendedSecondError_grid_scale {N : ℕ} {n b t p q sigma ell K C0 C1 : ℝ}
    {F : ℝ → ℝ} (hell : 2 ≤ ell) (ha : ell ≤ p-t) (hpq : p ≤ q)
    (hwidth : q-p ≤ K*ell) (hbias : |b| ≤ ell^2)
    (hband : ∀ z, F z ≠ 0 → p ≤ z ∧ z ≤ q)
    (hF : ContDiff ℝ ∞ F)
    (h0 : ∀ z, |F z| ≤ C0/Real.sqrt ell)
    (h1 : ∀ z, |deriv F z| ≤ C1/(ell*Real.sqrt ell)) :
    (∑ j : Fin N,
      (((actualSecondError n b ((j.val:ℝ)+sigma) (zeroExtendedTransportProfile n b F t)).1)^2+
      ((actualSecondError n b ((j.val:ℝ)+sigma) (zeroExtendedTransportProfile n b F t)).2)^2)) ≤
      (K*(K+1)+1)*(K+1)^2*
        (remainingSpeed |b| (p-t)*
          (4*C1/(ell*remainingSpeed |b| (p-t)*inverseRemainingTime |b| (p-t))+
            10*C0/(inverseRemainingTime |b| (p-t))^2))^2 := by
  have hellpos : 0 < ell := by linarith
  have hapos : 0 < p-t := hellpos.trans_le ha
  have ht : t < p := by linarith
  have hBa := remainingSpeed_pos (d:=|b|) hapos
  have hBb := remainingSpeed_pos (d:=|b|) (show 0 < q-t by linarith)
  have hDa := inverseRemainingTime_pos (abs_nonneg b) hapos
  have hK : 0 ≤ K := by nlinarith
  have hratio : (q-t)/(p-t) ≤ K+1 := by
    apply (div_le_iff₀ hapos).2
    have hk := mul_le_mul_of_nonneg_left ha hK
    nlinarith
  have hspeed := (remainingSpeed_ratio (d:=|b|) hapos
    (show p-t ≤ q-t by linarith)).trans
      (mul_le_mul_of_nonneg_right hratio hBa.le)
  have hgeo := inverse_width_speed_scale hell ha
    (show p-t ≤ q-t by linarith) (show q-t-(p-t) ≤ K*ell by linarith)
    (abs_nonneg b) hbias
  have hraw := zeroExtendedSecondError_grid_bound (N:=N) (n:=n) (b:=b) (t:=t)
    (p:=p) (q:=q) (sigma:=sigma) ht hpq hband hF h0 h1
  let A := 4*C1/(ell*remainingSpeed |b| (p-t)*inverseRemainingTime |b| (p-t))+
    10*C0/(inverseRemainingTime |b| (p-t))^2
  have hmul := mul_le_mul_of_nonneg_right hgeo
    (show 0 ≤ (remainingSpeed |b| (q-t)*A)^2/ell by positivity)
  have hsq := (sq_le_sq₀ hBb.le
    (mul_nonneg (by positivity : 0 ≤ K+1) hBa.le)).2 hspeed
  have hcoef : 0 ≤ K*(K+1)+1 := by positivity
  have hfinal := mul_le_mul_of_nonneg_right hsq
    (show 0 ≤ (K*(K+1)+1)*A^2 by positivity)
  have hSell := Real.sqrt_pos.2 hellpos
  have hSBa := Real.sqrt_pos.2 hBa
  have hSellSq := Real.sq_sqrt hellpos.le
  have hSBaSq := Real.sq_sqrt hBa.le
  apply hraw.trans
  have hmid :
      (inverseRemainingTime |b| (q-t)-inverseRemainingTime |b| (p-t)+1)*
        (remainingSpeed |b| (q-t)/Real.sqrt (remainingSpeed |b| (p-t))*
          (4*(C1/(ell*Real.sqrt ell))/
            (remainingSpeed |b| (p-t)*inverseRemainingTime |b| (p-t))+
            10*(C0/Real.sqrt ell)/(inverseRemainingTime |b| (p-t))^2))^2 ≤
        (K*(K+1)+1)*(remainingSpeed |b| (q-t)*A)^2 := by
    convert hmul using 1
    · dsimp [A]
      generalize Real.sqrt ell=se at *
      generalize Real.sqrt (remainingSpeed |b| (p-t))=sb at *
      rw [← hSellSq,← hSBaSq]
      field_simp [hSell.ne',hSBa.ne',hDa.ne'] <;> ring
    · field_simp [hellpos.ne'] <;> ring
  apply hmid.trans
  convert hfinal using 1 <;> ring

#print axioms actualSecondError_transport_bound
#print axioms actualSecondError_zeroExtended_eq
#print axioms zeroExtendedSecondErrorNorm_support
#print axioms zeroExtendedSecondErrorNorm_endpoint_bound
#print axioms zeroExtendedSecondError_grid_bound
#print axioms zeroExtendedSecondError_grid_scale
end
end AiMath.Quantum.Hamming
