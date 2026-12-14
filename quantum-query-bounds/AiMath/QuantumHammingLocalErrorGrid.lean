module

public import AiMath.QuantumHammingLocalErrorUniform
public import AiMath.QuantumHammingLocalErrorSupport
public import AiMath.QuantumHammingGridBound

@[expose] public section

namespace AiMath.Quantum.Hamming
open Set
noncomputable section
open scoped ContDiff BigOperators

private theorem pair_square_le (v : ℝ × ℝ) :
    v.1^2+v.2^2 ≤ (realPairL1 v)^2 := by
  dsimp [realPairL1]
  nlinarith [sq_abs v.1,sq_abs v.2,mul_nonneg (abs_nonneg v.1) (abs_nonneg v.2)]

/-- The literal finite-grid squared norm of both real coin components. -/
theorem pair_field_grid_bound {N : ℕ} {a c sigma M : ℝ} {v : ℝ → ℝ × ℝ}
    (hac : a ≤ c) (hM : 0 ≤ M) (hband : vectorErrorBand a c v)
    (hpoint : ∀ x, realPairL1 (v x) ≤ M) :
    (∑ j : Fin N, (((v ((j.val:ℝ)+sigma)).1)^2+((v ((j.val:ℝ)+sigma)).2)^2)) ≤
      (c-a+1)*M^2 := by
  have hscalarBand : ∀ x, realPairL1 (v x) ≠ 0 → a ≤ x ∧ x ≤ c := by
    intro x hn
    apply hband x
    intro hz
    exact hn (by simp [realPairL1,hz])
  have hs := shifted_grid_square_sum_le (N:=N) (σ:=sigma) hac hM hscalarBand
    (fun x => by rw [abs_of_nonneg (by dsimp [realPairL1]; positivity)]; exact hpoint x)
  have hsum : (∑ j : Fin N, (((v ((j.val:ℝ)+sigma)).1)^2+((v ((j.val:ℝ)+sigma)).2)^2)) ≤
      ∑ j : Fin N, (realPairL1 (v ((j.val:ℝ)+sigma)))^2 := by
    apply Finset.sum_le_sum
    intro j _
    exact pair_square_le _
  exact hsum.trans hs

/-- The actual sampled two-step remainder, from its true support and
strict coefficient geometry enlarged by four physical x sites. -/
theorem vectorTwoStepRemainder_grid_bound {N : ℕ} {n b t p q sigma ell B Bmax D C : ℝ}
    {F : ℝ → ℝ} (ht : t < p) (hpq : p ≤ q)
    (hell : 0 < ell) (hB : 0 < B) (hD : 0 < D) (hC : 0 ≤ C) (hBcap : Bmax ≤ 2)
    (hband : ∀ z, F z ≠ 0 → p ≤ z ∧ z ≤ q)
    (hgeom : transportJetGeometry n b B Bmax D
      (Icc (((n-|b|)/2-inverseRemainingTime |b| (q-t))-4)
        (((n-|b|)/2-inverseRemainingTime |b| (p-t))+4)))
    (hF : ContDiff ℝ ∞ F)
    (hjets : ∀ i ≤ 3, ∀ z, |iteratedDeriv i F z| ≤ C/(ell^i*Real.sqrt ell)) :
    let u := vectorPacket n b (zeroExtendedTransportProfile n b F t)
    (∑ j : Fin N,
      (((vectorTwoStepRemainder n b u ((j.val:ℝ)+sigma)).1)^2+
        ((vectorTwoStepRemainder n b u ((j.val:ℝ)+sigma)).2)^2)) ≤
      (inverseRemainingTime |b| (q-t)-inverseRemainingTime |b| (p-t)+5)*
        (10000000*Bmax*localPacketHeight ell B C*(localPacketRate ell B D)^3)^2 := by
  let a := (n-|b|)/2-inverseRemainingTime |b| (q-t)
  let c := (n-|b|)/2-inverseRemainingTime |b| (p-t)
  let u := vectorPacket n b (zeroExtendedTransportProfile n b F t)
  let R := vectorTwoStepRemainder n b u
  let M := 10000000*Bmax*localPacketHeight ell B C*(localPacketRate ell B D)^3
  change transportJetGeometry n b B Bmax D (Icc (a-4) (c+4)) at hgeom
  have horder := inverseRemainingTime_mono (d:=|b|) (show 0 ≤ p-t by linarith)
    (show p-t ≤ q-t by linarith)
  have hac : a ≤ c := by dsimp [a,c]; linarith
  have haI : a ∈ Icc (a-4) (c+4) := ⟨by linarith,by linarith⟩
  have hba := (hgeom a haI).1
  have hBhi := (hgeom a haI).2.2.1
  have hBmax : 0 < Bmax := (beta_pos ((abs_nonneg b).trans_lt hba) hba).trans_le hBhi
  have hM : 0 ≤ M := by dsimp [M,localPacketHeight,localPacketRate]; positivity
  have hfband : scalarErrorBand a c (zeroExtendedTransportProfile n b F t) := by
    intro y hy
    exact zeroExtendedTransportProfile_support ht hband hy
  have huband : vectorErrorBand a c u := vectorPacket_errorBand hfband
  have hRband : vectorErrorBand (a-2) (c+2) R := vectorTwoStepRemainder_errorBand huband
  have hpoint : ∀ x, realPairL1 (R x) ≤ M := by
    intro x
    by_cases hz : R x=0
    · simpa [hz,realPairL1] using hM
    · have hloc := hRband x hz
      have hg : transportJetGeometry n b B Bmax D (Icc (x-2) (x+2)) := by
        intro y hy
        apply hgeom y
        constructor <;> linarith [hloc.1,hloc.2,hy.1,hy.2]
      exact vectorTwoStepRemainder_uniform_bound (t:=t) hell hB hD hC hBcap hg hF hjets
  have hh := pair_field_grid_bound (N:=N) (sigma:=sigma)
    (show a-2 ≤ c+2 by linarith) hM hRband hpoint
  have heq : c-a+5=inverseRemainingTime |b| (q-t)-inverseRemainingTime |b| (p-t)+5 := by
    dsimp [a,c]
    ring
  change (∑ j : Fin N, (((R ((j.val:ℝ)+sigma)).1)^2+((R ((j.val:ℝ)+sigma)).2)^2)) ≤
    (inverseRemainingTime |b| (q-t)-inverseRemainingTime |b| (p-t)+5)*M^2
  rw [← heq]
  convert hh using 1 <;> ring

#print axioms pair_field_grid_bound
#print axioms vectorTwoStepRemainder_grid_bound
end
end AiMath.Quantum.Hamming
