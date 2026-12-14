module

public import AiMath.QuantumHammingLocalErrorJetAlgebra
public import AiMath.QuantumHammingLocalErrorEnvelope
public import AiMath.QuantumHammingLocalErrorBasis
public import AiMath.QuantumHammingConsistencyThirdBounds

@[expose] public section

set_option maxHeartbeats 800000
namespace AiMath.Quantum.Hamming
noncomputable section
open scoped ContDiff

/-- The actual beta, mu' and mu'' coefficient jets, with one common
nonnegative inverse-length rate. No coefficient derivatives are supplied
as assumptions. -/
theorem actual_coefficient_scalarJetBounds {n b x B A : ℝ}
    (hb : |b| < n-2*x) (hA : 0 ≤ A) (hgap : 1/interiorGap n b x ≤ A)
    (hBhi : beta n b x ≤ B) :
    scalarJetBound 3 (beta n b) x (32*B) A ∧
      scalarJetBound 2 (deriv (mu n b)) x (8*B*A) A ∧
      scalarJetBound 1 (deriv (deriv (mu n b))) x (8*B*A^2) A := by
  have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hb
  have hBx := beta_pos hr hb
  have hD := interiorGap_pos hb
  have hB : 0 < B := hBx.trans_le hBhi
  have hInv : 0 ≤ 1/interiorGap n b x := by positivity
  have hInv2 := (sq_le_sq₀ hInv hA).2 hgap
  have hInv3 : (1/interiorGap n b x)^3 ≤ A^3 := by gcongr
  have hR1 : beta n b x/interiorGap n b x ≤ B*A := by
    convert mul_le_mul hBhi hgap hInv hB.le using 1 <;> ring
  have hR2 : beta n b x/(interiorGap n b x)^2 ≤ B*A^2 := by
    convert mul_le_mul hBhi hInv2 (sq_nonneg _) hB.le using 1 <;> ring
  have hR3 : beta n b x/(interiorGap n b x)^3 ≤ B*A^3 := by
    convert mul_le_mul hBhi hInv3 (pow_nonneg hInv 3) hB.le using 1 <;> ring
  have hb0 : |beta n b x| ≤ 32*B := by rw [abs_of_pos hBx]; nlinarith
  have hb1 : |deriv (beta n b) x| ≤ 32*B*A := by
    have h := (beta_deriv_abs_le_gap hr hb).trans hR1
    nlinarith [mul_nonneg hB.le hA]
  have hb2 : |deriv (deriv (beta n b)) x| ≤ 32*B*A^2 := by
    have h := beta_deriv_two_abs_le_gap hr hb
    have hn : 0 ≤ B*A^2 := by positivity
    ring_nf at h hR2 hn ⊢
    linarith
  have hb3 : |deriv (deriv (deriv (beta n b))) x| ≤ 32*B*A^3 := by
    have h := beta_deriv_three_abs_le_gap hr hb
    have hn : 0 ≤ B*A^3 := by positivity
    ring_nf at h hR3 hn ⊢
    linarith
  have hm1 : |deriv (mu n b) x| ≤ 8*B*A := by
    have h := (mu_deriv_abs_le_gap hr hb).trans hR1
    nlinarith [mul_nonneg hB.le hA]
  have hm2 : |deriv (deriv (mu n b)) x| ≤ 8*B*A^2 := by
    have h := mu_deriv_two_abs_le_gap hr hb
    have hn : 0 ≤ B*A^2 := by positivity
    ring_nf at h hR2 hn ⊢
    linarith
  have hm3 : |deriv (deriv (deriv (mu n b))) x| ≤ 8*B*A^3 := by
    have h := mu_deriv_three_abs_le_gap hr hb
    have hn : 0 ≤ B*A^3 := by positivity
    ring_nf at h hR3 hn ⊢
    linarith
  refine ⟨?_,?_,?_⟩
  · intro i hi
    interval_cases i <;>
      simp only [iteratedDeriv_succ,iteratedDeriv_zero,pow_zero,pow_one,mul_one]
    · exact hb0
    · exact hb1
    · exact hb2
    · exact hb3
  · intro i hi
    interval_cases i <;>
      simp only [iteratedDeriv_succ,iteratedDeriv_zero,pow_zero,pow_one,mul_one]
    · exact hm1
    · convert hm2 using 1 <;> ring
    · convert hm3 using 1 <;> ring
  · intro i hi
    interval_cases i <;>
      simp only [iteratedDeriv_succ,iteratedDeriv_zero,pow_zero,pow_one,mul_one]
    · exact hm2
    · convert hm3 using 1 <;> ring

private theorem scalar_packet_jet_bounds {n b x H A : ℝ} {f : ℝ → ℝ}
    (hb : |b| < n-2*x) (hf : ContDiffAt ℝ 3 f x) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hgap : 1/interiorGap n b x ≤ A)
    (h0 : |f x| ≤ H) (h1 : |deriv f x| ≤ H*A)
    (h2 : |deriv (deriv f) x| ≤ 3*H*A^2)
    (h3 : |deriv (deriv (deriv f)) x| ≤ 23*H*A^3) :
    scalarJetBound 3 (packetUp n b f) x (100*H) A ∧
      scalarJetBound 3 (packetDown n b f) x (100*H) A := by
  have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hb
  have hD := interiorGap_pos hb
  have hB1 := beta_le_one hr hb
  have hInv : 0 ≤ 1/interiorGap n b x := by positivity
  have hInv2 : 1/(interiorGap n b x)^2 ≤ A^2 := by
    simpa only [div_pow,one_pow] using (sq_le_sq₀ hInv hA).2 hgap
  have hInv3 : 1/(interiorGap n b x)^3 ≤ A^3 := by
    have h : (1/interiorGap n b x)^3 ≤ A^3 := by gcongr
    simpa only [div_pow,one_pow] using h
  have hR1 := (div_le_div_of_nonneg_right hB1 hD.le).trans hgap
  have hR2 := (div_le_div_of_nonneg_right hB1 (sq_nonneg (interiorGap n b x))).trans hInv2
  have hR3 := (div_le_div_of_nonneg_right hB1 (pow_nonneg hD.le 3)).trans hInv3
  have hp0 : |packetUp n b f x|+|packetDown n b f x| ≤ 2*H := by
    have hm := mul_le_mul (basis_l1_bound hb) h0 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    convert hm using 1
    · dsimp [packetUp,packetDown]
      simp only [abs_mul]
      ring
  have hp1 : |deriv (packetUp n b f) x|+|deriv (packetDown n b f) x| ≤ 3*H*A := by
    have hp := packet_first_derivative_bound hb hf
    have hm := mul_le_mul hR1 h0 (abs_nonneg _) hA
    ring_nf at hp hm h1 ⊢
    nlinarith only [hp,hm,h1]
  have hp2 : |deriv (deriv (packetUp n b f)) x|+|deriv (deriv (packetDown n b f)) x| ≤ 14*H*A^2 := by
    have hp := packet_second_derivative_bound hb hf
    have hm0 := mul_le_mul hR2 h0 (abs_nonneg _) (sq_nonneg A)
    have hm1 := mul_le_mul hR1 h1 (abs_nonneg _) hA
    ring_nf at hp hm0 hm1 h2 ⊢
    nlinarith only [hp,hm0,hm1,h2]
  have hp3 : |deriv (deriv (deriv (packetUp n b f))) x|+
      |deriv (deriv (deriv (packetDown n b f))) x| ≤ 97*H*A^3 := by
    have hp := packet_third_derivative_bound hb hf
    have hm0 := mul_le_mul hR3 h0 (abs_nonneg _) (pow_nonneg hA 3)
    have hm1 := mul_le_mul hR2 h1 (abs_nonneg _) (sq_nonneg A)
    have hm2 := mul_le_mul hR1 h2 (abs_nonneg _) hA
    ring_nf at hp hm0 hm1 hm2 h3 ⊢
    nlinarith only [hp,hm0,hm1,hm2,h3]
  have hcommon : ∀ i ≤ 3,
      |iteratedDeriv i (packetUp n b f) x|+|iteratedDeriv i (packetDown n b f) x| ≤ 100*H*A^i := by
    intro i hi
    interval_cases i <;>
      simp only [iteratedDeriv_succ,iteratedDeriv_zero,pow_zero,pow_one,mul_one]
    · linarith
    · nlinarith [mul_nonneg hH hA]
    · nlinarith [mul_nonneg hH (sq_nonneg A)]
    · nlinarith [mul_nonneg hH (pow_nonneg hA 3)]
  constructor
  · intro i hi
    have h := hcommon i hi
    linarith [abs_nonneg (iteratedDeriv i (packetDown n b f) x)]
  · intro i hi
    have h := hcommon i hi
    linarith [abs_nonneg (iteratedDeriv i (packetUp n b f) x)]

/-- Coarse common jets of the actual zero-cut packet components, fully
instantiated from the actual initial coordinate profile and speed/gap. -/
theorem zeroExtended_packet_scalarJetBounds {n b t x ell B D C : ℝ} {F : ℝ → ℝ}
    (hb : |b| < n-2*x) (hell : 0 < ell) (hB : 0 < B) (hD : 0 < D) (hC : 0 ≤ C)
    (hBlo : B ≤ beta n b x) (hDlo : D ≤ interiorGap n b x)
    (hF : ContDiff ℝ ∞ F)
    (hjets : ∀ i ≤ 3, ∀ z, |iteratedDeriv i F z| ≤ C/(ell^i*Real.sqrt ell)) :
    scalarJetBound 3 (packetUp n b (zeroExtendedTransportProfile n b F t)) x
        (100*localPacketHeight ell B C) (localPacketRate ell B D) ∧
      scalarJetBound 3 (packetDown n b (zeroExtendedTransportProfile n b F t)) x
        (100*localPacketHeight ell B C) (localPacketRate ell B D) := by
  have he := zeroExtendedTransportProfile_eventuallyEq (F:=F) (t:=t) hb
  have hf : ContDiffAt ℝ 3 (zeroExtendedTransportProfile n b F t) x :=
    ((contDiffAt_transportProfile hb hF).of_le (by simp)).congr_of_eventuallyEq he
  obtain ⟨h0,h1,h2,h3⟩ := zeroExtendedProfile_local_jet_envelopes hb hell hB hD hC hBlo hDlo hF hjets
  have hH : 0 ≤ localPacketHeight ell B C := by unfold localPacketHeight; positivity
  have hA : 0 ≤ localPacketRate ell B D := by unfold localPacketRate; positivity
  have hgap : 1/interiorGap n b x ≤ localPacketRate ell B D := by
    have hi := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) hD hDlo
    have hn : 0 ≤ 1/(ell*B) := by positivity
    unfold localPacketRate
    linarith
  exact scalar_packet_jet_bounds hb hf hH hA hgap h0 h1 h2 h3

#print axioms actual_coefficient_scalarJetBounds
#print axioms zeroExtended_packet_scalarJetBounds
end
end AiMath.Quantum.Hamming
