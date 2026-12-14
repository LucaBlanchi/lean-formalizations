module

public import AiMath.QuantumHammingInitialProfileHighBounds
public import AiMath.QuantumHammingInitialProfileBounds

@[expose] public section

open scoped ContDiff
namespace AiMath.Quantum.Hamming
noncomputable section

/-- A single constant for all four required jets of the actual initial
profile, uniform in dimension, bias and packet width. -/
theorem discreteInitialProfile_uniform_jets :
    ∃ C : ℝ, 0≤C ∧ ∀ (N : ℕ) (n b ell : ℝ), 8≤ell → 2*ell<(N:ℝ) →
      3*ell≤(n-|b|)/2 → ∀ i≤3, ∀ y : ℝ,
        |iteratedDeriv i (initialProfile n b (discretePacketProfile N ell)) y|≤
          C/(ell^i*Real.sqrt ell) := by
  obtain ⟨C,hC,hφ⟩ := packetBump_derivative_bound 3
  refine ⟨135*C,by positivity,?_⟩
  intro N n b ell hell hN hwall i hi y
  have hellp : 0<ell := by linarith
  have hs : 0<Real.sqrt ell := Real.sqrt_pos.2 hellp
  have hs8 : 0<Real.sqrt (ell/8) := Real.sqrt_pos.2 (by positivity)
  let M := C/Real.sqrt (ell/8)
  let f := discretePacketProfile N ell
  have hM : 0≤M := by dsimp [M]; positivity
  have hjet (q : ℕ) (hq : q≤3) (x : ℝ) :
      |iteratedDeriv q f x|≤M/ell^q := by
    have hh := discretePacketProfile_jet_bound hell hN (hφ q hq) (x:=x)
    convert hh using 1 <;> first | rfl | (dsimp [M]; ring)
  have h0 (x : ℝ) : |f x|≤M := by simpa using hjet 0 (by omega) x
  have h1 (x : ℝ) : |deriv f x|≤M/ell := by simpa using hjet 1 (by omega) x
  have h2 (x : ℝ) : |deriv (deriv f) x|≤M/ell^2 := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hjet 2 (by omega) x
  have h3 (x : ℝ) : |deriv (deriv (deriv f)) x|≤M/ell^3 := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hjet 3 (by omega) x
  have hf : ContDiff ℝ ∞ f := discretePacketProfile_smooth N ell
  have hband : ∀ x, f x≠0 → ell≤x ∧ x≤2*ell :=
    fun _ hx => discretePacketProfile_band hellp hx
  have hroot : Real.sqrt ell≤3*Real.sqrt (ell/8) := by
    have he := Real.sq_sqrt hellp.le
    have he8 := Real.sq_sqrt (show 0≤ell/8 by positivity)
    nlinarith [Real.sqrt_nonneg ell,Real.sqrt_nonneg (ell/8)]
  have hMbound : M≤3*C/Real.sqrt ell := by
    apply (div_le_div_iff₀ hs8 hs).2
    nlinarith [mul_le_mul_of_nonneg_left hroot hC]
  have hfinal (A : ℝ) (q : ℕ) (hA0 : 0≤A) (hA : A≤45) :
      A*M/ell^q≤135*C/(ell^q*Real.sqrt ell) := by
    calc
      _ ≤ A*(3*C/Real.sqrt ell)/ell^q := by gcongr
      _ = (3*A*C)/(ell^q*Real.sqrt ell) := by ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity : 0≤ell^q*Real.sqrt ell)
        nlinarith [mul_le_mul_of_nonneg_right hA hC]
  interval_cases i
  · have hh := initialProfile_abs_le (n:=n) (b:=b) (y:=y) hM h0
    simpa only [iteratedDeriv_zero,pow_zero,one_mul] using
      hh.trans (by simpa using hfinal 1 0 (by norm_num) (by norm_num))
  · have hh := deriv_initialProfile_abs_le hellp hwall hf hband hM
      (by positivity : 0≤M/ell) h0 h1 (y:=y)
    have he : M/ell+M/(2*ell)=(3/2:ℝ)*M/ell := by ring
    rw [he] at hh
    simpa using hh.trans (by simpa using hfinal (3/2) 1 (by norm_num) (by norm_num))
  · have hh := initialProfile_jet_two_bound hellp hwall hf hband hM
      (by positivity : 0≤M/ell) (by positivity : 0≤M/ell^2) h0 h1 h2 (y:=y)
    have he : M/ell^2+2/ell*(M/ell)+3/ell^2*M=6*M/ell^2 := by ring
    rw [he] at hh
    exact hh.trans (hfinal 6 2 (by norm_num) (by norm_num))
  · have hh := initialProfile_jet_three_bound hellp hwall hf hband hM
      (by positivity : 0≤M/ell) (by positivity : 0≤M/ell^2)
      (by positivity : 0≤M/ell^3) h0 h1 h2 h3 (y:=y)
    have he : M/ell^3+5/ell*(M/ell^2)+16/ell^2*(M/ell)+23/ell^3*M=45*M/ell^3 := by ring
    rw [he] at hh
    exact hh.trans (hfinal 45 3 (by norm_num) (by norm_num))

#print axioms discreteInitialProfile_uniform_jets
end
end AiMath.Quantum.Hamming
