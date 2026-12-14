module

public import AiMath.QuantumHammingInitialJetThirdBound
public import AiMath.QuantumHammingInitialDerivativeSupport

@[expose] public section

open scoped ContDiff
namespace AiMath.Quantum.Hamming
noncomputable section

theorem initialProfile_jet_bound_of_band {n b ell B y : ℝ} {f : ℝ → ℝ}
    (hell : 0<ell) (hgap : 2*ell<(n-|b|)/2) (hf : ContDiff ℝ ∞ f)
    (hband : ∀ x, f x≠0 → ell≤x ∧ x≤2*ell) (m : ℕ) (hB : 0≤B)
    (hjet : ∀ x, ell≤x → x≤2*ell → |initialProfileJet n b f m x|≤B) :
    |iteratedDeriv m (initialProfile n b f) y|≤B := by
  by_cases hz : iteratedDeriv m (initialProfile n b f) y=0
  · simpa [hz] using hB
  obtain ⟨hy,hlo,hhi⟩ := initialProfile_derivative_site_band hell hgap hband m hz
  have hb := initialCoordinate_interior (n:=n) (b:=b) hy
  have hr : 0<n-2*initialCoordinate n b y := (abs_nonneg b).trans_lt hb
  have hs : Real.sqrt (beta n b (initialCoordinate n b y))≤1 := by
    simpa using Real.sqrt_le_sqrt (beta_le_one hr hb)
  rw [iteratedDeriv_initialProfile hf m hy,initialProfile,if_pos hy,
    abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ 1*B := mul_le_mul hs (hjet _ hlo hhi) (abs_nonneg _) (by norm_num)
    _ = _ := one_mul B

theorem initialProfile_jet_two_bound {n b ell M0 M1 M2 y : ℝ} {f : ℝ → ℝ}
    (hell : 0<ell) (hwall : 3*ell≤(n-|b|)/2) (hf : ContDiff ℝ ∞ f)
    (hband : ∀ x, f x≠0 → ell≤x ∧ x≤2*ell)
    (hM0 : 0≤M0) (hM1 : 0≤M1) (hM2 : 0≤M2)
    (h0 : ∀ x, |f x|≤M0) (h1 : ∀ x, |deriv f x|≤M1)
    (h2 : ∀ x, |deriv (deriv f) x|≤M2) :
    |iteratedDeriv 2 (initialProfile n b f) y|≤M2+2/ell*M1+3/ell^2*M0 := by
  apply initialProfile_jet_bound_of_band hell (by linarith) hf hband 2 (by positivity)
  intro x hxlo hxhi
  have hb : |b|<n-2*x := by linarith
  have hδ : ell ≤ interiorGap n b x := by dsimp [interiorGap]; linarith
  refine (initialProfileJet_two_abs_le_gap hb hf.contDiffAt).trans ?_
  gcongr
  · exact h2 x
  · exact h1 x
  · exact h0 x

theorem initialProfile_jet_three_bound {n b ell M0 M1 M2 M3 y : ℝ} {f : ℝ → ℝ}
    (hell : 0<ell) (hwall : 3*ell≤(n-|b|)/2) (hf : ContDiff ℝ ∞ f)
    (hband : ∀ x, f x≠0 → ell≤x ∧ x≤2*ell)
    (hM0 : 0≤M0) (hM1 : 0≤M1) (hM2 : 0≤M2) (hM3 : 0≤M3)
    (h0 : ∀ x, |f x|≤M0) (h1 : ∀ x, |deriv f x|≤M1)
    (h2 : ∀ x, |deriv (deriv f) x|≤M2)
    (h3 : ∀ x, |deriv (deriv (deriv f)) x|≤M3) :
    |iteratedDeriv 3 (initialProfile n b f) y|≤M3+5/ell*M2+16/ell^2*M1+23/ell^3*M0 := by
  apply initialProfile_jet_bound_of_band hell (by linarith) hf hband 3 (by positivity)
  intro x hxlo hxhi
  have hb : |b|<n-2*x := by linarith
  have hδ : ell ≤ interiorGap n b x := by dsimp [interiorGap]; linarith
  refine (initialProfileJet_three_abs_le_gap hb hf).trans ?_
  gcongr
  · exact h3 x
  · exact h2 x
  · exact h1 x
  · exact h0 x

#print axioms initialProfile_jet_bound_of_band
#print axioms initialProfile_jet_two_bound
#print axioms initialProfile_jet_three_bound
end
end AiMath.Quantum.Hamming
