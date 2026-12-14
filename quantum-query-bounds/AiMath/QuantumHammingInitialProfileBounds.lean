module

public import AiMath.QuantumHammingInitialProfileGenerator
public import AiMath.QuantumHammingInitialSupport
public import AiMath.QuantumHammingGridDerivativeSupport
public import AiMath.QuantumHammingConsistencyAngularBounds

@[expose] public section

open scoped ContDiff
namespace AiMath.Quantum.Hamming
noncomputable section

theorem initialProfile_abs_le {n b M y : ℝ} {f : ℝ → ℝ}
    (hM : 0≤M) (hbound : ∀ x, |f x|≤M) : |initialProfile n b f y|≤M := by
  by_cases hy : 0<y
  · have hb := initialCoordinate_interior (n:=n) (b:=b) hy
    have hr : 0<n-2*initialCoordinate n b y := (abs_nonneg b).trans_lt hb
    have hB := beta_le_one hr hb
    have hs : Real.sqrt (beta n b (initialCoordinate n b y))≤1 := by
      simpa using Real.sqrt_le_sqrt hB
    rw [initialProfile,if_pos hy,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul hs (hbound _) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)).trans
      (by simpa using le_refl M)
  · simpa [initialProfile,hy] using hM

/-- Derivative estimate for the actual initial coordinate transfer. Only
the initial packet's ordinary derivative bounds and enclosing support occur
as inputs. The radial coefficient is instantiated, not abstracted away. -/
theorem deriv_initialProfile_abs_le {n b ell M0 M1 y : ℝ} {f : ℝ → ℝ}
    (hell : 0<ell) (hwall : 3*ell≤(n-|b|)/2)
    (hf : ContDiff ℝ ∞ f)
    (hband : ∀ x, f x≠0 → ell≤x ∧ x≤2*ell)
    (hM0 : 0≤M0) (hM1 : 0≤M1)
    (hbound0 : ∀ x, |f x|≤M0) (hbound1 : ∀ x, |deriv f x|≤M1) :
    |deriv (initialProfile n b f) y|≤M1+M0/(2*ell) := by
  have hrhs : 0≤M1+M0/(2*ell) := by positivity
  by_cases hne : deriv (initialProfile n b f) y=0
  · simpa [hne] using hrhs
  have hgap : 2*ell<(n-|b|)/2 := by linarith
  have hp : 0<remainingTime |b| ((n-|b|)/2-2*ell) := by
    apply Real.sqrt_pos.2
    exact mul_pos (by linarith) (by linarith [abs_nonneg b])
  have hFband : ∀ z, initialProfile n b f z≠0 →
      remainingTime |b| ((n-|b|)/2-2*ell)≤z ∧
        z≤remainingTime |b| ((n-|b|)/2-ell) := by
    intro z hz
    exact initialProfile_band hgap hband hz
  have hdy := iteratedDeriv_support_band hFband 1 y (by simpa using hne)
  have hy : 0<y := hp.trans_le hdy.1
  let x := initialCoordinate n b y
  have hb : |b|<n-2*x := initialCoordinate_interior hy
  have hr : 0<n-2*x := (abs_nonneg b).trans_lt hb
  have hB := beta_pos hr hb
  have hBle := beta_le_one hr hb
  have hderiv := (hasDerivAt_initialProfile hy (hf.differentiable (by simp) x)).deriv
  have hdband : ∀ z, deriv f z≠0 → ell≤z ∧ z≤2*ell := by
    simpa using iteratedDeriv_support_band hband 1
  have hxb : ell≤x ∧ x≤2*ell := by
    by_contra hh
    have h0 : f x=0 := by
      by_contra hz
      exact hh (hband _ hz)
    have h1 : deriv f x=0 := by
      by_contra hz
      exact hh (hdband _ hz)
    apply hne
    rw [hderiv]
    simp only [initialProfile,if_pos hy]
    change Real.sqrt (beta n b x)*initialProfileGenerator n b f x=0
    simp [initialProfileGenerator,h0,h1]
  have hδ : ell ≤ interiorGap n b x := by dsimp [interiorGap]; linarith [hxb.2]
  have hδp := interiorGap_pos hb
  have hBp : |deriv (beta n b) x|≤1/ell := by
    calc
      _ ≤ beta n b x/interiorGap n b x := beta_deriv_abs_le_gap hr hb
      _ ≤ 1/ell := div_le_div₀ (by norm_num : (0:ℝ)≤1) hBle hell hδ
  have hs : Real.sqrt (beta n b x)≤1 := by simpa using Real.sqrt_le_sqrt hBle
  rw [hderiv]
  change |initialProfile n b (initialProfileGenerator n b f) y|≤_
  rw [initialProfile,if_pos hy,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  change Real.sqrt (beta n b x)*|initialProfileGenerator n b f x|≤_
  calc
    _ ≤ |initialProfileGenerator n b f x| := mul_le_of_le_one_left (abs_nonneg _) hs
    _ ≤ |beta n b x*deriv f x|+|deriv (beta n b) x/2*f x| := by
      simpa only [initialProfileGenerator,neg_mul,abs_neg] using
        abs_sub (-beta n b x*deriv f x) (deriv (beta n b) x/2*f x)
    _ = beta n b x*|deriv f x|+|deriv (beta n b) x|/2*|f x| := by
      rw [abs_mul,abs_of_pos hB,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    _ ≤ 1*M1+(1/ell)/2*M0 := by
      gcongr
      · exact hbound1 x
      · exact hbound0 x
    _ = _ := by ring

#print axioms initialProfile_abs_le
#print axioms deriv_initialProfile_abs_le
end
end AiMath.Quantum.Hamming
