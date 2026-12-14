module

public import AiMath.QuantumHammingConsistencyAngularBounds

@[expose] public section

namespace AiMath.Quantum.Hamming
open Filter Topology
noncomputable section

def basisThirdUp (n b x : ℝ) : ℝ :=
  -3*rotationRate n b x*rotationRatePrime n b x*chiUp n b x-
    (angularSecond n b x-(rotationRate n b x)^3)*chiDown n b x

def basisThirdDown (n b x : ℝ) : ℝ :=
  -3*rotationRate n b x*rotationRatePrime n b x*chiDown n b x+
    (angularSecond n b x-(rotationRate n b x)^3)*chiUp n b x

private theorem interior_nhds {n b x : ℝ} (hb : |b|<n-2*x) :
    ∀ᶠ y : ℝ in 𝓝 x, 0<n-2*y ∧ |b|<n-2*y := by
  have hc : Continuous (fun y : ℝ => n-2*y) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hd : {y : ℝ | |b|<n-2*y} ∈ 𝓝 x := (isOpen_lt continuous_const hc).mem_nhds hb
  filter_upwards [hd] with y hy
  exact ⟨(abs_nonneg b).trans_lt hy,hy⟩

theorem hasDerivAt_deriv_two_chiUp {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    HasDerivAt (deriv (deriv (chiUp n b))) (basisThirdUp n b x) x := by
  have ha := hasDerivAt_rotationRate hr hb
  have hc := hasDerivAt_rotationRatePrime hr hb
  have hU := hasDerivAt_chiUp_rotation hr hb
  have hD := hasDerivAt_chiDown_rotation hr hb
  have hh := (((ha.pow 2).mul hU).neg).sub (hc.mul hD)
  have heq : deriv (deriv (chiUp n b)) =ᶠ[𝓝 x]
      (fun y => -((rotationRate n b y)^2*chiUp n b y)-rotationRatePrime n b y*chiDown n b y) := by
    filter_upwards [interior_nhds hb] with y hy
    rw [(hasDerivAt_deriv_chiUp hy.1 hy.2).deriv]
    ring
  have hg := hh.congr_of_eventuallyEq heq
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.neg_apply] at hg
  convert hg using 1 <;> first | rfl | (dsimp [basisThirdUp]; ring)

theorem hasDerivAt_deriv_two_chiDown {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    HasDerivAt (deriv (deriv (chiDown n b))) (basisThirdDown n b x) x := by
  have ha := hasDerivAt_rotationRate hr hb
  have hc := hasDerivAt_rotationRatePrime hr hb
  have hU := hasDerivAt_chiUp_rotation hr hb
  have hD := hasDerivAt_chiDown_rotation hr hb
  have hh := (hc.mul hU).sub ((ha.pow 2).mul hD)
  have heq : deriv (deriv (chiDown n b)) =ᶠ[𝓝 x]
      (fun y => rotationRatePrime n b y*chiUp n b y-(rotationRate n b y)^2*chiDown n b y) := by
    filter_upwards [interior_nhds hb] with y hy
    exact (hasDerivAt_deriv_chiDown hy.1 hy.2).deriv
  have hg := hh.congr_of_eventuallyEq heq
  simp only [Pi.mul_apply,Pi.pow_apply] at hg
  convert hg using 1 <;> first | rfl | (dsimp [basisThirdDown]; ring)

private theorem angular_cubic_error_bound {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    3*|rotationRate n b x| *|rotationRatePrime n b x|+|angularSecond n b x|+
      |rotationRate n b x|^3≤12*beta n b x/(interiorGap n b x)^3 := by
  have hB := beta_pos hr hb
  have hB1 := beta_le_one hr hb
  have hδ := interiorGap_pos hb
  have ha := rotationRate_abs_le_gap hr hb
  have hc := rotationRatePrime_abs_bound hr hb
  have ha2 := angularSecond_abs_bound hr hb
  have hweak : |rotationRate n b x|≤1/(2*interiorGap n b x) :=
    ha.trans (div_le_div_of_nonneg_right hB1 (by positivity))
  have hcoarse : |rotationRate n b x|≤beta n b x/interiorGap n b x := by
    apply ha.trans
    exact div_le_div_of_nonneg_left hB.le hδ (by linarith)
  have hac : |rotationRate n b x| *|rotationRatePrime n b x|≤beta n b x/(interiorGap n b x)^3 := by
    calc
      _ ≤ (1/(2*interiorGap n b x))*(2*beta n b x/(interiorGap n b x)^2) :=
        mul_le_mul hweak hc (abs_nonneg _) (by positivity)
      _ = _ := by field_simp [hδ.ne'] <;> ring
  have hweak2 : |rotationRate n b x|^2≤(1/(2*interiorGap n b x))^2 :=
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hweak
  have hacube : |rotationRate n b x|^3≤beta n b x/(interiorGap n b x)^3 := by
    calc
      _ = |rotationRate n b x|^2*|rotationRate n b x| := by ring
      _ ≤ (1/(2*interiorGap n b x))^2*(beta n b x/interiorGap n b x) :=
        mul_le_mul hweak2 hcoarse (abs_nonneg _) (by positivity)
      _ = beta n b x/(4*(interiorGap n b x)^3) := by field_simp [hδ.ne'] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_left hB.le (pow_pos hδ 3) (by nlinarith [pow_nonneg hδ.le 3])
  calc
    _ ≤ 3*(beta n b x/(interiorGap n b x)^3)+8*beta n b x/(interiorGap n b x)^3+
        beta n b x/(interiorGap n b x)^3 := by nlinarith only [hac,ha2,hacube]
    _ = _ := by ring

/-- Quantitative actual moving-basis third derivative bound. All angular
rate estimates are proved from the original rational/sqrt coefficients. -/
theorem third_basis_derivative_bound {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    |deriv (deriv (deriv (chiUp n b))) x|+|deriv (deriv (deriv (chiDown n b))) x|≤
      24*beta n b x/(interiorGap n b x)^3 := by
  rw [(hasDerivAt_deriv_two_chiUp hr hb).deriv,(hasDerivAt_deriv_two_chiDown hr hb).deriv]
  have he : (basisThirdUp n b x,basisThirdDown n b x)=rotatedError n b x
      (-3*rotationRate n b x*rotationRatePrime n b x)
      (angularSecond n b x-(rotationRate n b x)^3) := by
    ext <;> dsimp [basisThirdUp,basisThirdDown,rotatedError] <;> ring
  have hrot := rotatedError_l1_le hr hb
    (-3*rotationRate n b x*rotationRatePrime n b x)
    (angularSecond n b x-(rotationRate n b x)^3)
  rw [← he] at hrot
  have hq := abs_sub (angularSecond n b x) ((rotationRate n b x)^3)
  have hp : |-3*rotationRate n b x*rotationRatePrime n b x|=
      3*|rotationRate n b x| *|rotationRatePrime n b x| := by simp [abs_mul]
  rw [hp] at hrot
  rw [abs_pow] at hq
  have hc := angular_cubic_error_bound hr hb
  calc
    _ ≤ 2*(3*|rotationRate n b x| *|rotationRatePrime n b x|+|angularSecond n b x|+
        |rotationRate n b x|^3) := by nlinarith only [hrot,hq]
    _ ≤ 2*(12*beta n b x/(interiorGap n b x)^3) := by linarith only [hc]
    _ = _ := by ring

#print axioms hasDerivAt_deriv_two_chiUp
#print axioms hasDerivAt_deriv_two_chiDown
#print axioms third_basis_derivative_bound

end
end AiMath.Quantum.Hamming
