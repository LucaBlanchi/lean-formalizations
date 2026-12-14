module

public import AiMath.QuantumHammingConsistencyBasisThird
public import AiMath.QuantumHammingConsistencySmooth
public import AiMath.QuantumHammingConsistencyPacketJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

set_option maxHeartbeats 800000
namespace AiMath.Quantum.Hamming
noncomputable section
open scoped ContDiff

/-- Zeroth-order size of the actual normalized moving eigenvector. -/
theorem basis_l1_bound {n b x : ℝ} (hb : |b| < n-2*x) :
    |chiUp n b x|+|chiDown n b x| ≤ 2 := by
  have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hb
  have hn := chi_norm_sq hr hb
  have hu : |chiUp n b x| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (chiDown n b x)]
  have hd : |chiDown n b x| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (chiUp n b x)]
  linarith

/-- The factor beta is retained in the first moving-basis derivative. -/
theorem first_basis_derivative_bound {n b x : ℝ} (hb : |b| < n-2*x) :
    |deriv (chiUp n b) x|+|deriv (chiDown n b) x| ≤
      beta n b x/interiorGap n b x := by
  have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hb
  have hrot := rotatedError_l1_le hr hb 0 (rotationRate n b x)
  have ha := rotationRate_abs_le_gap hr hb
  rw [(hasDerivAt_chiUp_rotation hr hb).deriv,
    (hasDerivAt_chiDown_rotation hr hb).deriv]
  simp only [rotatedError,mul_zero,zero_mul,zero_sub,zero_add,abs_zero,zero_add,
    abs_neg,abs_mul] at hrot ⊢
  calc
    _ = |chiDown n b x| *|rotationRate n b x|+
        |chiUp n b x| *|rotationRate n b x| := by ring
    _ ≤ 2*|rotationRate n b x| := hrot
    _ ≤ _ := by
      ring_nf at ha ⊢
      linarith only [ha]

/-- The actual second moving-basis derivative has the same speed factor. -/
theorem second_basis_derivative_bound {n b x : ℝ} (hb : |b| < n-2*x) :
    |deriv (deriv (chiUp n b)) x|+|deriv (deriv (chiDown n b)) x| ≤
      6*beta n b x/(interiorGap n b x)^2 := by
  have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hb
  have hB := beta_pos hr hb
  have hD := interiorGap_pos hb
  have hB1 := beta_le_one hr hb
  have ha := rotationRate_abs_le_gap hr hb
  have hc := rotationRatePrime_abs_bound hr hb
  have hA : |rotationRate n b x| ≤ beta n b x/interiorGap n b x := by
    have hnon : 0 ≤ beta n b x/interiorGap n b x := by positivity
    ring_nf at ha hnon ⊢
    linarith
  have hAsq : (rotationRate n b x)^2 ≤ (beta n b x)^2/(interiorGap n b x)^2 := by
    simpa only [sq_abs,div_pow] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hA
  have hBsq : (beta n b x)^2 ≤ beta n b x := by nlinarith
  have hA2 : (rotationRate n b x)^2 ≤ beta n b x/(interiorGap n b x)^2 :=
    hAsq.trans (div_le_div_of_nonneg_right hBsq (sq_nonneg _))
  have heq :
      (deriv (deriv (chiUp n b)) x,deriv (deriv (chiDown n b)) x)=
        rotatedError n b x (-(rotationRate n b x)^2) (rotationRatePrime n b x) := by
    rw [(hasDerivAt_deriv_chiUp hr hb).deriv,(hasDerivAt_deriv_chiDown hr hb).deriv]
    ext <;> dsimp [rotatedError] <;> ring
  have hrot := rotatedError_l1_le hr hb (-(rotationRate n b x)^2) (rotationRatePrime n b x)
  rw [← heq] at hrot
  simp only [abs_neg,abs_of_nonneg (sq_nonneg (rotationRate n b x))] at hrot
  ring_nf at hrot hA2 hc ⊢
  nlinarith only [hrot,hA2,hc]

private theorem product_third_value {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hg : ContDiffAt ℝ 3 g x) :
    deriv (deriv (deriv (fun y => f y*g y))) x=
      deriv (deriv (deriv f)) x*g x+3*deriv (deriv f) x*deriv g x+
        3*deriv f x*deriv (deriv g) x+f x*deriv (deriv (deriv g)) x := by
  have hh := iteratedDeriv_mul hf hg
  norm_num [Finset.sum_range_succ,iteratedDeriv_succ,iteratedDeriv_zero] at hh
  convert hh using 1 <;> first | rfl | ring

private theorem abs_four_add (a b c d : ℝ) :
    |a+b+c+d| ≤ |a|+|b|+|c|+|d| := by
  have h1 := abs_add_le a b
  have h2 := abs_add_le (a+b) c
  have h3 := abs_add_le (a+b+c) d
  linarith

private theorem product_third_abs {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hg : ContDiffAt ℝ 3 g x) :
    |deriv (deriv (deriv (fun y => f y*g y))) x| ≤
      |deriv (deriv (deriv f)) x| *|g x|+
        3*|deriv (deriv f) x| *|deriv g x|+
        3*|deriv f x| *|deriv (deriv g) x|+
        |f x| *|deriv (deriv (deriv g)) x| := by
  rw [product_third_value hf hg]
  convert abs_four_add
    (deriv (deriv (deriv f)) x*g x) (3*deriv (deriv f) x*deriv g x)
    (3*deriv f x*deriv (deriv g) x) (f x*deriv (deriv (deriv g)) x) using 1 <;>
    simp [abs_mul]

private theorem product_first_abs {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hg : ContDiffAt ℝ 3 g x) :
    |deriv (fun y => f y*g y) x| ≤ |deriv f x| *|g x|+|f x| *|deriv g x| := by
  have h := (hf.differentiableAt (by norm_num)).hasDerivAt.mul
    (hg.differentiableAt (by norm_num)).hasDerivAt
  change |deriv (f*g) x| ≤ _
  rw [h.deriv]
  simpa only [abs_mul] using abs_add_le (deriv f x*g x) (f x*deriv g x)

private theorem product_second_abs {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hg : ContDiffAt ℝ 3 g x) :
    |deriv (deriv (fun y => f y*g y)) x| ≤
      |deriv (deriv f) x| *|g x|+2*|deriv f x| *|deriv g x|+
        |f x| *|deriv (deriv g) x| := by
  have hh := iteratedDeriv_mul (hf.of_le (by norm_num : (2:ℕ∞ω) ≤ 3))
    (hg.of_le (by norm_num : (2:ℕ∞ω) ≤ 3))
  norm_num [Finset.sum_range_succ,iteratedDeriv_succ,iteratedDeriv_zero] at hh
  have he : deriv (deriv (fun y => f y*g y)) x =
      deriv (deriv f) x*g x+2*deriv f x*deriv g x+f x*deriv (deriv g) x := by
    convert hh using 1 <;> first | rfl | ring
  rw [he]
  have h1 := abs_add_le (deriv (deriv f) x*g x) (2*deriv f x*deriv g x)
  have h2 := abs_add_le (deriv (deriv f) x*g x+2*deriv f x*deriv g x)
    (f x*deriv (deriv g) x)
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h1 h2
  linarith

theorem packet_first_derivative_bound {n b x : ℝ} {f : ℝ → ℝ}
    (hb : |b| < n-2*x) (hf : ContDiffAt ℝ 3 f x) :
    |deriv (packetUp n b f) x|+|deriv (packetDown n b f) x| ≤
      2*|deriv f x|+beta n b x/interiorGap n b x*|f x| := by
  have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hb
  have hu : ContDiffAt ℝ 3 (chiUp n b) x := (contDiffAt_chiUp hr hb).of_le le_top
  have hd : ContDiffAt ℝ 3 (chiDown n b) x := (contDiffAt_chiDown hr hb).of_le le_top
  have hU := product_first_abs hu hf
  have hD := product_first_abs hd hf
  have hmul0 := mul_le_mul_of_nonneg_right (basis_l1_bound hb) (abs_nonneg (deriv f x))
  have hmul1 := mul_le_mul_of_nonneg_right (first_basis_derivative_bound hb) (abs_nonneg (f x))
  change |deriv (fun y => chiUp n b y*f y) x|+
    |deriv (fun y => chiDown n b y*f y) x| ≤ _
  nlinarith only [hU,hD,hmul0,hmul1]

theorem packet_second_derivative_bound {n b x : ℝ} {f : ℝ → ℝ}
    (hb : |b| < n-2*x) (hf : ContDiffAt ℝ 3 f x) :
    |deriv (deriv (packetUp n b f)) x|+|deriv (deriv (packetDown n b f)) x| ≤
      2*|deriv (deriv f) x|+2*beta n b x/interiorGap n b x*|deriv f x|+
        6*beta n b x/(interiorGap n b x)^2*|f x| := by
  have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hb
  have hu : ContDiffAt ℝ 3 (chiUp n b) x := (contDiffAt_chiUp hr hb).of_le le_top
  have hd : ContDiffAt ℝ 3 (chiDown n b) x := (contDiffAt_chiDown hr hb).of_le le_top
  have hU := product_second_abs hu hf
  have hD := product_second_abs hd hf
  have hmul0 := mul_le_mul_of_nonneg_right (basis_l1_bound hb) (abs_nonneg (deriv (deriv f) x))
  have hmul1 := mul_le_mul_of_nonneg_right (first_basis_derivative_bound hb) (abs_nonneg (deriv f x))
  have hmul2 := mul_le_mul_of_nonneg_right (second_basis_derivative_bound hb) (abs_nonneg (f x))
  change |deriv (deriv (fun y => chiUp n b y*f y)) x|+
    |deriv (deriv (fun y => chiDown n b y*f y)) x| ≤ _
  ring_nf at hU hD hmul0 hmul1 hmul2 ⊢
  nlinarith only [hU,hD,hmul0,hmul1,hmul2]

/-- A third-derivative packet bound for arbitrary actual local scalar
profiles. Every moving-frame derivative is discharged by actual n,b,x. -/
theorem packet_third_derivative_bound {n b x : ℝ} {f : ℝ → ℝ}
    (hb : |b| < n-2*x) (hf : ContDiffAt ℝ 3 f x) :
    |deriv (deriv (deriv (packetUp n b f))) x|+
      |deriv (deriv (deriv (packetDown n b f))) x| ≤
      2*|deriv (deriv (deriv f)) x|+
        3*beta n b x/interiorGap n b x*|deriv (deriv f) x|+
        18*beta n b x/(interiorGap n b x)^2*|deriv f x|+
        24*beta n b x/(interiorGap n b x)^3*|f x| := by
  have hr : 0 < n-2*x := (abs_nonneg b).trans_lt hb
  have hu : ContDiffAt ℝ 3 (chiUp n b) x := (contDiffAt_chiUp hr hb).of_le le_top
  have hd : ContDiffAt ℝ 3 (chiDown n b) x := (contDiffAt_chiDown hr hb).of_le le_top
  have hU := product_third_abs hu hf
  have hD := product_third_abs hd hf
  have h0 := basis_l1_bound hb
  have h1 := first_basis_derivative_bound hb
  have h2 := second_basis_derivative_bound hb
  have h3 := third_basis_derivative_bound hr hb
  have hmul0 := mul_le_mul_of_nonneg_right h0 (abs_nonneg (deriv (deriv (deriv f)) x))
  have hmul1 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (deriv (deriv f) x))
  have hmul2 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (deriv f x))
  have hmul3 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (f x))
  change |deriv (deriv (deriv (fun y => chiUp n b y*f y))) x|+
    |deriv (deriv (deriv (fun y => chiDown n b y*f y))) x| ≤ _
  ring_nf at hU hD hmul0 hmul1 hmul2 hmul3 ⊢
  nlinarith only [hU,hD,hmul0,hmul1,hmul2,hmul3]

#print axioms first_basis_derivative_bound
#print axioms second_basis_derivative_bound
#print axioms packet_first_derivative_bound
#print axioms packet_second_derivative_bound
#print axioms packet_third_derivative_bound
end
end AiMath.Quantum.Hamming
