module

public import AiMath.QuantumHammingConsistencyPrincipal
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace AiMath.Quantum.Hamming
open Filter Topology
noncomputable section

/-- Actual angular half-speed kappa'/2 in the source, defined without
assuming a derivative of arcsin or a moving-frame identity. -/
def rotationRate (n b x : ℝ) : ℝ := b/((n-2*x)^2*beta n b x)

theorem hasDerivAt_mu_rotation {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    HasDerivAt (mu n b) (2*rotationRate n b x*beta n b x) x := by
  convert hasDerivAt_mu (n:=n) (b:=b) hr.ne' using 1
  dsimp [rotationRate]
  field_simp [(beta_pos hr hb).ne']

theorem hasDerivAt_beta_rotation {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    HasDerivAt (beta n b) (-2*rotationRate n b x*mu n b x) x := by
  convert hasDerivAt_beta hr hb using 1
  dsimp [rotationRate]
  field_simp [hr.ne',(beta_pos hr hb).ne']
  <;> ring

/-- The moving positive eigenvector really has derivative a*eta in the
up coordinate; it is not a formal jet supplied as an assumption. -/
theorem hasDerivAt_chiUp_rotation {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    HasDerivAt (chiUp n b) (-rotationRate n b x*chiDown n b x) x := by
  have hB := hasDerivAt_beta_rotation hr hb
  have ha : HasDerivAt (fun y : ℝ => (1+beta n b y)/2)
      (-rotationRate n b x*mu n b x) x := by
    convert ((hasDerivAt_const x (1:ℝ)).add hB).div_const 2 using 1 <;>
      first | rfl | ring
  have hp : 0<(1+beta n b x)/2 := by
    have h := beta_pos hr hb
    positivity
  have hs := ha.sqrt hp.ne'
  convert hs using 1
  · rfl
  · dsimp [chiDown,chiUp]
    ring

theorem hasDerivAt_chiDown_rotation {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    HasDerivAt (chiDown n b) (rotationRate n b x*chiUp n b x) x := by
  have hU := hasDerivAt_chiUp_rotation hr hb
  have hM := hasDerivAt_mu_rotation hr hb
  have hden := (hasDerivAt_const x (2:ℝ)).mul hU
  have hne : 2*chiUp n b x ≠ 0 := mul_ne_zero (by norm_num) (chiUp_pos n b x).ne'
  have hh := hM.div hden hne
  simp only [Pi.mul_apply,zero_mul,zero_add] at hh
  convert hh using 1
  · rfl
  · symm
    apply (div_eq_iff (pow_ne_zero 2 hne)).2
    have hm := chiDown_mul n b x
    have hc := chiUp_sq n b x
    have hn := chi_norm_sq hr hb
    have he : beta n b x+(chiDown n b x)^2=(chiUp n b x)^2 := by linarith
    rw [← hm]
    calc
      _ = 4*rotationRate n b x*chiUp n b x*
          (beta n b x+(chiDown n b x)^2) := by ring
      _ = _ := by rw [he]; ring

def rotationRatePrime (n b x : ℝ) : ℝ :=
  -b*((-4*(n-2*x))*beta n b x+
    (n-2*x)^2*(-2*rotationRate n b x*mu n b x))/
    (((n-2*x)^2*beta n b x)^2)

theorem hasDerivAt_rotationRate {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    HasDerivAt (rotationRate n b) (rotationRatePrime n b x) x := by
  have hd : HasDerivAt (fun y : ℝ => n-2*y) (-2) x := by
    convert (hasDerivAt_const x n).sub ((hasDerivAt_id x).const_mul 2) using 1
    · ext y; simp [mul_comm]
    · ring
  have hden := (hd.pow 2).mul (hasDerivAt_beta_rotation hr hb)
  have hh := (hasDerivAt_const x b).div hden
    (mul_ne_zero (pow_ne_zero 2 hr.ne') (beta_pos hr hb).ne')
  simp only [Pi.mul_apply,Pi.pow_apply,zero_mul,zero_sub] at hh
  convert hh using 1 <;> first | rfl | (dsimp [rotationRatePrime]; ring)

private theorem eventually_interior {n b x : ℝ} (hb : |b|<n-2*x) :
    ∀ᶠ y : ℝ in 𝓝 x, 0<n-2*y ∧ |b|<n-2*y := by
  have hc : Continuous (fun y : ℝ => n-2*y) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hd : {y : ℝ | |b|<n-2*y} ∈ 𝓝 x := (isOpen_lt continuous_const hc).mem_nhds hb
  filter_upwards [hd] with y hy
  exact ⟨(abs_nonneg b).trans_lt hy,hy⟩

/-- Actual second derivative of the positive eigenvector, including every
derivative of its position-dependent basis. -/
theorem hasDerivAt_deriv_chiUp {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    HasDerivAt (deriv (chiUp n b))
      (-(rotationRate n b x)^2*chiUp n b x-
        rotationRatePrime n b x*chiDown n b x) x := by
  have hh := (hasDerivAt_rotationRate hr hb).neg.mul (hasDerivAt_chiDown_rotation hr hb)
  have heq : deriv (chiUp n b) =ᶠ[𝓝 x]
      (fun y => -rotationRate n b y*chiDown n b y) := by
    filter_upwards [eventually_interior hb] with y hy
    exact (hasDerivAt_chiUp_rotation hy.1 hy.2).deriv
  have hg := hh.congr_of_eventuallyEq heq
  simp only [Pi.neg_apply] at hg
  convert hg using 1 <;> first | rfl | ring

theorem hasDerivAt_deriv_chiDown {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    HasDerivAt (deriv (chiDown n b))
      (rotationRatePrime n b x*chiUp n b x-
        (rotationRate n b x)^2*chiDown n b x) x := by
  have hh := (hasDerivAt_rotationRate hr hb).mul (hasDerivAt_chiUp_rotation hr hb)
  have heq : deriv (chiDown n b) =ᶠ[𝓝 x]
      (fun y => rotationRate n b y*chiUp n b y) := by
    filter_upwards [eventually_interior hb] with y hy
    exact (hasDerivAt_chiDown_rotation hy.1 hy.2).deriv
  have hg := hh.congr_of_eventuallyEq heq
  convert hg using 1 <;> first | rfl | ring

#print axioms hasDerivAt_chiUp_rotation
#print axioms hasDerivAt_chiDown_rotation
#print axioms hasDerivAt_deriv_chiUp
#print axioms hasDerivAt_deriv_chiDown

end
end AiMath.Quantum.Hamming
