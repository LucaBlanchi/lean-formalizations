module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option maxHeartbeats 80000

namespace AiMath.Quantum.Hamming
noncomputable section

/-- The interior radial coefficient in DHLLMSW26. No value at a physical
endpoint is specified by this analytic definition. -/
def mu (n b x : ℝ) : ℝ := b / (n - 2*x)

def beta (n b x : ℝ) : ℝ := Real.sqrt (1 - (mu n b x)^2)

/-- An algebraic half-angle parametrization of the positive eigenspace.
It avoids selecting an inverse-trigonometric branch. -/
def chiUp (n b x : ℝ) : ℝ := Real.sqrt ((1 + beta n b x)/2)

def chiDown (n b x : ℝ) : ℝ := mu n b x / (2 * chiUp n b x)

theorem mu_abs_lt_one {n b x : ℝ} (hr : 0 < n-2*x)
    (hb : |b| < n-2*x) : |mu n b x| < 1 := by
  rw [mu, abs_div, abs_of_pos hr]
  exact (div_lt_one hr).2 hb

theorem one_sub_mu_sq_pos {n b x : ℝ} (hr : 0 < n-2*x)
    (hb : |b| < n-2*x) : 0 < 1-(mu n b x)^2 := by
  obtain ⟨hl,hu⟩ := abs_lt.mp (mu_abs_lt_one hr hb)
  have hp := mul_pos (sub_pos.mpr hu) (show 0<1+mu n b x by linarith)
  nlinarith

theorem beta_pos {n b x : ℝ} (hr : 0 < n-2*x)
    (hb : |b| < n-2*x) : 0 < beta n b x := by
  exact Real.sqrt_pos.2 (one_sub_mu_sq_pos hr hb)

theorem beta_sq_add_mu_sq {n b x : ℝ} (hr : 0 < n-2*x)
    (hb : |b| < n-2*x) : (beta n b x)^2+(mu n b x)^2=1 := by
  have h := Real.sq_sqrt (one_sub_mu_sq_pos hr hb).le
  change (Real.sqrt _ )^2+_=1
  linarith

theorem beta_le_one {n b x : ℝ} (hr : 0 < n-2*x)
    (hb : |b| < n-2*x) : beta n b x ≤ 1 := by
  have hs := beta_sq_add_mu_sq hr hb
  have hp := beta_pos hr hb
  nlinarith [sq_nonneg (mu n b x)]

theorem chiUp_pos (n b x : ℝ) : 0 < chiUp n b x := by
  apply Real.sqrt_pos.2
  have h : 0 ≤ beta n b x := Real.sqrt_nonneg _
  positivity

theorem chiUp_sq (n b x : ℝ) : (chiUp n b x)^2=(1+beta n b x)/2 := by
  apply Real.sq_sqrt
  have h : 0 ≤ beta n b x := Real.sqrt_nonneg _
  positivity

theorem chiDown_mul (n b x : ℝ) :
    2*chiUp n b x*chiDown n b x=mu n b x := by
  unfold chiDown
  exact mul_div_cancel₀ _ (mul_ne_zero (by norm_num) (chiUp_pos n b x).ne')

/-- The radial coin's selected eigenspace is actually normalized. -/
theorem chi_norm_sq {n b x : ℝ} (hr : 0 < n-2*x)
    (hb : |b| < n-2*x) :
    (chiUp n b x)^2+(chiDown n b x)^2=1 := by
  have he := beta_sq_add_mu_sq hr hb
  have hc := chiUp_sq n b x
  have hm := chiDown_mul n b x
  have hcp := chiUp_pos n b x
  have hbeta : beta n b x=2*(chiUp n b x)^2-1 := by linarith
  have hfactor : (2*chiUp n b x)^2*((chiUp n b x)^2+(chiDown n b x)^2-1)=0 := by
    calc
      _ = (2*(chiUp n b x)^2-1)^2+(2*chiUp n b x*chiDown n b x)^2-1 := by ring
      _ = (beta n b x)^2+(mu n b x)^2-1 := by rw [← hbeta,hm]
      _ = 0 := by linarith
  have hzero := (mul_eq_zero.mp hfactor).resolve_left (by positivity)
  linarith

theorem coin_chi_up {n b x : ℝ} (hr : 0 < n-2*x)
    (hb : |b| < n-2*x) :
    beta n b x*chiUp n b x+mu n b x*chiDown n b x=chiUp n b x := by
  have hc := chiUp_sq n b x
  have hn := chi_norm_sq hr hb
  have hm := chiDown_mul n b x
  have hbeta : beta n b x=2*(chiUp n b x)^2-1 := by linarith
  calc
    _ = chiUp n b x*(2*((chiUp n b x)^2+(chiDown n b x)^2)-1) := by
      rw [hbeta,← hm]
      ring
    _ = chiUp n b x := by rw [hn]; ring

theorem coin_chi_down {n b x : ℝ} (hr : 0 < n-2*x)
    (hb : |b| < n-2*x) :
    mu n b x*chiUp n b x-beta n b x*chiDown n b x=chiDown n b x := by
  have hc := chiUp_sq n b x
  have hm := chiDown_mul n b x
  have hbeta : beta n b x=2*(chiUp n b x)^2-1 := by linarith
  rw [hbeta,← hm]
  ring

/-- The orthogonal companion is the negative eigenspace of the same coin. -/
theorem coin_eta {n b x : ℝ} (hr : 0 < n-2*x)
    (hb : |b| < n-2*x) :
    beta n b x*(-chiDown n b x)+mu n b x*chiUp n b x=chiDown n b x ∧
    mu n b x*(-chiDown n b x)-beta n b x*chiUp n b x= -chiUp n b x := by
  constructor
  · nlinarith [coin_chi_down hr hb]
  · nlinarith [coin_chi_up hr hb]

theorem balanced_coefficients (n x : ℝ) :
    mu n 0 x=0 ∧ beta n 0 x=1 ∧ chiUp n 0 x=1 ∧ chiDown n 0 x=0 := by
  simp [mu,beta,chiUp,chiDown]

#print axioms coin_chi_up
#print axioms coin_chi_down
#print axioms balanced_coefficients

end
end AiMath.Quantum.Hamming
