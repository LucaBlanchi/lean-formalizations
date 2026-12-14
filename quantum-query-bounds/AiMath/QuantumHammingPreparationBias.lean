module

public import AiMath.QuantumHammingCoefficients
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

theorem beta_radius_identity {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    (beta n b x)^2*(n-2*x)^2+b^2=(n-2*x)^2 := by
  have hh := beta_sq_add_mu_sq hr hb
  dsimp only [mu] at hh
  field_simp [hr.ne'] at hh
  nlinarith only [hh]

/-- A gap below the physical pole gives a concrete lower bound on speed,
uniform in every unknown bias in that gap. -/
theorem beta_ge_relative_gap {n b x c : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) (hc : 0≤c) (hgap : c*(n-2*x)≤n-2*x-|b|) :
    c≤beta n b x := by
  have hp := beta_pos hr hb
  have he := beta_radius_identity hr hb
  have ha := sq_abs b
  have hd := abs_nonneg b
  have hdiff : 0≤n-2*x-|b| := by linarith
  have hsq : (n-2*x-|b|)^2≤(beta n b x*(n-2*x))^2 := by
    nlinarith [mul_nonneg hd hdiff]
  have hlin : n-2*x-|b|≤beta n b x*(n-2*x) := by
    nlinarith [mul_pos hp hr]
  exact (mul_le_mul_iff_left₀ hr).mp (hgap.trans hlin)

/-- Stability of the implemented transition amplitude under a bias estimate.
Both speeds refer to the same physical site. -/
theorem beta_bias_lipschitz {n b bh x c E : ℝ}
    (hr : 0<n-2*x) (hb : |b|<n-2*x) (hbh : |bh|<n-2*x)
    (hc : 0<c) (hBc : c≤beta n b x) (hBhc : c≤beta n bh x)
    (hE : |b-bh|≤E) :
    |beta n b x-beta n bh x|≤E/(c*(n-2*x)) := by
  let r := n-2*x
  have hB := beta_pos hr hb
  have hBh := beta_pos hr hbh
  have he1 := beta_radius_identity hr hb
  have he2 := beta_radius_identity hr hbh
  have hcross : (beta n b x-beta n bh x)*(beta n b x+beta n bh x)*r^2=
      (bh-b)*(bh+b) := by
    dsimp [r]
    nlinarith only [he1,he2]
  have habs := congrArg abs hcross
  rw [abs_mul,abs_mul,abs_of_pos (add_pos hB hBh),abs_of_nonneg (sq_nonneg r),
    abs_mul,abs_sub_comm bh b] at habs
  have hr' : 0<r:=hr
  have hsum : |bh+b|≤2*r :=
    (abs_add_le bh b).trans (by dsimp [r]; linarith)
  have hEnon : 0≤E := (abs_nonneg _).trans hE
  have hnum : |beta n b x-beta n bh x| *(beta n b x+beta n bh x)*r^2≤E*(2*r) := by
    rw [habs]
    exact mul_le_mul hE hsum (abs_nonneg _) hEnon
  have hden : 2*c≤beta n b x+beta n bh x:=by linarith
  have hlo:=mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hden (sq_nonneg r)) (abs_nonneg (beta n b x-beta n bh x))
  have hfin : |beta n b x-beta n bh x| *c*r≤E := by
    apply (mul_le_mul_iff_right₀ (show 0<2*r by positivity)).mp
    nlinarith only [hnum,hlo]
  apply (le_div_iff₀ (mul_pos hc hr)).2
  simpa only [r,mul_assoc] using hfin

#print axioms beta_ge_relative_gap
#print axioms beta_bias_lipschitz
end
end AiMath.Quantum.Hamming
