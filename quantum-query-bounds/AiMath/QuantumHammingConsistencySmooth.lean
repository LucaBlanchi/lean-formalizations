module

public import AiMath.QuantumHammingConsistencyRotation

@[expose] public section

namespace AiMath.Quantum.Hamming

/-- Actual rational coefficient is smooth away from its pole. -/
theorem contDiffAt_mu {n b x : ℝ} (hr : n-2*x ≠ 0) :
    ContDiffAt ℝ ⊤ (mu n b) x := by
  exact contDiffAt_const.div
    (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)) hr

/-- Smoothness is only claimed on the strict interior. In particular no
sqrt derivative at a vanishing speed or physical endpoint is used. -/
theorem contDiffAt_beta {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    ContDiffAt ℝ ⊤ (beta n b) x := by
  exact (contDiffAt_const.sub ((contDiffAt_mu hr.ne').pow 2)).sqrt
    (one_sub_mu_sq_pos hr hb).ne'

theorem contDiffAt_chiUp {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    ContDiffAt ℝ ⊤ (chiUp n b) x := by
  apply ((contDiffAt_const.add (contDiffAt_beta hr hb)).div_const 2).sqrt
  have hp := beta_pos hr hb
  positivity

theorem contDiffAt_chiDown {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x) :
    ContDiffAt ℝ ⊤ (chiDown n b) x := by
  exact (contDiffAt_mu hr.ne').div
    (contDiffAt_const.mul (contDiffAt_chiUp hr hb))
    (mul_ne_zero (by norm_num) (chiUp_pos n b x).ne')

#print axioms contDiffAt_beta
#print axioms contDiffAt_chiDown

end AiMath.Quantum.Hamming
