module

public import AiMath.QuantumHammingConsistencySecondOrder

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

def rotatedError (n b x p q : ℝ) : ℝ × ℝ :=
  (chiUp n b x*p-chiDown n b x*q,chiDown n b x*p+chiUp n b x*q)

theorem rotatedError_l1_le {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x)
    (p q : ℝ) :
    |(rotatedError n b x p q).1|+|(rotatedError n b x p q).2|≤2*(|p|+|q|) := by
  have hn := chi_norm_sq hr hb
  have hU : |chiUp n b x|≤1 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (chiDown n b x)]
  have hD : |chiDown n b x|≤1 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (chiUp n b x)]
  dsimp [rotatedError]
  calc
    _ ≤ (|chiUp n b x*p|+|chiDown n b x*q|)+
        (|chiDown n b x*p|+|chiUp n b x*q|) :=
      add_le_add (abs_sub _ _) (abs_add_le _ _)
    _ = (|chiUp n b x|+|chiDown n b x|)*(|p|+|q|) := by simp_rw [abs_mul]; ring
    _ ≤ 2*(|p|+|q|) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Source E2, stated directly with actual derivatives and an arbitrary
scalar packet. It contains no second packet derivative. -/
def actualSecondError (n b x : ℝ) (f : ℝ → ℝ) : ℝ × ℝ :=
  rotatedError n b x
    (deriv (beta n b) x*deriv f x+deriv (deriv (beta n b)) x*f x/2)
    (deriv (mu n b) x*deriv f x+deriv (deriv (mu n b)) x*f x/2)

/-- A quantitative bound on the actual E2 term for every interior point
and every scalar packet. The still-needed uniform bounds on these
coefficient derivatives are explicit on the right; they are not assumed
as a hidden consistency hypothesis. -/
theorem actualSecondError_l1_le {n b x : ℝ} (hr : 0<n-2*x) (hb : |b|<n-2*x)
    (f : ℝ → ℝ) :
    |(actualSecondError n b x f).1|+|(actualSecondError n b x f).2|≤
      2*(|deriv (beta n b) x|+|deriv (mu n b) x|)*|deriv f x|+
        (|deriv (deriv (beta n b)) x|+|deriv (deriv (mu n b)) x|)*|f x| := by
  have hp := abs_add_le (deriv (beta n b) x*deriv f x)
    (deriv (deriv (beta n b)) x*f x/2)
  have hq := abs_add_le (deriv (mu n b) x*deriv f x)
    (deriv (deriv (mu n b)) x*f x/2)
  have hsum := add_le_add hp hq
  simp only [abs_mul,abs_div,show |(2:ℝ)|=2 by norm_num] at hsum
  have hrot := rotatedError_l1_le hr hb
    (deriv (beta n b) x*deriv f x+deriv (deriv (beta n b)) x*f x/2)
    (deriv (mu n b) x*deriv f x+deriv (deriv (mu n b)) x*f x/2)
  change |(rotatedError n b x _ _).1|+|(rotatedError n b x _ _).2|≤_
  linarith

#print axioms actualSecondError_l1_le

end
end AiMath.Quantum.Hamming
