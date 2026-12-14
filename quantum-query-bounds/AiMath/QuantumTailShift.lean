module

public import AiMath.QuantumTailLikelihood

@[expose] public section

namespace AiMath.Quantum

noncomputable def tiltedParameter (n q : ℕ) : ℝ :=
  ((q:ℝ)+1)/(n:ℝ)+(Real.sqrt (n:ℝ))⁻¹

theorem tiltedParameter_mean {n q : ℕ} (hn : 0<n) :
    (n:ℝ)*tiltedParameter n q = (q:ℝ)+1+Real.sqrt (n:ℝ) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hnR
  have hdiv : (n:ℝ)/Real.sqrt (n:ℝ)=Real.sqrt (n:ℝ) := by
    apply (div_eq_iff hs.ne').mpr
    nlinarith [Real.sq_sqrt hnR.le]
  unfold tiltedParameter
  calc
    _ = (q:ℝ)+1+(n:ℝ)/Real.sqrt (n:ℝ) := by field_simp <;> ring
    _ = _ := by rw [hdiv]

theorem tiltedParameter_ge_half {n q : ℕ} (hn : 0<n) (hq : (n:ℝ)/2≤q) :
    1/2≤tiltedParameter n q := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have he := tiltedParameter_mean (q:=q) hn
  by_contra h
  have hh := mul_lt_mul_of_pos_left (lt_of_not_ge h) hnR
  nlinarith [Real.sqrt_nonneg (n:ℝ)]

/-- The parameter used in §1 satisfies the interval inclusion exactly. -/
theorem binomialTail_shifted_tilt_lower {n q : ℕ} (hn : 0<n)
    (hq : (n:ℝ)/2≤q) (hp1 : tiltedParameter n q<1) :
    (3/4)*Real.exp (-(n:ℝ)*binomialRate (tiltedParameter n q)-
      Real.sqrt n*Real.log (tiltedParameter n q/(1-tiltedParameter n q))) ≤
      binomialTail n q := by
  apply binomialTail_tilt_lower hn (tiltedParameter_ge_half hn hq) hp1
  have he := tiltedParameter_mean (q:=q) hn
  linarith

#print axioms binomialTail_shifted_tilt_lower
end AiMath.Quantum
