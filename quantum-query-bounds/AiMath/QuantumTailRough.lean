module

public import AiMath.QuantumTailRate

@[expose] public section

namespace AiMath.Quantum

theorem tiltedParameter_le_three_quarters {n q : ℕ} (hn : 256≤n)
    (hq : (q:ℝ)≤5*(n:ℝ)/8) : tiltedParameter n q≤3/4 := by
  have hnR : (256:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<n := by omega
  have hnP : (0:ℝ)<n := by positivity
  have hs : Real.sqrt (n:ℝ)≤(n:ℝ)/16 := by
    by_contra h
    have hh := mul_self_lt_mul_self (show (0:ℝ)≤(n:ℝ)/16 by positivity) (lt_of_not_ge h)
    have hm := mul_nonneg hnP.le (show (0:ℝ)≤(n:ℝ)-256 by linarith)
    nlinarith [Real.sq_sqrt hnP.le]
  have he := tiltedParameter_mean (q:=q) hn0
  by_contra h
  have hh := mul_lt_mul_of_pos_left (lt_of_not_ge h) hnP
  nlinarith

/-- The uniform logarithmic lower-tail estimate used in Theorem 1,
with an explicit absolute constant. -/
theorem binomialTail_rough_lower {n q : ℕ} (hn : 256≤n)
    (hq : (n:ℝ)/2≤q) (hqu : (q:ℝ)≤5*(n:ℝ)/8) :
    (3/4)*Real.exp (-64*(1+((q:ℝ)-(n:ℝ)/2)^2/n)) ≤ binomialTail n q := by
  have hn0 : 0<n := by omega
  have hnP : (0:ℝ)<n := by positivity
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hnP
  let r := Real.sqrt (n:ℝ)
  let d := tiltedParameter n q-1/2
  let a := (q:ℝ)-(n:ℝ)/2
  let x := a/r
  let y := r*d
  have hr : r*r=(n:ℝ) := by dsimp [r]; nlinarith [Real.sq_sqrt hnP.le]
  have hr2 : r^2=(n:ℝ) := by nlinarith [hr]
  have hd : 0≤d := by dsimp [d]; linarith [tiltedParameter_ge_half hn0 hq]
  have hx : 0≤x := div_nonneg (by dsimp [a]; linarith) hs.le
  have hy : 0≤y := mul_nonneg hs.le hd
  have hr1 : 1≤r := by
    have h := Real.sqrt_le_sqrt (show (1:ℝ)≤n by exact_mod_cast (show 1≤n by omega))
    simpa [r] using h
  have hdiv : 1/r≤1 := (div_le_iff₀ hs).mpr (by simpa only [one_mul] using hr1)
  have heMean := tiltedParameter_mean (q:=q) hn0
  have he : y=x+1/r+1 := by
    apply mul_left_cancel₀ hs.ne'
    calc
      r*y = (n:ℝ)*d := by dsimp [y]; rw [← mul_assoc, hr]
      _ = a+1+r := by dsimp [d,a,r]; nlinarith [heMean]
      _ = r*(x+1/r+1) := by dsimp [x]; field_simp <;> ring
  have hyb : y≤x+2 := by linarith
  have hy2 := pow_le_pow_left₀ hy hyb 2
  have hb : 4*y^2+8*y≤64*(1+x^2) := by
    nlinarith [sq_nonneg (x-1)]
  have hy_sq : y^2=(n:ℝ)*d^2 := by dsimp [y]; rw [mul_pow, hr2]
  have hx_sq : x^2=a^2/(n:ℝ) := by dsimp [x]; rw [div_pow, hr2]
  rw [hy_sq, hx_sq] at hb
  have hp := tiltedParameter_le_three_quarters hn hqu
  apply le_trans _ (binomialTail_shifted_quadratic_lower hn0 hq hp)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  dsimp [d,a,y,r] at hb
  linarith

#print axioms binomialTail_rough_lower
end AiMath.Quantum
