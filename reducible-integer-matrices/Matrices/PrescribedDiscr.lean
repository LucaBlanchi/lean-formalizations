module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

namespace Matrices.Prescribed
open Polynomial
noncomputable section

variable {f g : ℝ[X]}

theorem abs_resultant_deriv (hf : f.Monic) (hp : 0 < f.natDegree) :
    |f.resultant f.derivative| = |f.discr| := by
  rw [natDegree_derivative,resultant_deriv (natDegree_pos_iff_degree_pos.mp hp),
    hf.leadingCoeff,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,one_mul]

private theorem resultant_part (hf : 0 < f.natDegree) (hg : 0 < g.natDegree) :
    f.resultant (derivative (f*g)) f.natDegree (f.natDegree+g.natDegree-1) =
      f.resultant f.derivative * f.resultant g := by
  rw [derivative_mul,resultant_add_mul_right _ _ _ _ _ (by rw [natDegree_derivative];omega) le_rfl]
  convert resultant_mul_right f f.derivative g _ le_rfl using 2
  rw [natDegree_derivative]
  omega

theorem abs_discr_mul (hf : f.Monic) (hg : g.Monic) (hp : 0 < f.natDegree)
    (hq : 0 < g.natDegree) :
    |(f*g).discr| = |f.discr| * |g.discr| * |g.resultant f|^2 := by
  have hn := natDegree_mul hf.ne_zero hg.ne_zero
  have ht : 0 < (f*g).natDegree := by omega
  rw [← abs_resultant_deriv (hf.mul hg) ht,natDegree_derivative,hn,
    resultant_mul_left _ _ _ _ (by rw [natDegree_derivative,hn]),resultant_part hp hq]
  have he : g.resultant (derivative (f*g)) g.natDegree (f.natDegree+g.natDegree-1) =
      g.resultant g.derivative * g.resultant f := by
    rw [mul_comm f g,Nat.add_comm]
    exact resultant_part hq hp
  rw [he,resultant_comm f g,abs_mul,abs_mul,abs_mul,abs_resultant_deriv hf hp,
    abs_mul,abs_resultant_deriv hg hq,abs_pow,abs_neg,abs_one,one_pow]
  ring

theorem root_discr_mul (hf : f.Monic) (hg : g.Monic) (hp : 0 < f.natDegree)
    (hq : 0 < g.natDegree) :
    Real.sqrt |(f*g).discr| = Real.sqrt |f.discr| * Real.sqrt |g.discr| * |g.resultant f| := by
  rw [abs_discr_mul hf hg hp hq,Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]
end
end Matrices.Prescribed
