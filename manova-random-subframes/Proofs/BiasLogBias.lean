module

public import Proofs.Numerals
public import Proofs.BiasModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}

variable {m : Option ℕ} {Q : Mat ι} {x : ℝ}

attribute [local instance] twoAtLeastTwo in
def rational (m : Option ℕ) (u : ℝ) :=
  u^3/(2*(1-u)) - fixedTerm m * u/(2*(1-u))
attribute [local instance] twoAtLeastTwo in
def slopeTerm (m : Option ℕ) (u : ℝ) :=
  ((1-fixedTerm m)/(1-u)^2 - 1 - 2*u)/2

theorem rational_deriv (m : Option ℕ) (hx : x < 1) :
    HasDerivAt (rational m) (slopeTerm m x) x := by
  have hh := sub_pos.mpr hx
  have hd := ((hasDerivAt_id' x).const_sub 1).const_mul 2
  convert! (((hasDerivAt_id' x).pow 3).div hd (by positivity)).sub
    (((hasDerivAt_id' x).const_mul (fixedTerm m)).div hd (by positivity)) using 1
  simp only [slopeTerm,Nat.cast_ofNat,Nat.reduceSub,Pi.pow_apply]
  field_simp;ring

theorem rational_identity (m : Option ℕ) (x : ℝ) :
    regularPart m (x:ℂ) = ((2*x*slopeTerm m x:ℝ):ℂ) := by
  simp only [regularPart,slopeTerm,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub,
    Complex.ofReal_pow,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

namespace Phases
variable [Nonempty ι] (h : Phases Q)

def logSlope (m : Option ℕ) (x : ℝ) :=
  slopeTerm m x - (∑ i, -h.roots i/(1-x*h.roots i))/2

theorem derivative (m : Option ℕ) (hx : 0 < x) (hx' : x < 1) :
    HasDerivAt (logBias m Q) (h.logSlope m x) x := by
  have hd (i : ι) : HasDerivAt (fun r : ℝ => Real.log (1-r*h.roots i))
      (-h.roots i/(1-x*h.roots i)) x := by
    simpa using (((hasDerivAt_id' x).mul_const (h.roots i)).const_sub 1).log
      (h.root_pos hx.le hx' i).ne'
  have hh := (rational_deriv m hx').sub
    ((HasDerivAt.fun_sum (u:=univ) (fun i _ => hd i)).div_const 2)
  apply hh.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx hx'] with r hr
  simp only [logBias,h.log_det hr.1.le hr.2,Pi.sub_apply,rational]
  ring

theorem identity (m : Option ℕ) (hx : 0 < x) (hx' : x < 1) :
    regularPart m (x:ℂ) + h.phasePart (x:ℂ) = ((2*x*deriv (logBias m Q) x:ℝ):ℂ) := by
  have hh : h.phasePart (x:ℂ) =
      ((-x*(∑ i, -h.roots i/(1-x*h.roots i)):ℝ):ℂ) := by
    rw [phasePart,Finset.mul_sum,Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    have he : 1-(x:ℂ)*h.roots i ≠ 0 := by exact_mod_cast (h.root_pos hx.le hx' i).ne'
    simp only [Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_sub,
      Complex.ofReal_one]
    field_simp;ring
  rw [rational_identity,hh,(h.derivative m hx hx').deriv,←Complex.ofReal_add]
  unfold logSlope
  congr 1;ring

end Phases

theorem log_zero (m : Option ℕ) (Q : Mat ι) : logBias m Q 0 = 0 := by simp [logBias]

theorem log_cont_zero (m : Option ℕ) (Q : Mat ι) : ContinuousAt (logBias m Q) 0 := by
  have hh : Continuous (fun x : ℝ => ((1-(x:ℂ) • square Q).det).re) :=
    Complex.continuous_re.comp (Continuous.matrix_det (by fun_prop))
  have hg := hh.continuousAt.log (by simp : ((1-((0:ℝ):ℂ) • square Q).det).re ≠ 0)
  unfold logBias
  fun_prop (disch := simp)

end Bias

end ManovaMoments
