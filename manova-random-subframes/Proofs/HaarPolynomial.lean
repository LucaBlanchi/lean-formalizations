module

public import Proofs.HaarReflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Haar
open MeasureTheory Filter Topology Module
open scoped InnerProductSpace RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A B : Submodule ℝ E} {x y z u v : E} {a b c d t r s L γ p η : ℝ}

open Real

def dd (a b t : ℝ) := 2*((-sin t)*a+cos t*b)
def X' (a b t : ℝ) := (-sin t)*dx a b t + cos t*dd a b t
def Y' (a b t : ℝ) := cos t*dx a b t+sin t*dd a b t
def Z' (a b t : ℝ) := 2*X a b t*X' a b t

def poly (n : ℕ) (a b c t : ℝ) := (Z a b c t)^n * X a b t * Y a b t
def slope (n : ℕ) (a b c t : ℝ) :=
  ((n:ℝ)*(Z a b c t)^(n-1)*Z' a b t*X a b t+(Z a b c t)^n*X' a b t)*Y a b t +
    (Z a b c t)^n*X a b t*Y' a b t

theorem poly_deriv (n : ℕ) (a b c t : ℝ) :
    HasDerivAt (fun s => poly n a b c s) (slope n a b c t) t := by
  have hc := Real.hasDerivAt_cos t
  have hs := Real.hasDerivAt_sin t
  have hd : HasDerivAt (dx a b) (dd a b t) t :=
    ((hc.mul_const a).add (hs.mul_const b)).const_mul 2
  have hx : HasDerivAt (X a b) (X' a b t) t := (hc.mul hd).sub_const a
  have hy : HasDerivAt (Y a b) (Y' a b t) t := (hs.mul hd).sub_const b
  have hz : HasDerivAt (Z a b c) (Z' a b t) t := by
    simpa only [Z',Z,Nat.cast_ofNat,Nat.reduceSub,pow_one] using! (((hx.pow 2).const_add c).sub_const (a^2))
  exact ((hz.pow n).mul hx).mul hy

theorem slope_zero (n : ℕ) (a b c : ℝ) :
    slope n a b c 0 = 2*c^n*(a^2-b^2) - 4*n*c^(n-1)*a^2*b^2 := by
  simp [slope,Z,Z',X,Y,X',Y',dx,dd,two_mul]
  ring

end Haar

end ManovaMoments
