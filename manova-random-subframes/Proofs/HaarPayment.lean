module

public import Proofs.HaarGroup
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

variable {G g h α β z : ℝ}

theorem allowance (hd : 0 < d) (hg : 0 < G) (hh : h ≤ 1) (hc : d ≤ G*(1-h*(1-d)))
    (hs : β^2 ≤ d*(β^2+z^2)) : β^2 ≤ G*(β^2+(1-h)*z^2) := by
  apply le_of_mul_le_mul_left _ hd
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg β),
    mul_le_mul_of_nonneg_left hs (mul_nonneg hg.le (sub_nonneg.mpr hh))]

theorem payment (hL : 0 < L) (hg : 0 < g) (hh : h ≤ 1) (hd : 0 < d)
    (hc : d ≤ L^2*g*(1-h*(1-d))) (hs : β^2 ≤ d*(β^2+z^2)) (α : ℝ) :
    2*α*β ≤ L*(g*α^2 + β^2+(1-h)*z^2) := by
  have hw := allowance hd (by positivity) hh hc hs
  apply le_of_mul_le_mul_left _ (mul_pos hL hg)
  linarith only [hw,sq_nonneg (L*g*α-β)]

end Haar

end ManovaMoments
