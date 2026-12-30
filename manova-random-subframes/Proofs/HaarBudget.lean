module

public import Proofs.HaarPayment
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

structure Setup (G R L η : ℝ) : Prop where
  pos : 0 < G
  range : G < L^2
  low : 0 < L
  high : L < 1
  rate : 0 < η
  small : η < 1
  relation : G*(1-G) ≤ R*(L^2-G)
  more : G < R

variable {G R : ℝ}

theorem Setup.lt (s : Setup G R L η) : G < 1 := by
  nlinarith [s.range,s.low,s.high]

theorem Setup.rpos (s : Setup G R L η) : 0 < R := s.pos.trans s.more

theorem Setup.weight (s : Setup G R L η) : 0 < G/L^2 ∧ G/L^2 ≤ 1 :=
  ⟨div_pos s.pos (s.pos.trans s.range),(div_le_one (s.pos.trans s.range)).mpr s.range.le⟩

theorem Setup.weights (s : Setup G R L η) (hd : 0 < d) (hb : 0 < b) (hm : d+R*b ≤ G) :
    d < 1 ∧ b < 1 ∧ ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧
      d ≤ L^2*(G/L^2)*(1-h*(1-d)) ∧ b ≤ L^2*h*(1-G/L^2*(1-b)) := by
  have hp := sub_pos.mpr s.range
  have hw := add_pos hp (mul_pos s.pos hb)
  refine ⟨by linarith [s.lt,mul_pos s.rpos hb],?_,b/(L^2-G+G*b),div_pos hb hw,?_,?_,?_⟩
  · exact lt_of_mul_lt_mul_left (by linarith [s.more] : R*b<R*1) s.rpos.le
  · rw [div_le_one hw]
    apply le_of_mul_le_mul_left _ s.pos
    linarith only [mul_le_mul_of_nonneg_right s.relation hb.le,
      mul_le_mul_of_nonneg_right hm hp.le,mul_pos hd hp]
  · have hl := s.pos.trans s.range
    rw [mul_div_cancel₀ _ hl.ne']
    field_simp
    linarith only [mul_le_mul_of_nonneg_right s.relation hb.le,
      mul_le_mul_of_nonneg_right hm hp.le]
  have hl := s.low
  field_simp
  rw [mul_comm b G,le_div_iff₀ hw]
  linarith


end Haar

end ManovaMoments
