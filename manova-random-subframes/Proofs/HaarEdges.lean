module

public import Proofs.HaarRapid
public import Proofs.SamplingEdge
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

theorem rapid_zero (hg : 0 < γ) (ht : γ < t) : Rapid γ 0 t := by
  rcases le_or_gt 1 t with h|h
  · exact rapid_one γ 0 h
  obtain ⟨G,hG,hG'⟩ := exists_between ht
  have hv : ∃ G : ℝ, γ < G ∧ G ≤ 1 ∧ G*(1-G)*0 < (G-γ)*(t-G) :=
    ⟨G,hG,(hG'.trans h).le,by rw [mul_zero]; exact mul_pos (sub_pos.mpr hG) (sub_pos.mpr hG')⟩
  obtain ⟨_,_,_,_,s,hs,hh⟩ := optimize hg h hv le_rfl
  exact rapid_of_setup s hs hh

theorem rapid_right (hi : Interior γ p) (ht : γ*Sampling.rightEdge γ p < t) :
    Rapid γ p t := by
  rcases le_or_gt 1 t with h|h
  · exact rapid_one γ p h
  unfold Sampling.rightEdge at ht
  split at ht
  · rw [mul_div_cancel₀ _ hi.hg.ne'] at ht
    linarith
  next hh =>
    rw [mul_div_cancel₀ _ hi.hg.ne'] at ht
    obtain ⟨G,hG,hG',he⟩ := vertex hi (le_of_not_gt hh)
    have hw := he.symm.trans_lt (mul_lt_mul_of_pos_left
      (sub_lt_sub_right ht G) (sub_pos.mpr hG))
    obtain ⟨_,_,_,_,s,hs,hq⟩ := optimize hi.hg h ⟨G,hG,hG',hw⟩ hi.hp.le
    exact rapid_of_setup s hs hq

theorem rapid_left (hi : Interior γ p) (hp : p < γ) (ht : t < γ*Sampling.leftEdge γ p) :
    Rapid (1-γ) p (1-t) := by
  apply rapid_right ⟨sub_pos.mpr hi.hr,by linarith [hi.hg],hi.hp,hi.hq⟩
  have hh : radius (1-γ) p = radius γ p := by
    unfold radius
    rw [show (1-γ)*(1-p)*p*(1-(1-γ))=γ*(1-p)*p*(1-γ) by ring]
  rw [Sampling.rightEdge,ite_eq_right (by linarith),mul_div_cancel₀ _ (sub_pos.mpr hi.hr).ne',hh]
  rw [Sampling.leftEdge,mul_div_cancel₀ _ hi.hg.ne'] at ht
  unfold arcMid at *
  linarith only [ht]


end Haar

end ManovaMoments
