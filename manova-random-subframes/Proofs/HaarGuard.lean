module

public import Proofs.HaarOutside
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

variable {ε δ : ℝ}

theorem guard (hi : Interior γ p) (hp : p < γ) (hd : 0 ≤ δ)
    (ht : Sampling.threshold γ p < δ) :
    ∃ r a b : ℝ, 0<r ∧ r<γ ∧ PairRapid γ p a b ∧
      (1-δ)*γ+(1+δ)*r ≤ a ∧ b ≤ (1+δ)*(γ-r) := by
  obtain ⟨hl,hu⟩ := max_lt_iff.mp ht
  have he : 0 < 1+δ := by linarith
  have hl' : 0 < (γ*Sampling.leftEdge γ p-(1-δ)*γ)/(1+δ) := by
    exact div_pos (by nlinarith [hi.hg]) he
  have hu' : 0 < ((1+δ)*γ-γ*Sampling.rightEdge γ p)/(1+δ) := by
    exact div_pos (by nlinarith [hi.hg]) he
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hi.hg (lt_min hl' hu'))
  obtain ⟨hr'',hs⟩ := lt_min_iff.mp hr'
  obtain ⟨hs',hs''⟩ := lt_min_iff.mp hs
  refine ⟨r,(1-δ)*γ+(1+δ)*r,(1+δ)*(γ-r),hr,hr'',?_,le_rfl,le_rfl⟩
  refine pairRapid (rapid_left hi hp ?_) (rapid_right hi ?_)
  · linarith only [(lt_div_iff₀ he).mp hs']
  linarith only [(lt_div_iff₀ he).mp hs'']

theorem safe (hd : 0 ≤ δ) (hl : (1-δ)*γ+(1+δ)*r ≤ a) (hu : b ≤ (1+δ)*(γ-r))
    (hr : ε ≤ r) {x y z : ℝ} (hz : 0 ≤ z)
    (hx : (γ-ε)*z ≤ x) (hx' : x ≤ (γ+ε)*z)
    (hy : a*z ≤ y) (hy' : y ≤ b*z) :
    |y-x| ≤ δ*x := by
  have ht := mul_le_mul_of_nonneg_right hr hz
  have hq := mul_le_mul_of_nonneg_right ht hd
  rw [abs_le]
  constructor
  · linarith only [ht,hq,hx',mul_le_mul_of_nonneg_right hx hd,
      mul_le_mul_of_nonneg_right hl hz,hy]
  linarith only [ht,hq,hx,mul_le_mul_of_nonneg_right hx hd,
      mul_le_mul_of_nonneg_right hu hz,hy']


end Haar

end ManovaMoments
