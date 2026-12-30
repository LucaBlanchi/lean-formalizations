module

public import Proofs.FlowScale
public import Proofs.FlowEndpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Flow
open Filter Topology Bias
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P A : Mat ι} {γ p s C K R a : ℝ} {e u z t : ℂ} {b : Bits ι}

namespace Safe
variable (h : Safe C γ p u e z) (hf : Projection P) (hu : IsUnit (base P u b))
    (hk : IsUnit (kernel P γ p z b))
include h hf hu hk

theorem absent {i : ι} (hi : b i = false) :
    M P γ p z b i i = τ γ p z * (Y P u b i i - e) := by
  have := h.l
  have := h.d
  rw [formula h.toCoordinates hf hu hk,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,
    V,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.diagonal_apply_eq,hi]
  simp only [w,Bool.false_eq_true,ite_false,smul_eq_mul,one_mul,mul_one,τ,h.centre]
  field_simp

theorem distinct {i j : ι} (hi : i≠j) :
    M P γ p z b i j = τ γ p z * w γ p z (b i) * w γ p z (b j) * Y P u b i j := by
  rw [formula h.toCoordinates hf hu hk,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,
    V,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.diagonal_apply_ne _ hi]
  simp only [smul_eq_mul,τ]
  ring

end Safe

end Flow

end ManovaMoments
