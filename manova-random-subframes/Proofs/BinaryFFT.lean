module

public import Proofs.BinaryButterfly
public import Proofs.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Binary
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n d r k : ℕ}


variable {w : ℂ}

theorem transform_cost (hw : w^(2^k)=1) :
    Circuit (transform (2^k) w) ((8*k+2)*2^k) := by
  induction k generalizing w with
  | zero =>
    have hh := Circuit.sparse (transform (2^0) w) 1
      (fun i => ⟨univ,by simp,fun _ h => False.elim (h (mem_univ _))⟩)
    simpa using hh
  | succ k ih =>
    rw [pow_succ] at hw ⊢
    rw [butterfly_eq (by positivity) hw]
    have he := ih (w:=w^2) (by rw [←pow_mul,mul_comm,hw])
    apply (((butterfly_cost _ w).mul (he.right (Fin 2))).restrict _ _).mono
    simp only [Fintype.card_fin]
    ring_nf
    exact le_rfl

theorem dft_cost (hw : IsPrimitiveRoot w (2^k)) :
    Circuit (dft (2^k) w) ((8*k+4)*2^k) := by
  have he : dft (2^k) w = (Real.sqrt (2^k:ℕ):ℂ)⁻¹ • transform (2^k) w := by
    ext i j
    simp [dft,transform,div_eq_mul_inv,mul_comm]
  rw [he]
  refine ((transform_cost hw.pow_eq_one).scale _).mono ?_
  rw [Fintype.card_fin]
  exact le_of_eq (by ring)


end Binary

end ManovaMoments
