module

public import Proofs.BinaryDuplicate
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


theorem overhead (hm : m ≤ n) (hk : k ≤ n) :
    400*(1+Nat.log 2 k)*k+6*k+2*m+2*n+2*m ≤ 412*(1+Nat.log 2 n)*n := by
  have hh : 400*(1+Nat.log 2 k)*k ≤ 400*(1+Nat.log 2 n)*n :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.log_mono_right hk) _)) hk
  linarith [Nat.zero_le (Nat.log 2 n*n)]

omit [DecidableEq ι] [DecidableEq κ] in
theorem lifted_cost (Z : Matrix (Fin m) (ι ⊕ κ) ℂ)
    (h : Circuit Z (400*(1+Nat.log 2 (Fintype.card (ι ⊕ κ)))*Fintype.card (ι ⊕ κ)+
      6*Fintype.card (ι ⊕ κ))) (e : Fin n ≃ (ι ⊕ κ) ⊕ ι)
    (hm : m ≤ n) (hn : Fintype.card (ι ⊕ κ) ≤ n) :
    Circuit ((lifted Z).submatrix id e) (412*(1+Nat.log 2 n)*n) := by
  let f := fun j => Sum.elim id Sum.inl (e j)
  let z := (Real.sqrt ((Fintype.card (ι ⊕ κ):ℝ)/m):ℂ)
  have he : (lifted Z).submatrix id e = z • Z.submatrix id f := by
    ext i j
    simp only [submatrix_apply,Matrix.smul_apply,lifted,f]
    cases e j <;> rfl
  rw [he]
  apply ((h.restrict id f).scale z).mono
  simp only [Fintype.card_fin]
  exact overhead hm hn


end Binary

end ManovaMoments
