module

public import Proofs.BinarySpinCost
public import Proofs.BinaryHadamard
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


open scoped Kronecker Fin.CommRing

variable [NeZero n]

theorem cycle_cost (n) [NeZero n] : Circuit (cycle n) (2*n) := by
  have hh := Circuit.sparse (cycle n) 1 (fun i => ⟨{i+1},by simp,fun j hj => by
    simp [cycle_apply,show i+1 ≠ j by simpa [eq_comm] using hj]⟩)
  simpa using hh

theorem design_cost (hr : r ≤ n) (c : Fin d → Word) :
    Circuit (design (cycle n) r c)
      ((128*Nat.log 2 n+388+16*d)*n*2^d) := by
  have hb := spin_cost hr c
  apply (hb.add (hb.adj.mul ((cycle_cost n).adj.right (Cube d)))).mono
  simp only [Fintype.card_prod,Fintype.card_fin,cube_card]
  exact le_of_eq (by ring)

theorem mixed_cost (hr : r ≤ n) (c : Fin d → Word) (z : ℂ) :
    Circuit (z • mix (design (cycle n) r c))
      ((128*Nat.log 2 n+396+32*d)*n*2^d) := by
  have hb := design_cost hr c
  have hl := (L_cost d).left (Fin n)
  have hh := (H_cost d).left (Fin n)
  apply (((hl.mul hb).mul hh).scale z).mono
  simp only [Fintype.card_prod,Fintype.card_fin,cube_card]
  exact le_of_eq (by ring)

theorem cost_bound (d : ℕ) :
    (128*Nat.log 2 n+396+32*d)*n*2^d ≤ 400*(1+Nat.log 2 (n*2^d))*(n*2^d) := by
  have hn := NeZero.pos n
  have hl : n ≤ n*2^d := Nat.le_mul_of_pos_right _ (by positivity)
  have hd : 2^d ≤ n*2^d := Nat.le_mul_of_pos_left _ hn
  have hs := Nat.log_mono_right (b:=2) hl
  have hm := Nat.le_log_of_pow_le (by decide : 1 < 2) hd
  rw [mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem hadamard_cost (hr : r ≤ n) (c : Fin (2*m+1) → Word) :
    Circuit (hadamard (cycle n) r c)
      (400*(1+Nat.log 2 (Fintype.card (Fin n × Cube (2*m+1))))*
        Fintype.card (Fin n × Cube (2*m+1))) := by
  simp only [Fintype.card_prod,Fintype.card_fin,cube_card]
  exact (mixed_cost hr c _).mono (cost_bound _)


end Binary

end ManovaMoments
