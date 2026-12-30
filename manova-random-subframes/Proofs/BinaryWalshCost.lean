module

public import Proofs.BinaryCircuit
public import Proofs.BinaryMix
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


open scoped Kronecker

def kernel : Mat Bool := of fun x y => if x then sign y else 1
def decompose (x : Cube (n+1)) : Bool × Cube n := (x 0,fun j => x j.succ)

theorem H_decompose (n) :
    H (n+1) = (kernel ⊗ₖ H n).submatrix decompose decompose := by
  ext i j
  rw [H_apply,chi,Fin.prod_univ_succ,submatrix_apply,kronecker_apply]
  rfl

theorem Circuit.tensor {A : Mat ι} {B : Mat κ} (ha : Circuit A n) (hb : Circuit B k) :
    Circuit (A ⊗ₖ B) (n*Fintype.card κ+Fintype.card ι*k) := by
  have hh := (ha.right κ).mul (hb.left ι)
  rwa [←mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one] at hh

theorem H_cost (n) : Circuit (H n) ((8*n+2)*2^n) := by
  induction n with
  | zero =>
    have hh := Circuit.sparse (H 0) 1
      (fun i => ⟨univ,by simp,fun _ h => False.elim (h (mem_univ _))⟩)
    simpa [cube_card] using hh
  | succ n ih =>
    rw [H_decompose]
    have hk := Circuit.sparse kernel 2
      (fun i => ⟨univ,by simp,fun _ h => False.elim (h (mem_univ _))⟩)
    apply ((hk.tensor ih).restrict _ _).mono
    simp only [Fintype.card_bool,cube_card,pow_succ]
    exact le_of_eq (by ring)

theorem diag_cost (f : ι → ℂ) : Circuit (diagonal f) (2*Fintype.card ι) := by
  have hh := Circuit.sparse (diagonal f) 1
    (fun i => ⟨{i},by simp,fun j hj => by simp [show i ≠ j by simpa [eq_comm] using hj]⟩)
  simpa using hh

theorem L_cost (n) : Circuit (L n) ((8*n+4)*2^n) := by
  apply ((H_cost n).mul (diag_cost quad)).mono
  rw [cube_card]
  exact le_of_eq (by ring)


end Binary

end ManovaMoments
