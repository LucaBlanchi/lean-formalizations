module

public import Proofs.BinaryCircuit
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
variable {w : ℂ}

theorem periodic (hw : w^n=1) (k) : w^(k%n) = w^k := by
  calc w^(k%n) = w^(k%n+n*(k/n)) := by rw [pow_add,pow_mul,hw,one_pow,mul_one]
       _ = _ := by rw [Nat.mod_add_div]

def transform (n : ℕ) (w : ℂ) : Mat (Fin n) := of fun i j => w^(i.val*j.val)

def lowIndex (hn : 0 < n) (i : Fin (n*2)) : Fin n := ⟨i.val%n,Nat.mod_lt _ hn⟩
def halfIndex (j : Fin (n*2)) : Fin n × Fin 2 :=
  (⟨j.val/2,by omega⟩,⟨j.val%2,by omega⟩)

def butterfly (hn : 0 < n) (w : ℂ) : Matrix (Fin (n*2)) (Fin n × Fin 2) ℂ :=
  of fun i j => if lowIndex hn i=j.1 then w^(i.val*j.2.val) else 0

theorem butterfly_cost (hn : 0 < n) (w : ℂ) :
    Circuit (butterfly hn w) (2*Fintype.card (Fin (n*2))*2) := by
  refine Circuit.sparse _ _ fun i => ⟨({lowIndex hn i} : Finset (Fin n)) ×ˢ univ,by simp,?_⟩
  rintro ⟨j,k⟩ h
  simp at h
  simp [butterfly,h]

theorem butterfly_mul (hn : 0 < n) (w : ℂ) (D : Mat (Fin n)) (i : Fin (n*2)) (j : Fin n × Fin 2) :
    (butterfly hn w * D ⊗ₖ (1:Mat (Fin 2))) i j =
      w^(i.val*j.2.val)*D (lowIndex hn i) j.1 := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,butterfly,one_apply,
    mul_ite,ite_mul]

theorem butterfly_eq (hn : 0 < n) (hw : w^(n*2)=1) :
    transform (n*2) w =
      (butterfly hn w * transform n (w^2) ⊗ₖ (1:Mat (Fin 2))).submatrix id halfIndex := by
  have hh : (w^2)^n=1 := by rw [←pow_mul,mul_comm,hw]
  ext i j
  rw [submatrix_apply,butterfly_mul]
  change w^(i.val*j.val) = w^(i.val*(j.val%2))*(w^2)^((i.val%n)*(j.val/2))
  rw [pow_mul (w^2),periodic hh,←pow_mul,←pow_mul,←pow_add]
  congr 1
  calc _ = i.val*(j.val%2 + 2*(j.val/2)) := by rw [Nat.mod_add_div]
       _ = _ := by ring


end Binary

end ManovaMoments
