module

public import Proofs.Definitions
public import Mathlib.LinearAlgebra.Matrix.Kronecker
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

/-- Linear circuit budget for either direction of a matrix product over ℂ.
A sparse layer costs up to a multiplication and an accumulation per nonzero.
The input and output maps in a restriction allow repeated coordinates.
Replication by an identity runs independent copies in parallel. -/
inductive Circuit : ∀ {I J : Type} [Fintype I] [Fintype J], Matrix I J ℂ → ℕ → Prop where
  | sparse {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J ℂ) (d : ℕ)
      (h : ∀ i, ∃ U : Finset J, U.card ≤ d ∧ ∀ j, j ∉ U → A i j = 0) :
      Circuit A (2*Fintype.card I*d)
  | mul {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      {A : Matrix I J ℂ} {B : Matrix J K ℂ} {a b : ℕ} (u : Circuit A a) (v : Circuit B b) :
      Circuit (A*B) (a+b)
  | add {I J : Type} [Fintype I] [Fintype J]
      {A B : Matrix I J ℂ} {a b : ℕ} (u : Circuit A a) (v : Circuit B b) :
      Circuit (A+B) (a+b+Fintype.card I+Fintype.card J)
  | adj {I J : Type} [Fintype I] [Fintype J] {A : Matrix I J ℂ} {a : ℕ} (u : Circuit A a) :
      Circuit Aᴴ a
  | relabel {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
      {A : Matrix I J ℂ} {a : ℕ} (u : Circuit A a) (f : K ≃ I) (g : L ≃ J) :
      Circuit (A.submatrix f g) a
  | restrict {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
      {A : Matrix I J ℂ} {a : ℕ} (u : Circuit A a) (f : K → I) (g : L → J) :
      Circuit (A.submatrix f g) (a+2*Fintype.card K+2*Fintype.card L)
  | left {I J : Type} [Fintype I] [Fintype J] {A : Matrix I J ℂ} {a : ℕ} (u : Circuit A a)
      (K : Type) [Fintype K] [DecidableEq K] :
      Circuit ((1:Mat K) ⊗ₖ A) (Fintype.card K*a)
  | right {I J : Type} [Fintype I] [Fintype J] {A : Matrix I J ℂ} {a : ℕ} (u : Circuit A a)
      (K : Type) [Fintype K] [DecidableEq K] :
      Circuit (A ⊗ₖ (1:Mat K)) (a*Fintype.card K)
  | mono {I J : Type} [Fintype I] [Fintype J] {A : Matrix I J ℂ} {a b : ℕ}
      (u : Circuit A a) (h : a ≤ b) : Circuit A b

omit [DecidableEq κ] in
theorem Circuit.scale {A : Matrix ι κ ℂ} (h : Circuit A n) (z : ℂ) :
    Circuit (z • A) (n+2*Fintype.card ι) := by
  have he : z • A = (z • (1:Mat ι))*A := by rw [Matrix.smul_mul,Matrix.one_mul]
  have hw : Circuit (z • (1:Mat ι)) (2*Fintype.card ι*1) := by
    refine Circuit.sparse _ _ fun i => ⟨{i},by simp,?_⟩
    intro j hj
    simp [show i ≠ j by simpa [eq_comm] using hj]
  rw [he]
  exact (hw.mul h).mono (by omega)


end Binary

end ManovaMoments
