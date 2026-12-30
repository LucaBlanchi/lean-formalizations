module

public import Proofs.BinaryTensor
public import Proofs.BinarySegments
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

theorem design_norm (B U : Mat ι) (hu : U*Uᴴ=1) (hb : B*B=0)
    (h : B*Uᴴ=Uᴴ*B) :
    (B+Bᴴ*U) * (B+Bᴴ*U)ᴴ = B*Bᴴ + Bᴴ*B := by
  have he : B * (Bᴴ * U)ᴴ = 0 := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,←Matrix.mul_assoc,h,Matrix.mul_assoc,hb,
      Matrix.mul_zero]
  have hf := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero] at hf
  rw [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,he,hf,zero_add,add_zero,
    conjTranspose_mul,conjTranspose_conjTranspose,←Matrix.mul_assoc,Matrix.mul_assoc Bᴴ U,hu,
    Matrix.mul_one]

theorem wave_commute (T S : Mat ι) (h : Commute T S) (n) (a : Word) :
    Commute (wave T n a) S := by
  apply Commute.sum_left
  intro i _
  rw [Commute,SemiconjBy,Matrix.smul_mul,Matrix.mul_smul,(h.pow_left i).eq]

theorem wave_star (T : Mat ι) (n) (a : Word) : (wave T n a)ᴴ = wave Tᴴ n a := by
  simp [wave,conjTranspose_sum,conjTranspose_pow]

def design (T : Mat ι) (r) (c : Fin n → Word) :=
  let B := spin (fun i => wave T r (c i)) true
  B + Bᴴ * Tᴴ ⊗ₖ (1:Mat (Cube n))

theorem design_energy (T : Mat ι) (ht : T*Tᴴ=1) (r) {c : Fin n → Word} (hc : Pack r c) :
    design T r c * (design T r c)ᴴ = (r:ℂ) • 1 := by
  let A (i : Fin n) := wave T r (c i)
  have he (i) : Commute (A i) T := wave_commute _ _ (Commute.refl _) _ _
  have hx (i j) : A i * A j = A j * A i := (wave_commute _ _ (he j).symm _ _).eq
  have hy (i j) : A i * (A j)ᴴ = (A j)ᴴ * A i := by
    have hh : Commute Tᴴ T := (mul_eq_one_comm.mp ht).trans ht.symm
    rw [show (A j)ᴴ=wave Tᴴ r (c j) from wave_star _ _ _]
    exact (wave_commute _ _ (wave_commute _ _ hh _ _).symm _ _).eq
  have hu : Tᴴ ⊗ₖ (1:Mat (Cube n)) * (Tᴴ ⊗ₖ (1:Mat (Cube n)))ᴴ = 1 := by
    rw [conjTranspose_kronecker,conjTranspose_conjTranspose,conjTranspose_one,
      ←mul_kronecker_mul,mul_eq_one_comm.mp ht,Matrix.one_mul,one_kronecker_one]
  have hz : spin A true * (Tᴴ ⊗ₖ (1:Mat (Cube n)))ᴴ =
      (Tᴴ ⊗ₖ (1:Mat (Cube n)))ᴴ * spin A true := by
    rw [conjTranspose_kronecker,conjTranspose_conjTranspose,conjTranspose_one,
      spin_right,spin_left]
    exact congrArg (spin · true) (funext fun i => (he i).eq)
  unfold design
  dsimp only
  rw [design_norm _ _ hu (spin_sq A hx true) hz, spin_norm _ hy,
    show ∑ i, A i * (A i)ᴴ = (r:ℂ) • 1 from hc.identity ι T ht,smul_kronecker,one_kronecker_one]


end Binary

end ManovaMoments
