module

public import Proofs.BinaryDesign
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

def mix (A : Mat (ι × Cube n)) :=
  (1:Mat ι) ⊗ₖ L n * A * (1:Mat ι) ⊗ₖ H n

theorem mix_spin (A : Fin n → Mat ι) (b : Bool) :
    mix (spin A b) = ∑ i, A i ⊗ₖ mixed i b := by
  simp only [mix,spin,Finset.mul_sum,Finset.sum_mul,←mul_kronecker_mul,Matrix.one_mul,
    Matrix.mul_one,mixed]

theorem mix_design (T : Mat ι) (r) (c : Fin n → Word) :
    mix (design T r c) = (∑ i, wave T r (c i) ⊗ₖ mixed i true) +
    ∑ i, ((wave T r (c i))ᴴ * Tᴴ) ⊗ₖ mixed i false := by
  have he (A B : Mat (ι × Cube n)) : mix (A+B) = mix A + mix B := by
    rw [mix,Matrix.mul_add,Matrix.add_mul]; rfl
  unfold design
  dsimp only
  rw [he,spin_star,spin_right,mix_spin,mix_spin]
  rfl

theorem mix_energy (A : Mat (ι × Cube n)) (a : ℂ) (ha : A*Aᴴ=a • 1) :
    mix A * (mix A)ᴴ = (2^n*a*2^n) • 1 := by
  have he (B : Mat (Cube n)) (h : B*Bᴴ=(2^n:ℂ) • 1) :
      (1:Mat ι) ⊗ₖ B * ((1:Mat ι) ⊗ₖ B)ᴴ = (2^n:ℂ) • 1 := by
    rw [conjTranspose_kronecker,conjTranspose_one,←mul_kronecker_mul,h,Matrix.one_mul,
      kronecker_smul,one_kronecker_one]
  unfold mix
  rw [conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc _ _ ( _ * A)ᴴ,he _ (H_mul _),
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,conjTranspose_mul,Matrix.mul_assoc,
    ←Matrix.mul_assoc A,ha,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,he _ (L_mul _),
    smul_smul,smul_smul,mul_assoc]

def hadamard (T : Mat ι) (r) (c : Fin (2*m+1) → Word) :=
  (2^m:ℂ)⁻¹ • mix (design T r c)

theorem hadamard_energy (T : Mat ι) (ht : T*Tᴴ=1) (r) {c : Fin (2*m+1) → Word}
    (hc : Pack r c) :
    hadamard T r c * (hadamard T r c)ᴴ = ((2:ℂ)*r*2^(2*m+1)) • 1 := by
  rw [hadamard,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    mix_energy _ _ (design_energy T ht r hc),smul_smul,smul_smul]
  congr 1
  simp only [star_inv₀,star_pow,star_ofNat,pow_succ,pow_mul']
  field_simp


end Binary

end ManovaMoments
