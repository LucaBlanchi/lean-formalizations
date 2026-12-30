module

public import Proofs.OptimalReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ : ℝ} {F : Matrix κ ι ℂ}

omit [DecidableEq ι] in
theorem Tight.pos (hf : Tight γ F) : PosDef (F*Fᴴ) := by
  classical
  have hh : Injective Fᴴ.mulVec := by
    intro x y he
    have hu := congrArg (fun u => ((γ:ℂ) • F) *ᵥ u) he
    simp only [mulVec_mulVec,Matrix.smul_mul,hf.1,one_mulVec] at hu
    exact hu
  have hu := PosDef.one.conjTranspose_mul_mul_same hh
  rwa [conjTranspose_conjTranspose,Matrix.mul_one] at hu

omit [DecidableEq ι] in
theorem Tight.row (hf : Tight γ F) : rowProjection F = gram γ F := by
  have hh : (F*Fᴴ)⁻¹ = (γ:ℂ) • (1:Mat κ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul,Matrix.mul_one,hf.1]
  rw [rowProjection,hh,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,gram]

omit [DecidableEq ι] in
theorem Tight.normalized (hf : Tight γ F) (i : κ) : γ*lambdas F i = 1 := by
  let U := (hf.pos.isHermitian.eigenvectorUnitary : Mat κ)
  have hu : Uᴴ*U = 1 := hf.pos.isHermitian.eigenvectorUnitary.2.1
  have he : F*Fᴴ = rotateDiag U (lambdas F) := hf.pos.isHermitian.spectral_theorem
  have hh := congrArg (fun A => (Uᴴ*A*U) i i) hf.1
  simp only [he,rotateDiag,Matrix.mul_smul,Matrix.smul_mul,hu,
    Matrix.mul_one,Matrix.mul_assoc,Matrix.smul_apply,one_apply_eq,smul_eq_mul] at hh
  rw [←Matrix.mul_assoc,hu,Matrix.one_mul,diagonal_apply_eq] at hh
  exact_mod_cast hh

theorem Tight.loss (hf : Tight γ F) : subframeLoss γ F = offFourth (gram γ F) := by
  simp [subframeLoss,hf.row,deviation,hf.normalized,diagCost,hf.flat.2.2]

omit [DecidableEq ι] in
theorem stretch (Z : Matrix κ ι ℂ) (hz : Z*Zᴴ=1) (hg : 0 < γ)
    (hd : ∀ i, (Zᴴ*Z) i i = γ) :
    Tight γ ((Real.sqrt γ⁻¹:ℂ) • Z) ∧ gram γ ((Real.sqrt γ⁻¹:ℂ) • Z) = Zᴴ*Z := by
  have hx : (γ:ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hu := scaled_gram Z (inv_nonneg.mpr hg.le)
  refine ⟨⟨?_,?_⟩,?_⟩
  · have hh := scaled_gram Zᴴ (inv_nonneg.mpr hg.le)
    rw [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,conjTranspose_conjTranspose,hz] at hh
    rw [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,hh,smul_smul,Complex.ofReal_inv,
      mul_inv_cancel₀ hx,one_smul]
  · intro i
    rw [hu,Matrix.smul_apply,hd,smul_eq_mul,Complex.ofReal_inv,inv_mul_cancel₀ hx]
  rw [gram,hu,smul_smul,Complex.ofReal_inv,mul_inv_cancel₀ hx,one_smul]

end ManovaMoments
