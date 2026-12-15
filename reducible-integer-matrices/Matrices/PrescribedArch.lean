module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section

namespace Matrices.Prescribed

open NumberField Module
open scoped TensorProduct

variable (E : Type*) [Field E] [NumberField E]
noncomputable section

/-- Scalar extension in the integral basis, with the mixed archimedean
coordinates (one complex embedding from each conjugate pair). -/
def archMap : (ℝ ⊗[ℚ] E) →ₐ[ℝ] mixedEmbedding.mixedSpace E :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) (mixedEmbedding E).toRatAlgHom
    (fun _ _ => Commute.all _ _)

@[simp] theorem archMap_tmul (r : ℝ) (x : E) :
    archMap E (r ⊗ₜ[ℚ] x) = r • mixedEmbedding E x := by
  simp [archMap,Algebra.smul_def]

theorem archMap_bijective : Function.Bijective (archMap E) := by
  let b := (integralBasis E).baseChange ℝ
  let c := mixedEmbedding.latticeBasis E
  have he : (archMap E).toLinearMap = (b.equiv c (Equiv.refl _)).toLinearMap := by
    refine b.ext fun i => ?_
    change archMap E (b i) = b.equiv c (Equiv.refl _) (b i)
    rw [Basis.equiv_apply]
    simp only [b,c,Basis.baseChange_apply,archMap_tmul,one_smul,Equiv.refl_apply,
      mixedEmbedding.latticeBasis_apply]
  change Function.Bijective (archMap E).toLinearMap
  rw [he]
  exact (b.equiv c (Equiv.refl _)).bijective

def archEquiv : (ℝ ⊗[ℚ] E) ≃ₐ[ℝ] mixedEmbedding.mixedSpace E :=
  AlgEquiv.ofBijective (archMap E) (archMap_bijective E)

@[simp] theorem archEquiv_tmul (r : ℝ) (x : E) :
    archEquiv E (r ⊗ₜ[ℚ] x) = r • mixedEmbedding E x := archMap_tmul E r x

end
end Matrices.Prescribed
