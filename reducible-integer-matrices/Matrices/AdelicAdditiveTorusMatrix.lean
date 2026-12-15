module

public import Matrices.AdelicAdditiveTorusVector
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n a : ℕ}

theorem adelic_torus_mulVec (M : Matrix (Fin a) (Fin n) K)
    (hs : Function.Surjective M.mulVec)
    {f : AdelicVector K a → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in adelicVectorCell K n, ∑' q : Fin a → K,
      f (adelicDiagonalVector q + M.map (algebraMap K (AdeleRing (𝓞 K) K)) *ᵥ x)
      ∂adelicVectorHaar K n) = ∫⁻ y, f y ∂adelicVectorHaar K a := by
  let φ := algebraMap K (AdeleRing (𝓞 K) K)
  let r := (M.map φ).mulVecLin.toAddMonoidHom
  have hm : Measurable r := (continuous_const.matrix_mulVec continuous_id).measurable
  have hr : Function.Surjective (M.map φ).mulVec := by
    obtain ⟨N,hN⟩ := mulVec_surjective_iff_exists_right_inverse.mp hs
    exact mulVec_surjective_iff_exists_right_inverse.mpr
      ⟨N.map φ,by rw [← Matrix.map_mul,hN,Matrix.map_one _ (map_zero φ) (map_one φ)]⟩
  refine adelic_torus_average r hm hr ?_ hf
  intro x
  exact (adelicVectorLattice_mem _).mpr ⟨M *ᵥ x,funext (φ.map_mulVec M x)⟩

theorem adelic_torus_vecMul (M : Matrix (Fin n) (Fin a) K)
    (hs : ∃ L, L * M = (1 : Matrix (Fin a) (Fin a) K))
    {f : AdelicVector K a → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in adelicVectorCell K n, ∑' q : Fin a → K,
      f (adelicDiagonalVector q + x ᵥ* M.map (algebraMap K (AdeleRing (𝓞 K) K)))
      ∂adelicVectorHaar K n) = ∫⁻ y, f y ∂adelicVectorHaar K a := by
  have he : Function.Surjective Mᵀ.mulVec := by
    obtain ⟨L,hL⟩ := hs
    exact mulVec_surjective_iff_exists_right_inverse.mpr ⟨Lᵀ,by rw [← transpose_mul,hL,transpose_one]⟩
  simpa only [transpose_map,mulVec_transpose] using adelic_torus_mulVec Mᵀ he hf

end
end Matrices
