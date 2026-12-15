module

public import Matrices.CoprimeDiagonalBlocks
public import Matrices.SectionInvariant
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section


namespace Matrices
open Matrix Module Polynomial

variable {k l : ℕ} (A : Matrix (Fin (k+l)) (Fin (k+l)) ℤ)
    (γ : GL (Fin (k+l)) ℤ) {f g : ℚ[X]}

/-- The diagonal blocks of the integral conjugate realize the two prescribed
rational factors once the first columns span the primary kernel. -/
theorem unimodular_coprime_blocks (hc : IsCoprime f g)
    (he : f * g = (A.map (Int.castRingHom ℚ)).charpoly) (hf : f.Monic)
    (hs : Submodule.span ℚ (Set.range (fun (i : Fin k) j => (γ j (i.castAdd l) : ℚ))) =
      LinearMap.ker (aeval (A.map (Int.castRingHom ℚ)).toLin' f)) :
    let M := ((γ⁻¹).val * A * γ.val).submatrix
      (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)) finSumFinEquiv
    M.toBlocks₂₁ = 0 ∧ (M.toBlocks₁₁.map (Int.castRingHom ℚ)).charpoly = f ∧
      (M.toBlocks₂₂.map (Int.castRingHom ℚ)).charpoly = g := by
  let e := (GeneralLinearGroup.toLin (GeneralLinearGroup.map (Int.castRingHom ℚ) γ)).toLinearEquiv
  let σ : Fin k ⊕ Fin l ≃ Fin (k+l) := finSumFinEquiv
  let b := ((Pi.basisFun ℚ (Fin (k+l))).map e).reindex σ.symm
  let B := (A.map (Int.castRingHom ℚ)).toLin'
  let M := ((γ⁻¹).val * A * γ.val).submatrix σ σ
  have hb (i : Fin k ⊕ Fin l) : b i = castRatVec (Fin (k+l)) (γ.val.col (σ i)) := by
    unfold b
    rw [Basis.reindex_apply, Basis.map_apply, Pi.basisFun_apply]
    change γ.val.map (Int.castRingHom ℚ) *ᵥ Pi.single (σ i) 1 = _
    rw [Matrix.mulVec_single_one]
    rfl
  have hspan : Submodule.span ℚ (Set.range (fun i : Fin k => b (.inl i))) =
      LinearMap.ker (aeval B f) := by
    simp only [hb]
    exact hs
  have hm : LinearMap.toMatrix b b B = M.map (Int.castRingHom ℚ) := by
    ext i j
    rw [LinearMap.toMatrix_apply, hb]
    unfold b
    rw [Basis.repr_reindex_apply]
    change ((γ⁻¹).val.map (Int.castRingHom ℚ) *ᵥ
      (A.map (Int.castRingHom ℚ) *ᵥ castRatVec (Fin (k+l)) (γ.val.col (σ j)))) (σ i) = _
    rw [← castRatVec_mulVec, ← castRatVec_mulVec]
    unfold M
    rw [Matrix.mul_assoc]
    rfl
  have hchar : B.charpoly = f*g := (Matrix.charpoly_toLin' _).trans he.symm
  have h := coprime_diagonal_blocks b hc hchar hf hspan
  rw [hm] at h
  refine ⟨?_, h.2⟩
  ext i j
  have hz : (M.toBlocks₂₁ i j : ℚ) = 0 := Matrix.ext_iff.mpr h.1 i j
  exact_mod_cast hz

end Matrices
