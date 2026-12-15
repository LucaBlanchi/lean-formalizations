module

public import Matrices.UnimodularInvariant
public import Matrices.BasisReindexBlocks

@[expose] public section


/-! Integral coordinates for the matrices preserving a rational flag. -/
namespace Matrices
open Matrix Submodule

variable {n r : ℕ} (P : Fin (r+1) → Submodule ℚ (Fin n → ℚ))
    (γ : GL (Fin n) ℤ) (level : Fin n → Fin r)
    (had : ∀ i : Fin (r+1),
      span ℚ ((fun j k => (γ k j : ℚ)) '' {j | (level j).val < i.val}) = P i)

include had in
theorem adapted_conjugate_iff (A : Matrix (Fin n) (Fin n) ℤ) :
    (∀ i, (P i).map (A.map (Int.castRingHom ℚ)).toLin' ≤ P i) ↔
      ∀ i j, level j < level i → ((γ⁻¹).val * A * γ.val) i j = 0 := by
  refine ⟨adapted_conjugate_zero P A γ level had, ?_⟩
  intro hz k
  rw [map_le_iff_le_comap]
  conv_lhs => rw [← had k]
  apply span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  let D := (γ⁻¹).val * A * γ.val
  have he : γ.val * D = A * γ.val := by
    unfold D
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    simp
  change A.map (Int.castRingHom ℚ) *ᵥ castRatVec (Fin n) (fun u => γ u j) ∈ P k
  rw [← castRatVec_mulVec]
  change castRatVec (Fin n) (fun u => (A * γ.val) u j) ∈ P k
  rw [← he]
  have hex : castRatVec (Fin n) (fun u => (γ.val * D) u j) =
      ∑ i, (D i j : ℚ) • (fun u => (γ u i : ℚ)) := by
    ext u
    simp [castRatVec, Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [hex]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : (level i).val < k.val
  · apply Submodule.smul_mem
    rw [← had k]
    exact subset_span ⟨i,hi,rfl⟩
  · have hji : (level j).val < (level i).val := lt_of_lt_of_le hj (le_of_not_gt hi)
    rw [show D i j = 0 from hz i j hji, Int.cast_zero, zero_smul]
    exact (P k).zero_mem

def flagIntegralModel (had : ∀ i : Fin (r+1),
    span ℚ ((fun j k => (γ k j : ℚ)) '' {j | (level j).val < i.val}) = P i) :
    {A : Matrix (Fin n) (Fin n) ℤ // ∀ i, (P i).map (A.map (Int.castRingHom ℚ)).toLin' ≤ P i} ≃
    {D : Matrix (Fin n) (Fin n) ℤ // ∀ i j, level j < level i → D i j = 0} where
  toFun A := ⟨_, (adapted_conjugate_iff P γ level had A.val).mp A.property⟩
  invFun D := ⟨γ.val * D.val * (γ⁻¹).val, by
    apply (adapted_conjugate_iff P γ level had _).mpr
    simpa [Matrix.mul_assoc] using D.property⟩
  left_inv A := by
    apply Subtype.ext
    change γ.val * ((γ⁻¹).val * A.val * γ.val) * (γ⁻¹).val = A.val
    simp [Matrix.mul_assoc]
  right_inv D := by
    apply Subtype.ext
    change (γ⁻¹).val * (γ.val * D.val * (γ⁻¹).val) * γ.val = D.val
    simp [Matrix.mul_assoc]

/-- Group the integral coordinates by their levels, allowing empty blocks. -/
noncomputable def levelBlockModel :
    {D : Matrix (Fin n) (Fin n) ℤ // ∀ i j, level j < level i → D i j = 0} ≃
    {U : BlockMat (levelSize level) ℤ // ∀ i j, j < i → U i j = 0} := by
  let e := (levelIndexEquiv level).symm.trans (Equiv.sigmaFiberEquiv level)
  have he (a : BlockIndex (levelSize level)) : level (e a) = a.1 :=
    ((levelIndexEquiv level).symm a).2.property
  have he' (i) : (e.symm i).1 = level i := by simpa using (he (e.symm i)).symm
  refine {
    toFun := fun D => ⟨unpackBlock (D.val.submatrix e e), ?_⟩
    invFun := fun U => ⟨(flattenBlock U.val).submatrix e.symm e.symm, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro i j h
    ext a b
    exact D.property (e ⟨i,a⟩) (e ⟨j,b⟩) (by rw [he, he]; exact h)
  · intro i j h
    change U.val (e.symm i).1 (e.symm j).1 (e.symm i).2 (e.symm j).2 = 0
    rw [U.property _ _ (by rw [he', he']; exact h)]
    rfl
  · intro D
    apply Subtype.ext
    ext i j
    change D.val (e (e.symm i)) (e (e.symm j)) = D.val i j
    simp
  · intro U
    apply Subtype.ext
    apply flattenBlock_injective
    ext i j
    change flattenBlock U.val (e.symm (e i)) (e.symm (e j)) = flattenBlock U.val i j
    simp

noncomputable def flagIntegralBlocks (had : ∀ i : Fin (r+1),
    span ℚ ((fun j k => (γ k j : ℚ)) '' {j | (level j).val < i.val}) = P i) :
    {A : Matrix (Fin n) (Fin n) ℤ // ∀ i, (P i).map (A.map (Int.castRingHom ℚ)).toLin' ≤ P i} ≃
    {U : BlockMat (levelSize level) ℤ // ∀ i j, j < i → U i j = 0} :=
  (flagIntegralModel P γ level had).trans (levelBlockModel level)

end Matrices
