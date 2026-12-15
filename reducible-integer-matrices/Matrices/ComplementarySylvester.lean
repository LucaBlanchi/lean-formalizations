module

public import Matrices.IntegralProjector
public import Matrices.UnimodularCoprimeBlocks

@[expose] public section


namespace Matrices
open Matrix Module Submodule Polynomial

variable {k l : ℕ}

theorem split_commuting_equation (M N : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℤ)
    (d : ℕ) (h : M * N = N * M) (h₁ : N.toBlocks₁₁ = 0)
    (h₂ : N.toBlocks₂₂ = d • 1) :
    N.toBlocks₁₂ * M.toBlocks₂₂ - M.toBlocks₁₁ * N.toBlocks₁₂ = d • M.toBlocks₁₂ := by
  have hh : M.toBlocks₁₁ * N.toBlocks₁₂ + M.toBlocks₁₂ * N.toBlocks₂₂ =
      N.toBlocks₁₁ * M.toBlocks₁₂ + N.toBlocks₁₂ * M.toBlocks₂₂ := by
    have h' := congrArg Matrix.toBlocks₁₂ h
    conv_lhs at h' => rw [← fromBlocks_toBlocks M,← fromBlocks_toBlocks N,fromBlocks_multiply]
    conv_rhs at h' => rw [← fromBlocks_toBlocks N,← fromBlocks_toBlocks M,fromBlocks_multiply]
    exact h'
  rw [h₁,h₂,Matrix.zero_mul,zero_add,Matrix.mul_smul,Matrix.mul_one] at hh
  rw [← hh,add_sub_cancel_left]

theorem complementary_sylvester (A : Matrix (Fin (k+l)) (Fin (k+l)) ℤ)
    (γ : GL (Fin (k+l)) ℤ) {W U : Submodule ℚ (Fin (k+l) → ℚ)}
    (hc : IsCompl W U)
    (hW : ∀ x ∈ W, A.map (Int.castRingHom ℚ) *ᵥ x ∈ W)
    (hU : ∀ x ∈ U, A.map (Int.castRingHom ℚ) *ᵥ x ∈ U)
    (hs : span ℚ (Set.range (fun (i : Fin k) j => (γ j (i.castAdd l) : ℚ))) = W) :
    let M := ((γ⁻¹).val * A * γ.val).submatrix
      (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)) finSumFinEquiv
    ∃ (d : ℕ) (X : Matrix (Fin k) (Fin l) ℤ), 0 < d ∧
      (d:ℝ) ≤ rationalHeight W * rationalHeight U ∧
      X * M.toBlocks₂₂ - M.toBlocks₁₁ * X = d • M.toBlocks₁₂ := by
  let e : Fin k ⊕ Fin l ≃ Fin (k+l) := finSumFinEquiv
  let J := (γ⁻¹).val * A * γ.val
  have hJ : γ.val * J = A * γ.val := by simp [J,← Matrix.mul_assoc]
  obtain ⟨d,Y,hp,hd,ha,hy,hz⟩ := complementary_integer_matrix hc A γ.val hW hU J hJ
  let N := ((γ⁻¹).val * Y).submatrix e e
  intro M
  refine ⟨d,N.toBlocks₁₂,hp,hd, split_commuting_equation M N d ?_ ?_ ?_⟩
  · change J.submatrix e e * ((γ⁻¹).val * Y).submatrix e e =
      ((γ⁻¹).val * Y).submatrix e e * J.submatrix e e
    rw [submatrix_mul_equiv,submatrix_mul_equiv]
    have he : J * (γ⁻¹).val = (γ⁻¹).val * A := by simp [J,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc J,he,Matrix.mul_assoc,ha,Matrix.mul_assoc]
  · ext a b
    have hg : γ.val.col (b.castAdd l) ∈ rationalSection W := by
      rw [mem_rationalSection,← hs]
      exact subset_span ⟨b,rfl⟩
    have hw := (rationalSection W).sub_mem ((rationalSection W).nsmul_mem hg d) (hz (b.castAdd l))
    rw [sub_sub_cancel] at hw
    have he := Submodule.disjoint_def.mp hc.disjoint _ ((mem_rationalSection _).mp hw)
      ((mem_rationalSection _).mp (hy _))
    have h0 := castRatVec_injective (he.trans (map_zero _).symm)
    change ((γ⁻¹).val *ᵥ Y.col (b.castAdd l)) (a.castAdd l) = 0
    rw [h0,mulVec_zero]
    rfl
  · ext a b
    let j := b.natAdd k
    let i := a.natAdd k
    let f : (Fin (k+l) → ℚ) →ₗ[ℚ] ℚ :=
      (LinearMap.proj i).comp ((γ⁻¹).val.map (Int.castRingHom ℚ)).toLin'
    have hf : W ≤ LinearMap.ker f := by
      rw [← hs]
      apply span_le.mpr
      rintro _ ⟨t,rfl⟩
      change ((γ⁻¹).val.map (Int.castRingHom ℚ) *ᵥ castRatVec _ (γ.val.col (t.castAdd l))) i = 0
      rw [← castRatVec_mulVec]
      change (((γ⁻¹).val * γ.val) i (t.castAdd l) : ℚ) = 0
      have hne : i ≠ t.castAdd l := by simp [i,Fin.ext_iff]; omega
      simp [hne]
    have hh := hf ((mem_rationalSection _).mp (hz j))
    change ((γ⁻¹).val.map (Int.castRingHom ℚ) *ᵥ castRatVec _ (d • γ.val.col j - Y.col j)) i = 0 at hh
    rw [← castRatVec_mulVec,Matrix.mulVec_sub,Matrix.mulVec_smul] at hh
    change ((d • ((γ⁻¹).val * γ.val) i j - ((γ⁻¹).val * Y) i j : ℤ) : ℚ) = 0 at hh
    rw [Int.cast_eq_zero, sub_eq_zero,Units.inv_mul] at hh
    change ((γ⁻¹).val * Y) i j = _
    rw [← hh]
    simp [i,j,Matrix.one_apply]

end Matrices
