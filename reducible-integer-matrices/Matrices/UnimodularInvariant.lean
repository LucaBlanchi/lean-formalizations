module

public import Matrices.AdaptedUnimodular
public import Matrices.SectionInvariant

@[expose] public section


/-! Integral upper block triangularization along an invariant rational flag. -/
namespace Matrices
open Matrix Submodule

variable {n r : ℕ} (P : Fin (r+1) → Submodule ℚ (Fin n → ℚ)) (A : Matrix (Fin n) (Fin n) ℤ)

theorem adapted_conjugate_zero (γ : GL (Fin n) ℤ) (level : Fin n → Fin r)
    (had : ∀ i : Fin (r+1),
      span ℚ ((fun j k => (γ k j : ℚ)) '' {j | (level j).val < i.val}) = P i)
    (hinv : ∀ i, (P i).map (A.map (Int.castRingHom ℚ)).toLin' ≤ P i)
    (i j : Fin n) (hij : level j < level i) :
    ((γ⁻¹).val * A * γ.val) i j = 0 := by
  let k := (level i).castSucc
  let f : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    (LinearMap.proj i).comp ((γ⁻¹).val.map (Int.castRingHom ℚ)).toLin'
  have hf : P k ≤ LinearMap.ker f := by
    rw [← had k]
    apply span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    have hne : i ≠ t := by
      intro he
      subst t
      exact lt_irrefl (level i).val ht
    change ((γ⁻¹).val.map (Int.castRingHom ℚ) *ᵥ castRatVec (Fin n) (fun u => γ u t)) i = 0
    rw [← castRatVec_mulVec]
    change (((γ⁻¹).val * γ.val) i t : ℚ) = 0
    simp [hne]
  have hc : castRatVec (Fin n) (fun u => γ u j) ∈ P k := by
    rw [← had k]
    exact subset_span ⟨j,hij,rfl⟩
  have he := hf (hinv k ⟨_,hc,rfl⟩)
  change ((γ⁻¹).val.map (Int.castRingHom ℚ) *ᵥ
    (A.map (Int.castRingHom ℚ) *ᵥ castRatVec (Fin n) (fun u => γ u j))) i = 0 at he
  rw [← castRatVec_mulVec, ← castRatVec_mulVec] at he
  rw [Matrix.mul_assoc]
  exact_mod_cast (show (((γ⁻¹).val * (A * γ.val)) i j : ℚ) = 0 from he)

theorem unimodular_invariant (hP : Monotone P) (h0 : P 0 = ⊥) (ht : P (Fin.last r) = ⊤)
    (hinv : ∀ i, (P i).map (A.map (Int.castRingHom ℚ)).toLin' ≤ P i) :
    ∃ (γ : GL (Fin n) ℤ) (level : Fin n → Fin r),
      (∀ i : Fin (r+1),
        span ℚ ((fun j k => (γ k j : ℚ)) '' {j | (level j).val < i.val}) = P i) ∧
      ∀ i j, level j < level i → ((γ⁻¹).val * A * γ.val) i j = 0 := by
  obtain ⟨γ,level,had⟩ := adapted_unimodular P hP h0 ht
  exact ⟨γ,level,had,adapted_conjugate_zero P A γ level had hinv⟩

end Matrices
