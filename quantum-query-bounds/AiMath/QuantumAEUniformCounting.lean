module

public import AiMath.QuantumAEProgram
public import AiMath.QuantumAEVendor.Papers.arxiv_2608_00741.AmplitudeAmplification

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Cslib.Quantum Papers.arxiv_2608_00741
noncomputable section

/-- A fixed normalized state, independent of the unknown bit string. -/
def countUniformState (n : ℕ) : EuclideanSpace ℂ (Fin n×Bool) :=
  WithLp.toLp 2 fun p => if p.2 then 0 else (((Real.sqrt (n:ℝ))⁻¹:ℝ):ℂ)

theorem countUniformState_norm {n : ℕ} (hn : 0<n) : ‖countUniformState n‖=1 := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hc : ‖(((Real.sqrt (n:ℝ))⁻¹:ℝ):ℂ)‖^2=(n:ℝ)⁻¹ := by
    simp [Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt hnR.le]
  have he : ‖countUniformState n‖^2=1 := by
    rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
    change (∑ i : Fin n, ∑ b : Bool, ‖(if b then (0:ℂ) else (((Real.sqrt (n:ℝ))⁻¹:ℝ):ℂ))‖^2)=1
    simp [Fintype.sum_bool,hc,hnR.ne']
  nlinarith [norm_nonneg (countUniformState n)]

/-- Existence of a fixed state-preparation unitary; its choice never depends on x. -/
theorem countUniformUnitary_exists {n : ℕ} (anchor : Fin n) :
    ∃ H : EuclideanSpace ℂ (Fin n×Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n×Bool),
      H (ket (anchor,false))=countUniformState n := by
  have hn : 0<n := lt_of_le_of_lt (Nat.zero_le anchor.val) anchor.isLt
  exact exists_unitary_map_unit _ _ (norm_ket _) (countUniformState_norm hn)

def countAnswerProjection (n : ℕ) :
    EuclideanSpace ℂ (Fin n×Bool) →L[ℂ] EuclideanSpace ℂ (Fin n×Bool) :=
  predProj (fun p : Fin n×Bool => p.2)

def countConjugateProjection {n : ℕ}
    (H : EuclideanSpace ℂ (Fin n×Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n×Bool)) :
    EuclideanSpace ℂ (Fin n×Bool) →L[ℂ] EuclideanSpace ℂ (Fin n×Bool) :=
  H.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((countAnswerProjection n).comp H.toContinuousLinearEquiv.toContinuousLinearMap)

theorem countConjugateProjection_orthogonal {n : ℕ}
    (H : EuclideanSpace ℂ (Fin n×Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n×Bool)) :
    IsOrthogonalProj (countConjugateProjection H) := by
  have hP := isOrthogonalProj_predProj (fun p : Fin n×Bool => p.2)
  constructor
  · intro v
    change H.symm (countAnswerProjection n
      (H (H.symm (countAnswerProjection n (H v)))))=H.symm (countAnswerProjection n (H v))
    rw [H.apply_symm_apply]
    exact congrArg H.symm (hP.1 (H v))
  · intro u v
    change inner ℂ (H.symm (countAnswerProjection n (H u))) v=
      inner ℂ u (H.symm (countAnswerProjection n (H v)))
    calc
      _ = inner ℂ (countAnswerProjection n (H u)) (H v) := by
        rw [← H.inner_map_map (H.symm (countAnswerProjection n (H u))) v,
          H.apply_symm_apply]
      _ = inner ℂ (H u) (countAnswerProjection n (H v)) := hP.2 _ _
      _ = _ := by
        rw [← H.inner_map_map u (H.symm (countAnswerProjection n (H v))),
          H.apply_symm_apply]

theorem countBitUnitary_apply_explicit {n : ℕ} (x : Cube n)
    (ψ : EuclideanSpace ℂ (Fin n×Bool)) (p : Fin n×Bool) :
    (countBitUnitary x ψ).ofLp p=ψ.ofLp (p.1,xor p.2 (x p.1)) := rfl

/-- The measured squared norm is the actual fraction of one bits. -/
theorem countUniformState_mass {n : ℕ} (hn : 0<n) (x : Cube n) :
    ‖countAnswerProjection n (countBitUnitary x (countUniformState n))‖^2 =
      (∑ i : Fin n, if x i then (1:ℝ) else 0)/(n:ℝ) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hc : ‖(((Real.sqrt (n:ℝ))⁻¹:ℝ):ℂ)‖^2=(n:ℝ)⁻¹ := by
    simp [Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt hnR.le]
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  calc
    _ = ∑ i : Fin n, if x i then (n:ℝ)⁻¹ else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      cases hx : x i <;>
        simp [countAnswerProjection,predProj_apply,countBitUnitary_apply_explicit,
          countUniformState,Fintype.sum_bool,hx,hc]
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      cases hx : x i <;> simp [hx,one_div]

theorem aeCountingOracle_mass {n : ℕ} (anchor : Fin n)
    (H : EuclideanSpace ℂ (Fin n×Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n×Bool))
    (hH : H (ket (anchor,false))=countUniformState n) (x : Cube n) :
    ‖countConjugateProjection H (aeCountingOracle H x (ket (anchor,false)))‖^2 =
      (∑ i : Fin n, if x i then (1:ℝ) else 0)/(n:ℝ) := by
  change ‖H.symm (countAnswerProjection n
    (H (H.symm (countBitUnitary x (H (ket (anchor,false)))))))‖^2 = _
  rw [H.apply_symm_apply,H.symm.norm_map,hH]
  exact countUniformState_mass (lt_of_le_of_lt (Nat.zero_le anchor.val) anchor.isLt) x

#print axioms countUniformUnitary_exists
#print axioms countConjugateProjection_orthogonal
#print axioms countUniformState_mass
#print axioms aeCountingOracle_mass
end
end AiMath.Quantum
