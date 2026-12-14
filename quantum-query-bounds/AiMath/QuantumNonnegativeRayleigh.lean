module

public import AiMath.QuantumMatrixSpectralBounds

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder RealInnerProductSpace
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The largest eigenvalue of a symmetric entrywise nonnegative matrix is
attained by a nonnegative real unit vector. No Perron hypothesis is assumed. -/
theorem nonnegative_rayleigh_maximum (K : Matrix ι ι ℝ) (hK : K.IsHermitian)
    (hentry : ∀i j,0≤K i j) :
    ∃ (r : ℝ) (u : ι → ℝ),
      r∈spectrum ℝ K ∧ (∀x∈spectrum ℝ K,x≤r) ∧
      (∀i,0≤u i) ∧ (∑i,(u i)^2)=1 ∧ u ⬝ᵥ (K *ᵥ u)=r ∧
      ∀v : ι → ℝ,(∑i,(v i)^2)=1 → v ⬝ᵥ (K *ᵥ v)≤r := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image hK.eigenvalues Finset.univ_nonempty
  let r := hK.eigenvalues j
  have hr : ∀x∈spectrum ℝ K,x≤r := by
    intro x hx
    obtain ⟨i,rfl⟩ := hK.spectrum_real_eq_range_eigenvalues ▸ hx
    exact hj i (Finset.mem_univ _)
  have hPSD : (r • (1 : Matrix ι ι ℝ)-K).PosSemidef := by
    have hc : 0≤cfc (fun x : ℝ => r-x) K := by
      apply cfc_nonneg
      intro x hx
      exact sub_nonneg.mpr (hr x hx)
    have he : cfc (fun x : ℝ => r-x) K=r • (1 : Matrix ι ι ℝ)-K := by
      rw [cfc_sub (fun _ : ℝ => r) (fun x : ℝ => x) K (by fun_prop) (by fun_prop),
        cfc_const r K hK.isSelfAdjoint,cfc_id' ℝ K hK.isSelfAdjoint]
      simp [Algebra.algebraMap_eq_smul_one]
    rw [he] at hc
    exact Matrix.nonneg_iff_posSemidef.mp hc
  have hupper (v : ι → ℝ) (hv : (∑i,(v i)^2)=1) : v ⬝ᵥ (K *ᵥ v)≤r := by
    have h := hPSD.dotProduct_mulVec_nonneg v
    simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul] at h
    have he : v ⬝ᵥ v=1 := by simpa [dotProduct,pow_two] using hv
    rw [he,smul_eq_mul,mul_one] at h
    linarith
  let w : ι → ℝ := hK.eigenvectorBasis j
  have hw : (∑i,(w i)^2)=1 := by
    have hn := hK.eigenvectorBasis.orthonormal.1 j
    have hn2 : ‖hK.eigenvectorBasis j‖^2=1 := by rw [hn]; norm_num
    exact (EuclideanSpace.real_norm_sq_eq (hK.eigenvectorBasis j)).symm.trans hn2
  have hwe : w ⬝ᵥ (K *ᵥ w)=r := by
    rw [hK.mulVec_eigenvectorBasis]
    simp only [dotProduct_smul,smul_eq_mul]
    have he : w ⬝ᵥ w=1 := by simpa [dotProduct,pow_two] using hw
    rw [he,mul_one]
  let u : ι → ℝ := fun i => |w i|
  have hu : (∑i,(u i)^2)=1 := by simpa [u,sq_abs] using hw
  have hquad : w ⬝ᵥ (K *ᵥ w)≤u ⬝ᵥ (K *ᵥ u) := by
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro k _
    have h := mul_le_mul_of_nonneg_left (le_abs_self (w i*w k)) (hentry i k)
    simpa [u,abs_mul,mul_assoc,mul_left_comm,mul_comm] using h
  refine ⟨r,u,hK.eigenvalues_mem_spectrum_real j,hr,fun i => abs_nonneg _,hu,?_,hupper⟩
  exact le_antisymm (hupper u hu) (hwe ▸ hquad)

#print axioms nonnegative_rayleigh_maximum
end AiMath.Quantum
