module

public import Matrices.FirstColumnsSpan
public import Matrices.UniformFrameLog
public import Matrices.ChangedAdaptedBasis
public import Matrices.TwoBlockQR
public import Matrices.TwoBlockReductionDomain
public import Matrices.TwoBlockSummedAverage

@[expose] public section


namespace Matrices
open Matrix Module Real
noncomputable section

variable {k l m : ℕ}

section Frame
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v w : Fin m → E} {u : Fin m → Fin m → ℝ} (h : ReducedFrame v w u)
include h

theorem ReducedFrame.frameR_upper : (frameR w u).IsUpperTriangular := by
  intro i j hij
  simp [frameR, diagonal_mul, h.lower i j hij]

theorem ReducedFrame.frameR_diag (i : Fin m) : frameR w u i i = ‖w i‖ := by
  simp [frameR, diagonal_mul, h.diag]

theorem ReducedFrame.frameR_pos (i : Fin m) : 0 < frameR w u i i := by
  rw [h.frameR_diag]
  exact norm_pos_iff.mpr (h.nz i)

theorem ReducedFrame.frameR_shape : reducedBlockShape (frameR w u) := by
  constructor
  · intro i j hij
    rw [h.frameR_diag]
    simpa [frameR, diagonal_mul, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr (h.nz i))]
      using h.upper i j hij
  · intro i j hij
    rw [h.frameR_diag,h.frameR_diag]
    exact h.gap i j hij.symm
end Frame

variable {Γ : Submodule ℤ (EuclideanSpace ℝ (Fin (k+l)))}
    {P : Submodule ℝ (EuclideanSpace ℝ (Fin (k+l)))}
    (b : AdaptedLatticeBasis Γ P k l)

def AdaptedLatticeBasis.finBasis : Basis (Fin (k+l)) ℤ Γ :=
  b.basis.reindex finSumFinEquiv

theorem AdaptedLatticeBasis.matrix_factorization
    (A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ)
    (hA : ∀ i j, (b.finBasis j : EuclideanSpace ℝ (Fin (k+l))) i = A i j) :
    ∃ Q : Matrix (Fin (k+l)) (Fin (k+l)) ℝ, Qᵀ * Q = 1 ∧
      A = Q * twoBlockFin (frameR b.w b.u) (frameR b.w b.u * b.X) (frameR b.w' b.u') := by
  let d := EuclideanSpace.basisFun (Fin (k+l)) ℝ
  let e := b.coords.reindex (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l))
  let cols := fun j => (b.finBasis j : EuclideanSpace ℝ (Fin (k+l)))
  have ht : e.toBasis.toMatrix cols =
      twoBlockFin (frameR b.w b.u) (frameR b.w b.u * b.X) (frameR b.w' b.u') := by
    unfold twoBlockFin frameR
    rw [← b.matrix]
    ext i j
    simp [e, cols, finBasis, Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  refine ⟨d.toBasis.toMatrix e.toBasis,
    (mem_orthogonalGroup_iff' _ ℝ).mp (d.toMatrix_orthonormalBasis_mem_orthogonal e), ?_⟩
  rw [← ht, Basis.toMatrix_mul_toMatrix]
  ext i j
  rw [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  exact (hA i j).symm

theorem AdaptedLatticeBasis.qrUpper_mem
    (A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ)
    (hA : ∀ i j, (b.finBasis j : EuclideanSpace ℝ (Fin (k+l))) i = A i j)
    {L D : ℝ} (hw : ∀ i, |log ‖b.w i‖| ≤ L) (hw' : ∀ i, |log ‖b.w' i‖| ≤ L)
    (hd : |log (|A.det|)| ≤ D) :
    qrUpper A ∈ twoBlockReductionDomain k l L D := by
  let R := frameR b.w b.u
  let S := frameR b.w' b.u'
  let H := twoBlockFin R (R*b.X) S
  obtain ⟨Q,hQ,h⟩ := b.matrix_factorization A hA
  have he : qrUpper A = H := by
    rw [h]
    exact qrUpper_orthogonal_twoBlock R _ S hQ b.reduced.frameR_upper b.reduced'.frameR_upper
      b.reduced.frameR_pos b.reduced'.frameR_pos
  have hr : twoBlockR k l H = R := by ext; simp [twoBlockR,H,twoBlockFin]
  have hs : twoBlockS k l H = S := by ext; simp [twoBlockS,H,twoBlockFin]
  have hy : twoBlockY k l H = R*b.X := by ext; simp [twoBlockY,H,twoBlockFin]
  rw [he]
  refine ⟨twoBlockFin_upper R _ S b.reduced.frameR_upper b.reduced'.frameR_upper,
    twoBlockFin_diag_pos R _ S b.reduced.frameR_pos b.reduced'.frameR_pos,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr]; exact b.reduced.frameR_shape
  · rw [hs]; exact b.reduced'.frameR_shape
  · have hu : IsUnit R.det := isUnit_iff_ne_zero.mpr b.reduced.frameR_det_pos.ne'
    rw [twoBlockX,hr,hy,nonsing_inv_mul_cancel_left _ _ hu]
    exact b.cube
  · intro i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    rcases j with j|j
    · simpa [H,twoBlockFin,R,b.reduced.frameR_diag] using hw j
    · simpa [H,twoBlockFin,S,b.reduced'.frameR_diag] using hw' j
  · have hq : |Q.det| = 1 := by
      have hh := congrArg Matrix.det hQ
      rw [det_mul, det_transpose, det_one, ← sq] at hh
      rcases sq_eq_one_iff.mp hh with h₁|h₁ <;> simp [h₁]
    change A = Q * H at h
    rw [h,det_mul,abs_mul,hq,one_mul,log_abs] at hd
    exact hd
open scoped Matrix.Norms.Elementwise
open Submodule

/-- Uniform two-block representatives in logarithmic reduction coordinates. -/
theorem adapted_qr_representative (k l : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ {T : ℝ}
      {G : Matrix (Fin ((k+1)+(l+1))) (Fin ((k+1)+(l+1))) ℝ}
      (W : Submodule ℚ (Fin ((k+1)+(l+1)) → ℚ)), finrank ℚ W = k+1 →
      2 ≤ T → rationalHeight W ≤ K*T^((k+1)*(l+1)) →
      IsUnit G → ‖G‖ < 2 → ‖G⁻¹‖ < 2 →
      ∃ γ : GL (Fin ((k+1)+(l+1))) ℤ,
        qrUpper (G * (integralGLMap _ γ).val) ∈
          twoBlockReductionDomain (k+1) (l+1) (B*log T) D ∧
        span ℚ (Set.range fun j : Fin (k+1) => fun i => (γ i (j.castAdd (l+1)) : ℚ)) = W := by
  let n := (k+1)+(l+1)
  let C := max 1 (2 * n : ℝ)
  have hC : 1 ≤ C := le_max_left _ _
  obtain ⟨B,hB,hlog⟩ := uniform_frame_log k l ((k+1)*(l+1)) hC hK
  refine ⟨B, n * log C, hB, mul_nonneg (Nat.cast_nonneg _) (log_nonneg hC), ?_⟩
  intro T G W hk hT hW hu h hi
  let e := matrixEuclideanEquiv hu
  obtain ⟨b⟩ := exists_changed_adapted_basis e W hk (show (k+1)+(l+1)-(k+1) = l+1 by omega)
  obtain ⟨γ,hγ⟩ := matrix_euclidean_basis_gl hu b.finBasis
  obtain ⟨he,hei⟩ := matrixEuclideanEquiv_norms hu h hi
  obtain ⟨hs,hp⟩ := hlog T W e hT hW (he.trans (le_max_right _ _)) (hei.trans (le_max_right _ _))
  refine ⟨γ,b.qrUpper_mem _ hγ ?_ ?_ (averaging_translate_log_det_bound hu h hi γ), ?_⟩
  · exact hs b.reduced b.independent (b.section_span.trans (changedSection_eq e W).symm)
  · exact hp b.reduced' b.independent' b.projected_span
  · refine first_columns_span hu W hk b.finBasis ?_ γ hγ
    intro j
    have hh : b.finBasis (j.castAdd (l+1)) = b.basis (.inl j) := by
      change b.finBasis ((finSumFinEquiv : Fin (k+1) ⊕ Fin (l+1) ≃ Fin ((k+1)+(l+1))) (.inl j)) = _
      simp [AdaptedLatticeBasis.finBasis]
    rw [hh, b.first]
    exact (b.v j).property

end
end Matrices
