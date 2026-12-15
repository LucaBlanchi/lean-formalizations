module

public import Matrices.FrameCovolume
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section


namespace Matrices
open Matrix Module Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Submodule ℝ E} {k l : ℕ}

theorem paired_orthonormal {a : Fin k → P} {b : Fin l → Pᗮ}
    (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b) :
    Orthonormal ℝ (Sum.elim (fun i => (a i : E)) (fun j => (b j : E))) := by
  constructor
  · rintro (i|j)
    · exact ha.1 i
    · exact hb.1 j
  · rintro (i|i) (j|j) h
    · exact ha.2 (fun he => h (congrArg Sum.inl he))
    · exact inner_right_of_mem_orthogonal (a i).property (b j).property
    · exact inner_left_of_mem_orthogonal (a j).property (b i).property
    · exact hb.2 (fun he => h (congrArg Sum.inr he))

variable [FiniteDimensional ℝ E]
    {v w : Fin k → P} {u : Fin k → Fin k → ℝ}
    {v' w' : Fin l → Pᗮ} {u' : Fin l → Fin l → ℝ}

/-- The two normalized frames give orthonormal coordinates in which the lifted
columns have the block matrix [R, Rt; 0, S]. -/
theorem adapted_triangular_form (h : ReducedFrame v w u) (h' : ReducedFrame v' w' u')
    (hk : finrank ℝ P = k) (hl : finrank ℝ Pᗮ = l)
    (z : Fin l → E) (t : Fin k → Fin l → ℝ)
    (hp : ∀ j, P.orthogonalProjectionOnto (z j) = ∑ i, t i j • v i)
    (hq : ∀ j, Pᗮ.orthogonalProjectionOnto (z j) = v' j) :
    ∃ b : OrthonormalBasis (Fin k ⊕ Fin l) ℝ E,
      b.toBasis.toMatrix (Sum.elim (fun i => (v i : E)) z) =
        fromBlocks (diagonal (fun i => ‖w i‖) * Matrix.of u)
          ((diagonal (fun i => ‖w i‖) * Matrix.of u) * Matrix.of t)
          0 (diagonal (fun i => ‖w' i‖) * Matrix.of u') := by
  let a := fun i => ‖w i‖⁻¹ • w i
  let a' := fun i => ‖w' i‖⁻¹ • w' i
  have ho := paired_orthonormal (a := a) (b := a') h.orthonormal_columns h'.orthonormal_columns
  have hd : Fintype.card (Fin k ⊕ Fin l) = finrank ℝ E := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← hk, ← hl,
      finrank_add_finrank_orthogonal]
  let b := OrthonormalBasis.mk ho (ho.linearIndependent.span_eq_top_of_card_eq_finrank' hd).ge
  have h₁ (i) : b (Sum.inl i) = (a i : E) := by simp [b]
  have h₂ (i) : b (Sum.inr i) = (a' i : E) := by simp [b]
  refine ⟨b,?_⟩
  ext i j
  rw [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  cases i <;> cases j
  · rw [h₁, Sum.elim_inl, fromBlocks_apply₁₁, diagonal_mul, Matrix.of_apply, mul_comm]
    exact h.normalized_entry _ _
  · rw [h₁, Sum.elim_inr, ← P.inner_orthogonalProjectionOnto_eq_of_mem_left, hp,
      inner_sum, fromBlocks_apply₁₂, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro m _
    rw [real_inner_smul_right, diagonal_mul, Matrix.of_apply, Matrix.of_apply]
    unfold a
    rw [h.normalized_entry, mul_comm, mul_comm (u _ _)]
  · rw [h₂, Sum.elim_inl, fromBlocks_apply₂₁, Matrix.zero_apply]
    exact inner_left_of_mem_orthogonal (v _).property (a' _).property
  · rw [h₂, Sum.elim_inr, ← Pᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left, hq,
      fromBlocks_apply₂₂, diagonal_mul, Matrix.of_apply, mul_comm]
    exact h'.normalized_entry _ _

end Matrices
