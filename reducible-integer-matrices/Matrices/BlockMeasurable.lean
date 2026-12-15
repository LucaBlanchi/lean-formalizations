module

public import Matrices.BlockTriangular
public import Matrices.SeparationDependence
public import Matrices.MatrixKernel

@[expose] public section


namespace Matrices

variable {r : ℕ} {m : Fin r → ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_flattenBlock :
    Measurable (flattenBlock (m := m) (K := ℝ)) := by
  apply Measurable.of_eval_matrix
  intro i j
  change Measurable (fun U : BlockMat m ℝ => U i.1 j.1 i.2 j.2)
  exact measurable_id.eval.eval.eval_matrix

theorem measurable_unpackBlock :
    Measurable (unpackBlock (m := m) (K := ℝ)) := by
  refine .of_eval fun i => .of_eval fun j => .of_eval_matrix _ fun a b => ?_
  change Measurable (fun A : Matrix (BlockIndex m) (BlockIndex m) ℝ => A ⟨i,a⟩ ⟨j,b⟩)
  exact Matrix.measurable_apply

/-- The adjugate formula also handles singular matrices. -/
theorem measurable_matrix_inverse {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (fun A : Matrix ι ι ℝ => A⁻¹) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact continuous_id.matrix_det.measurable.inv.mul
    (continuous_id.matrix_adjugate.measurable.eval_matrix)

variable {U M N : Ω → BlockMat m ℝ}

theorem measurable_block_iff :
    Measurable U ↔ ∀ i j a b, Measurable (fun x => U x i j a b) :=
  ⟨fun h _ _ _ _ => h.eval.eval.eval_matrix,
    fun h => .of_eval fun i => .of_eval fun j => .of_eval_matrix _ (h i j)⟩

theorem measurable_blockInverse (hU : Measurable U) :
    Measurable (fun x => unpackBlock ((flattenBlock (U x))⁻¹)) :=
  measurable_unpackBlock.comp (measurable_matrix_inverse.comp (measurable_flattenBlock.comp hU))

theorem measurable_blockMul (hU : Measurable U) (hM : Measurable M) :
    Measurable (fun x => blockMul (U x) (M x)) := by
  have he (x : Ω) : blockMul (U x) (M x) =
      unpackBlock (flattenBlock (U x) * flattenBlock (M x)) := by
    rw [← flattenBlock_mul]; rfl
  simp only [he]
  exact measurable_unpackBlock.comp (measurable_rect_mul
    (measurable_flattenBlock.comp hU) (measurable_flattenBlock.comp hM))

theorem measurable_blockConjugation (hU : Measurable U) (hM : Measurable M) :
    Measurable (fun x => blockMul (blockMul (U x) (M x))
      (unpackBlock ((flattenBlock (U x))⁻¹))) :=
  measurable_blockMul (measurable_blockMul hU hM) (measurable_blockInverse hU)

theorem measurable_blockShift (hU : Measurable U) (hM : Measurable M) (hN : Measurable N)
    (i j : Fin r) : Measurable (fun x => blockShift (U x) (M x) (N x) i j) := by
  apply Measurable.of_eval_matrix
  intro a b
  simp only [blockShift, Matrix.sum_apply, Matrix.sub_apply]
  apply Finset.measurable_fun_sum
  intro k _
  exact (measurable_rect_mul hU.eval.eval hM.eval.eval).eval_matrix.sub
    (measurable_rect_mul hN.eval.eval hU.eval.eval).eval_matrix

end Matrices
