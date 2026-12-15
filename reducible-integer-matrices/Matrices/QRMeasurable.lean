module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section


/-! Measurable Gram–Schmidt coordinates for a rectangular family of columns. -/
namespace Matrices
open InnerProductSpace Submodule Finset
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def qrQ (v : Fin n → E) := gramSchmidtNormed ℝ v

def qrR (v : Fin n → E) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ⟪qrQ v i, v j⟫

section
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem measurable_gramSchmidt_col (j : Fin n) :
    Measurable (fun v : Fin n → E => gramSchmidt ℝ v j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    simp only [gramSchmidt_def ℝ _ j, starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq]
    refine (measurable_pi_apply j).sub (Finset.measurable_fun_sum _ fun i hi => ?_)
    have hm := ih i (mem_Iio.mp hi)
    exact ((hm.inner (measurable_pi_apply j)).div (hm.norm.pow_const 2)).smul hm

theorem measurable_qrQ : Measurable (qrQ (E := E) (n := n)) := by
  apply Measurable.of_eval
  intro i
  have hm := measurable_gramSchmidt_col (E := E) i
  simp only [qrQ, gramSchmidtNormed, RCLike.ofReal_real_eq_id, id_eq]
  exact hm.norm.inv.smul hm

theorem measurable_qrR : Measurable (qrR (E := E) (n := n)) := by
  apply Measurable.of_eval_matrix
  intro i j
  exact measurable_qrQ.eval.inner (measurable_pi_apply j)
end

variable (v : Fin n → E)

theorem qrQ_orthonormal (hv : LinearIndependent ℝ v) : Orthonormal ℝ (qrQ v) :=
  gramSchmidtNormed_orthonormal hv

theorem qrR_upper {i j : Fin n} (h : j < i) : qrR v i j = 0 := by
  simp [qrR, qrQ, gramSchmidtNormed, inner_smul_left, gramSchmidt_inv_triangular ℝ v h]

theorem qr_reconstruct (j : Fin n) :
    v j = ‖gramSchmidt ℝ v j‖ • qrQ v j + ∑ i ∈ Iio j, qrR v i j • qrQ v i := by
  have he : ‖gramSchmidt ℝ v j‖ • qrQ v j = gramSchmidt ℝ v j := by
    by_cases h : gramSchmidt ℝ v j = 0
    · simp [h]
    · simp [qrQ, gramSchmidtNormed, smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]
  rw [he]
  refine (gramSchmidt_def'' ℝ v j).trans ?_
  congr 1
  apply sum_congr rfl
  intro i _
  simp [qrR, qrQ, gramSchmidtNormed, real_inner_smul_left, smul_smul, div_eq_mul_inv, pow_two,
    mul_comm, mul_left_comm]

theorem qrR_diag (hv : LinearIndependent ℝ v) (j : Fin n) :
    qrR v j j = ‖gramSchmidt ℝ v j‖ := by
  change ⟪qrQ v j, v j⟫ = _
  conv_lhs => rhs; rw [qr_reconstruct v j]
  rw [inner_add_right, inner_smul_right, inner_sum, sum_eq_zero]
  · simp [(qrQ_orthonormal v hv).1 j]
  · intro i hi
    simp [inner_smul_right, orthonormal_iff_ite.mp (qrQ_orthonormal v hv), (mem_Iio.mp hi).ne']

theorem qrR_diag_pos (hv : LinearIndependent ℝ v) (j : Fin n) : 0 < qrR v j j := by
  rw [qrR_diag v hv]
  exact norm_pos_iff.mpr (gramSchmidt_ne_zero j hv)

end
end Matrices
