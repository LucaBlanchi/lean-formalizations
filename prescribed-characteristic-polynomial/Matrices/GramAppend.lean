module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section


namespace Matrices
open Matrix Module Submodule

/-- Subtracting the section coordinates from the last row of the Gram matrix
leaves the squared length of the orthogonal projection in the last position. -/
theorem gram_append {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {P : Submodule ℝ E} [P.HasOrthogonalProjection]
    (b : Basis ι ℝ P) (x : E) :
    (gram ℝ (Sum.elim (fun i => (b i : E)) (fun _ : Unit => x))).det =
      (gram ℝ b).det * ‖Pᗮ.orthogonalProjectionOnto x‖ ^ 2 := by
  let A := gram ℝ b
  let B : Matrix ι Unit ℝ := Matrix.of fun i _ => inner ℝ (b i : E) x
  let C : Matrix Unit ι ℝ := Matrix.of fun _ i => inner ℝ x (b i : E)
  let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ => inner ℝ x x
  let p := P.orthogonalProjectionOnto x
  let c : Matrix Unit ι ℝ := Matrix.of fun _ i => b.repr p i
  have he : gram ℝ (Sum.elim (fun i => (b i : E)) (fun _ : Unit => x)) =
      fromBlocks A B C D := by
    ext (i|i) (j|j) <;> rfl
  have hC : c * A = C := by
    ext i j
    simp only [c, A, C, Matrix.mul_apply, Matrix.of_apply, gram_apply]
    simp_rw [← real_inner_smul_left, ← sum_inner]
    rw [b.sum_repr]
    exact P.inner_orthogonalProjectionOnto_eq_of_mem_right (b j) x
  have hD : (-(c * B) + D).det = ‖Pᗮ.orthogonalProjectionOnto x‖ ^ 2 := by
    rw [det_unique]
    simp only [c, B, D, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.of_apply]
    have hp : (∑ i, b.repr p i • (b i : E)) = (p : E) := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using congrArg P.subtype (b.sum_repr p)
    simp_rw [← real_inner_smul_left, ← sum_inner]
    rw [hp, neg_add_eq_sub, ← inner_sub_left]
    have hx : x - (p : E) = (Pᗮ.orthogonalProjectionOnto x : E) := by
      rw [P.orthogonalProjectionOnto_orthogonal]; rfl
    rw [hx, ← Pᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left, real_inner_self_eq_norm_sq]
  have hc : (fromBlocks (1 : Matrix ι ι ℝ) 0 (-c) (1 : Matrix Unit Unit ℝ)).det = 1 := by
    rw [det_fromBlocks_zero₁₂, det_one, det_one, one_mul]
  rw [he, ← one_mul (fromBlocks A B C D).det, ← hc, ← Matrix.det_mul, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.neg_mul, hC, neg_add_cancel]
  rw [det_fromBlocks_zero₂₁, hD]

end Matrices
