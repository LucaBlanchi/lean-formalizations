module

public import Matrices.TwoBlockTriangular
public import Matrices.BlockMeasurable
public import Matrices.MatrixCube
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section


/-! A two-block reduction domain in triangular coordinates. -/
namespace Matrices
open Matrix
noncomputable section

variable (k l : ℕ)

def twoBlockR (A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ) :=
  Matrix.of fun i j : Fin k => A (i.castAdd l) (j.castAdd l)

def twoBlockS (A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ) :=
  Matrix.of fun i j : Fin l => A (i.natAdd k) (j.natAdd k)

def twoBlockY (A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ) :=
  Matrix.of fun (i : Fin k) (j : Fin l) => A (i.castAdd l) (j.natAdd k)

def twoBlockX (A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ) :=
  (twoBlockR k l A)⁻¹ * twoBlockY k l A

theorem measurable_twoBlockR : Measurable (twoBlockR k l) :=
  .of_eval_matrix _ fun _ _ => Matrix.measurable_apply

theorem measurable_twoBlockS : Measurable (twoBlockS k l) :=
  .of_eval_matrix _ fun _ _ => Matrix.measurable_apply

theorem measurable_twoBlockY : Measurable (twoBlockY k l) :=
  .of_eval_matrix _ fun _ _ => Matrix.measurable_apply

theorem measurable_twoBlockX : Measurable (twoBlockX k l) :=
  measurable_rect_mul (measurable_matrix_inverse.comp (measurable_twoBlockR k l))
    (measurable_twoBlockY k l)

def reducedBlockShape {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, i < j → |R i j / R i i| ≤ 1 / 2) ∧
  (∀ i j, i.val + 1 = j.val → Real.sqrt 3 / 2 * R i i ≤ R j j)

def twoBlockReductionDomain (L D : ℝ) : Set (Matrix (Fin (k+l)) (Fin (k+l)) ℝ) :=
  {A | A.IsUpperTriangular ∧ (∀ i, 0 < A i i) ∧
    reducedBlockShape (twoBlockR k l A) ∧ reducedBlockShape (twoBlockS k l A) ∧
    twoBlockX k l A ∈ matrixCube (Fin k) (Fin l) ∧
    (∀ i, |Real.log (A i i)| ≤ L) ∧ |Real.log A.det| ≤ D}

private theorem meas_all {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {p : Ω → ι → Prop} (h : ∀ i, MeasurableSet {x | p x i}) :
    MeasurableSet {x | ∀ i, p x i} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter h

private theorem meas_imp {Ω : Type*} [MeasurableSpace Ω] {P : Prop} {p : Ω → Prop}
    (h : MeasurableSet {x | p x}) : MeasurableSet {x | P → p x} := by
  by_cases hP : P
  · simpa only [hP, true_implies] using h
  · simp [hP]

theorem reducedBlockShape_measurable {n : ℕ} :
    MeasurableSet {R : Matrix (Fin n) (Fin n) ℝ | reducedBlockShape R} := by
  unfold reducedBlockShape
  rw [Set.ofPred_and]
  apply MeasurableSet.inter
  · refine meas_all fun i => meas_all fun j => meas_imp ?_
    exact measurableSet_le (continuous_abs.measurable.comp (Matrix.measurable_apply.div Matrix.measurable_apply))
      measurable_const
  · refine meas_all fun i => meas_all fun j => meas_imp ?_
    exact measurableSet_le (measurable_const.mul Matrix.measurable_apply) Matrix.measurable_apply

theorem twoBlockReductionDomain_measurable (L D : ℝ) :
    MeasurableSet (twoBlockReductionDomain k l L D) := by
  unfold twoBlockReductionDomain
  simp only [Set.ofPred_and]
  refine MeasurableSet.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ ?_)))))
  · change MeasurableSet {A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ | ∀ i j, j < i → A i j = 0}
    refine meas_all fun i => meas_all fun j => meas_imp ?_
    exact measurableSet_eq_fun Matrix.measurable_apply measurable_const
  · exact meas_all fun i => measurableSet_lt measurable_const Matrix.measurable_apply
  · exact (measurable_twoBlockR k l) reducedBlockShape_measurable
  · exact (measurable_twoBlockS k l) reducedBlockShape_measurable
  · exact (measurable_twoBlockX k l) (matrixCube_measurable _ _)
  · exact meas_all fun i => measurableSet_le (continuous_abs.measurable.comp Matrix.measurable_apply.log) measurable_const
  · exact measurableSet_le (continuous_abs.measurable.comp continuous_id.matrix_det.measurable.log) measurable_const

variable {k l} {A : Matrix (Fin (k+l)) (Fin (k+l)) ℝ} {L D : ℝ}

theorem twoBlockR_upper (h : A.IsUpperTriangular) : (twoBlockR k l A).IsUpperTriangular := by
  intro i j hji
  exact h (i := i.castAdd l) (j := j.castAdd l) hji

theorem twoBlockS_upper (h : A.IsUpperTriangular) : (twoBlockS k l A).IsUpperTriangular := by
  intro i j hji
  apply h (i := i.natAdd k) (j := j.natAdd k)
  change k + j.val < k + i.val
  exact Nat.add_lt_add_left hji k

theorem twoBlockReductionDomain_reconstruct (h : A ∈ twoBlockReductionDomain k l L D) :
    A = twoBlockFin (twoBlockR k l A) (twoBlockR k l A * twoBlockX k l A) (twoBlockS k l A) := by
  have hd : IsUnit (twoBlockR k l A).det := by
    rw [isUnit_iff_ne_zero, det_of_isUpperTriangular (twoBlockR_upper h.1)]
    exact (Finset.prod_pos fun i _ => h.2.1 (i.castAdd l)).ne'
  rw [twoBlockX, Matrix.mul_nonsing_inv_cancel_left _ _ hd]
  ext i j
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨b,rfl⟩ := finSumFinEquiv.surjective j
  rcases a with a | a <;> rcases b with b | b <;>
    simp [twoBlockFin, twoBlockR, twoBlockS, twoBlockY]
  apply h.1
  change b.val < k + a.val
  omega

end
end Matrices
