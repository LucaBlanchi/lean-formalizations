module

public import Matrices.MatrixMeasure
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section


/-! A selected square minor is nonsingular almost everywhere.
Translate that minor along the scalar matrices and apply Fubini. -/
namespace Matrices
open Matrix MeasureTheory

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem ae_minor_det_ne_zero (e : κ ↪ ι) :
    ∀ᵐ A ∂matrixVolume ι κ, (A.submatrix e id).det ≠ 0 := by
  classical
  let T (t : ℝ) : Matrix ι κ ℝ := Matrix.of fun i j => if i = e j then t else 0
  have ht : Continuous T := by
    apply continuous_matrix
    intro i j
    by_cases h : i = e j <;> simp [T,h] <;> fun_prop
  have hs (t) : (T t).submatrix e id = scalar κ t := by
    ext i j
    simp [T, scalar_apply, diagonal_apply]
  let p := fun (A : Matrix ι κ ℝ) (t : ℝ) => ((A + T t).submatrix e id).det ≠ 0
  have hm : MeasurableSet {z : Matrix ι κ ℝ × ℝ | p z.1 z.2} := by
    exact (isOpen_ne_fun ((continuous_fst.add (ht.comp continuous_snd)).matrix_submatrix e id).matrix_det
      continuous_const).measurableSet
  have h (A : Matrix ι κ ℝ) : ∀ᵐ t : ℝ, p A t := by
    let B := -(A.submatrix e id)
    rw [ae_iff]
    refine measure_mono_null (t := (B.charpoly.roots.toFinset : Set ℝ)) ?_
      (Finset.measure_zero _ _)
    intro t ht
    have hz : ((A + T t).submatrix e id).det = 0 := not_ne_iff.mp ht
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (charpoly_monic B).ne_zero,
      Polynomial.IsRoot, eval_charpoly]
    change (A.submatrix e id + (T t).submatrix e id).det = 0 at hz
    rw [hs, add_comm] at hz
    simpa [B] using hz
  let _ : SigmaFinite (matrixVolume ι κ) := inferInstanceAs (SigmaFinite (volume : Measure (ι → κ → ℝ)))
  obtain ⟨t,ht'⟩ := ((Measure.ae_ae_comm (p := p) (μ := matrixVolume ι κ)
    (ν := volume) hm).mp (Filter.Eventually.of_forall h)).exists
  rw [ae_iff] at ht' ⊢
  rw [← measure_preimage_add_right (matrixVolume ι κ) (T t)]
  exact ht'

theorem matrix_singular_null (ι : Type*) [Fintype ι] [DecidableEq ι] :
    matrixVolume ι ι {A | A.det = 0} = 0 := by
  have h := ae_minor_det_ne_zero (Function.Embedding.refl ι)
  change ∀ᵐ A ∂matrixVolume ι ι, A.det ≠ 0 at h
  simpa [ae_iff] using h

omit [DecidableEq κ] in
theorem ae_linearIndependent_cols (h : Fintype.card κ ≤ Fintype.card ι) :
    ∀ᵐ A ∂matrixVolume ι κ, LinearIndependent ℝ A.col := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  filter_upwards [ae_minor_det_ne_zero e] with A ha
  exact LinearIndependent.of_comp (LinearMap.funLeft ℝ ℝ e) (linearIndependent_cols_of_det_ne_zero ha)

end Matrices
