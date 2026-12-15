module

public import Mathlib.Data.Int.NatAbs
public import Matrices.IntegerBasisDet
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace Matrices

open Matrix Module Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exceptional_smith (A : Matrix ι ι ℤ) (ha : A.det ≠ 0) :
    ∃ (X Y : Basis ι ℤ (ι → ℤ)) (d : ι → ℤ), (∀ i, d i ≠ 0) ∧
      ∀ i, A *ᵥ X i = d i • Y i := by
  let f := A.toLin'
  let e := LinearEquiv.ofInjective f (show Function.Injective f from
    mulVec_injective_of_det_ne_zero ha)
  have he : finrank ℤ (LinearMap.range f) = finrank ℤ (ι → ℤ) := e.finrank_eq.symm
  let b := Pi.basisFun ℤ ι
  refine ⟨(Submodule.smithNormalFormBotBasis b he).map e.symm,
    Submodule.smithNormalFormTopBasis b he, Submodule.smithNormalFormCoeffs b he,
    Submodule.smithNormalFormCoeffs_ne_zero b he, ?_⟩
  intro i
  rw [Basis.map_apply, ← Submodule.smithNormalFormBotBasis_def b he]
  exact congrArg Subtype.val (e.apply_symm_apply _)

variable {A : Matrix ι ι ℤ} {X Y : Basis ι ℤ (ι → ℤ)} {d : ι → ℤ}

lemma exceptional_smith_matrix (he : ∀ i, A *ᵥ X i = d i • Y i) :
    A * (Matrix.of fun i j => X j i) = (Matrix.of fun i j => Y j i) * diagonal d := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.of_apply, mul_comm]
  exact congrFun (he j) i

lemma exceptional_smith_det (he : ∀ i, A *ᵥ X i = d i • Y i) :
    A.det.natAbs = ∏ i, (d i).natAbs := by
  have hh := congrArg (fun M => (Matrix.det M).natAbs) (exceptional_smith_matrix he)
  simp only [det_mul, Int.natAbs_mul, det_diagonal] at hh
  have hu (b : Basis ι ℤ (ι → ℤ)) : (Matrix.of fun i j => b j i).det.natAbs = 1 := by
    rcases integer_basis_det b with h|h <;> simp [h]
  rw [hu, hu, mul_one, one_mul] at hh
  rw [hh]
  exact map_prod Int.natAbsHom _ _

lemma exceptional_smith_rank (he : ∀ i, A *ᵥ X i = d i • Y i)
    (F : Type*) [Field F] [DecidableEq F] :
    (A.map (Int.castRingHom F)).rank = Fintype.card {i // (d i : F) ≠ 0} := by
  let φ := Int.castRingHom F
  have hh := congrArg φ.mapMatrix (exceptional_smith_matrix he)
  rw [map_mul, map_mul] at hh
  have hu (b : Basis ι ℤ (ι → ℤ)) : IsUnit (φ.mapMatrix (Matrix.of fun i j => b j i)).det := by
    rw [← RingHom.map_det]
    exact (integer_basis_det_unit b).map φ
  have hz : φ.mapMatrix (diagonal d) = diagonal (fun i => (d i:F)) := by
    ext i j
    simp [diagonal_apply, φ]
  rw [hz] at hh
  have hr := congrArg Matrix.rank hh
  rw [rank_mul_eq_left_of_isUnit_det _ _ (hu X), rank_mul_eq_right_of_isUnit_det _ _ (hu Y),
    rank_diagonal] at hr
  exact hr
end Matrices
