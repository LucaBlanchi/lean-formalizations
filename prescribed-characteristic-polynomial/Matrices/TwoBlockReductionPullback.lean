module

public import Matrices.TwoBlockReductionDomain
public import Matrices.UpperCoordinateSplit

@[expose] public section


/-! Pullback of the reduction domain to logarithmic and shear coordinates. -/
namespace Matrices
open Matrix
noncomputable section

variable {n k l : ℕ}

theorem logUnitUpper_diag (t : Fin n → ℝ) (u : UpperPair n → ℝ) (i : Fin n) :
    (diagonal (Real.exp ∘ t) * unitUpper u) i i = Real.exp (t i) := by
  simp [diagonal_mul, unitUpper, qrEntry]

theorem logUnitUpper_upper (t : Fin n → ℝ) (u : UpperPair n → ℝ) :
    (diagonal (Real.exp ∘ t) * unitUpper u).IsUpperTriangular := by
  intro i j h
  change j < i at h
  simp [diagonal_mul, unitUpper, qrEntry, not_lt.mpr h.le, h.ne']

theorem logUnitUpper_det (t : Fin n → ℝ) (u : UpperPair n → ℝ) :
    (diagonal (Real.exp ∘ t) * unitUpper u).det = Real.exp (∑ i, t i) := by
  rw [det_of_isUpperTriangular (logUnitUpper_upper t u), Real.exp_sum]
  simp only [logUnitUpper_diag]

theorem reducedBlockShape_log_iff (t : Fin n → ℝ) (u : UpperPair n → ℝ) :
    reducedBlockShape (diagonal (Real.exp ∘ t) * unitUpper u) ↔
      (∀ p, |u p| ≤ 1 / 2) ∧ (∀ i j : Fin n, i.val + 1 = j.val →
        Real.sqrt 3 / 2 * Real.exp (t i) ≤ Real.exp (t j)) := by
  have he (i j : Fin n) (h : i < j) :
      (diagonal (Real.exp ∘ t) * unitUpper u) i j / Real.exp (t i) = u ⟨(i,j),h⟩ := by
    simp [diagonal_mul, unitUpper, qrEntry, h, Real.exp_ne_zero]
  simp only [reducedBlockShape, logUnitUpper_diag]
  apply and_congr_left
  intro _
  constructor
  · rintro h ⟨⟨i,j⟩,hij⟩
    rw [← he i j hij]
    exact h i j hij
  · intro h i j hij
    rw [he i j hij]
    exact h _

variable (t : Fin (k+l) → ℝ) (x : UpperPair k → ℝ) (y : UpperPair l → ℝ)
  (X : Matrix (Fin k) (Fin l) ℝ)

theorem twoBlockR_join (Y : Matrix (Fin k) (Fin l) ℝ) :
    twoBlockR k l (diagonal (Real.exp ∘ t) * unitUpper (joinUpper (x,y,Y))) =
      diagonal (Real.exp ∘ (fun i : Fin k => t (i.castAdd l))) * unitUpper x := by
  ext i j
  simp only [twoBlockR, of_apply, diagonal_mul, Function.comp_apply]
  exact congrArg (fun z => Real.exp (t (i.castAdd l)) * z)
    (Matrix.ext_iff.mpr (unitUpper_joinUpper x y Y) (.inl i) (.inl j))

theorem twoBlockS_join (Y : Matrix (Fin k) (Fin l) ℝ) :
    twoBlockS k l (diagonal (Real.exp ∘ t) * unitUpper (joinUpper (x,y,Y))) =
      diagonal (Real.exp ∘ (fun j : Fin l => t (j.natAdd k))) * unitUpper y := by
  ext i j
  simp only [twoBlockS, of_apply, diagonal_mul, Function.comp_apply]
  exact congrArg (fun z => Real.exp (t (i.natAdd k)) * z)
    (Matrix.ext_iff.mpr (unitUpper_joinUpper x y Y) (.inr i) (.inr j))

theorem twoBlockY_join (Y : Matrix (Fin k) (Fin l) ℝ) :
    twoBlockY k l (diagonal (Real.exp ∘ t) * unitUpper (joinUpper (x,y,Y))) =
      diagonal (Real.exp ∘ (fun i : Fin k => t (i.castAdd l))) * Y := by
  ext i j
  simp only [twoBlockY, of_apply, diagonal_mul, Function.comp_apply]
  exact congrArg (fun z => Real.exp (t (i.castAdd l)) * z)
    (Matrix.ext_iff.mpr (unitUpper_joinUpper x y Y) (.inl i) (.inr j))

theorem twoBlockX_join :
    twoBlockX k l (diagonal (Real.exp ∘ t) * unitUpper (joinUpper (x,y,unitUpper x * X))) = X := by
  rw [twoBlockX, twoBlockR_join, twoBlockY_join, ← Matrix.mul_assoc _ (unitUpper x) X,
    nonsing_inv_mul_cancel_left]
  rw [logUnitUpper_det, isUnit_iff_ne_zero]
  exact Real.exp_ne_zero _

theorem twoBlockReductionDomain_pullback (L D : ℝ) :
    diagonal (Real.exp ∘ t) * unitUpper (joinUpper (x,y,unitUpper x * X)) ∈
      twoBlockReductionDomain k l L D ↔
      reducedBlockShape (diagonal (Real.exp ∘ (fun i : Fin k => t (i.castAdd l))) * unitUpper x) ∧
      reducedBlockShape (diagonal (Real.exp ∘ (fun j : Fin l => t (j.natAdd k))) * unitUpper y) ∧
      X ∈ matrixCube (Fin k) (Fin l) ∧ (∀ i, |t i| ≤ L) ∧ |∑ i, t i| ≤ D := by
  simp only [twoBlockReductionDomain, Set.mem_ofPred, logUnitUpper_upper, logUnitUpper_diag,
    Real.exp_pos, implies_true, true_and, twoBlockR_join, twoBlockS_join, twoBlockX_join,
    logUnitUpper_det, Real.log_exp]

end
end Matrices
