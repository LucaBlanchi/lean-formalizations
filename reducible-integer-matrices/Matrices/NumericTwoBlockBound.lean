module

public import Matrices.NumericReducedFrame
public import Matrices.TwoBlockSummedAverage
public import Matrices.MatrixQRIntegral

@[expose] public section


namespace Matrices
open Matrix MeasureTheory Real
open scoped ENNReal

variable {n k l : ℕ}

theorem unitUpper_reduced_frame {a : Fin n → ℝ} {u : UpperPair n → ℝ}
    (ha : ∀ i, 0 < a i) (hu : ∀ p, |u p| ≤ 1/2)
    (hg : ∀ i j : Fin n, j.val = i.val + 1 → sqrt 3 / 2 * a i ≤ a j) :
    ReducedFrame (numericV a (unitUpper u)) (numericW a) (unitUpper u) := by
  apply numeric_reduced_frame ha _ _ _ hg
  · intro i
    simp [unitUpper,qrEntry]
  · intro i j hij
    simp [unitUpper,qrEntry,hij.not_gt,hij.ne']
  · intro i j hij
    simpa [unitUpper,qrEntry,hij] using hu ⟨(i,j),hij⟩

theorem diagonal_unitUpper_abs_det {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (u : UpperPair n → ℝ) :
    |(diagonal a * unitUpper u).det| = ∏ i, a i := by
  have ht : (unitUpper u).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp [unitUpper,qrEntry,hij.not_gt,hij.ne']
  rw [det_mul,det_diagonal,det_of_isUpperTriangular ht]
  simp [unitUpper,qrEntry,abs_of_pos (Finset.prod_pos fun i _ => ha i)]

/-- Pointwise estimate in positive diagonal coordinates and unit upper entries.
The mixed density cancels before integrating any of these parameters. -/
theorem numeric_two_block_bound
    {a : Fin (k+1) → ℝ} {b : Fin (l+1) → ℝ}
    {u : UpperPair (k+1) → ℝ} {v : UpperPair (l+1) → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hu : ∀ p, |u p| ≤ 1/2) (hv : ∀ p, |v p| ≤ 1/2)
    (hga : ∀ i j : Fin (k+1), j.val = i.val + 1 → sqrt 3 / 2 * a i ≤ a j)
    (hgb : ∀ i j : Fin (l+1), j.val = i.val + 1 → sqrt 3 / 2 * b i ≤ b j)
    {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T) :
    let R := diagonal a * unitUpper u
    let S := diagonal b * unitUpper v
    ENNReal.ofReal (∏ i, ∏ j with i < j, a i / a j) *
      ENNReal.ofReal (∏ i, ∏ j with i < j, b i / b j) *
      ENNReal.ofReal ((∏ i, a i) ^ (l+1) / (∏ i, b i) ^ (k+1)) *
      (∫⁻ X in matrixCube (Fin (k+1)) (Fin (l+1)),
        twoBlockCount (c*T) (fromBlocks R (R * X) 0 S)
        ∂matrixVolume (Fin (k+1)) (Fin (l+1))) ≤
    ENNReal.ofReal (blockConstant (k+1) (2^k) c) * ENNReal.ofReal (blockConstant (l+1) (2^l) c) *
      ENNReal.ofReal c ^ ((k+1)*(l+1)) *
      ENNReal.ofReal T ^ ((k+1)^2+(l+1)^2+(k+1)*(l+1)) *
      ENNReal.ofReal (gapWeight T (gapCoordinates k (fun i => log (a i))).2) *
      ENNReal.ofReal (gapWeight T (gapCoordinates l (fun i => log (b i))).2) *
      matrixVolume (Fin (k+1)) (Fin (l+1)) {X | frob X ≤ 1} := by
  have h := two_block_weighted_average (unitUpper_reduced_frame ha hu hga)
    (unitUpper_reduced_frame hb hv hgb) hc hT
  simp only [frameR,frameJacobian,frameGapWeight,numericW_norm ha,numericW_norm hb] at h
  dsimp only
  rw [← diagonal_unitUpper_abs_det ha u, ← diagonal_unitUpper_abs_det hb v]
  exact h

end Matrices
