module

public import Matrices.PrimaryTwoBlockAverage
public import Matrices.FixedDiagonalTsum
public import Matrices.NumericTwoBlockBound

@[expose] public section


namespace Matrices
open Matrix MeasureTheory Real
open scoped ENNReal

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k l : ℕ}


private theorem cancel_primary_cross {a b x u v s z : ℝ≥0∞} {j : ℝ}
    (ha : a*x ≤ u) (hj : 0 < j) (hs : b*s ≤ x*v*(ENNReal.ofReal j⁻¹*z)) :
    a*b*ENNReal.ofReal j*s ≤ u*v*z := by
  have h : ENNReal.ofReal j * ENNReal.ofReal j⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hj.le, mul_inv_cancel₀ hj.ne', ENNReal.ofReal_one]
  calc
    _ = a * ENNReal.ofReal j * (b*s) := by ac_rfl
    _ ≤ a * ENNReal.ofReal j * (x*v*(ENNReal.ofReal j⁻¹*z)) := by gcongr
    _ = (a*x)*v*(ENNReal.ofReal j*ENNReal.ofReal j⁻¹)*z := by ac_rfl
    _ ≤ _ := by rw [h,mul_one]; gcongr

private theorem primary_blockConstant_nonneg (d : ℕ) (c : ℝ) : 0 ≤ blockConstant (d+1) (2^d) c := by
  have hD : 0 ≤ entryFactor (d+1) (2^d) c := zero_le_one.trans (le_max_left _ _)
  unfold blockConstant
  dsimp only
  exact mul_nonneg (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)) (by positivity)

private theorem primary_fixedBlockConstant_nonneg (d : ℕ) (c : ℝ) : 0 ≤ fixedBlockConstant (d+1) (2^d) c := by
  have hD : 0 ≤ entryFactor (d+1) (2^d) c := zero_le_one.trans (le_max_left _ _)
  unfold fixedBlockConstant
  dsimp only
  exact mul_nonneg (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)) (by positivity)

theorem primary_weighted_average (m : ℕ)
    {v w : Fin (k+1) → E} {u : Fin (k+1) → Fin (k+1) → ℝ}
    {v' w' : Fin (l+1) → F} {u' : Fin (l+1) → Fin (l+1) → ℝ}
    (h : ReducedFrame v w u) (h' : ReducedFrame v' w' u')
    {c T : ℝ} (hc : 1 ≤ c) (hT : 1 ≤ T) :
    let A := frameR w u
    let D := frameR w' u'
    ENNReal.ofReal (frameJacobian w) * ENNReal.ofReal (frameJacobian w') *
      ENNReal.ofReal (|A.det| ^ (l+1) / |D.det| ^ (k+1)) *
      (∫⁻ X in matrixCube (Fin (k+1)) (Fin (l+1)),
        primaryBlockCount m (c*T) (fromBlocks A (A * X) 0 D)
        ∂matrixVolume (Fin (k+1)) (Fin (l+1))) ≤
    ENNReal.ofReal (blockConstant (k+1) (2^k) c) * ENNReal.ofReal (fixedBlockConstant (l+1) (2^l) c) *
      ENNReal.ofReal c ^ ((k+1)*(l+1)+(k+1)*((k+1)-1)/2) *
      ENNReal.ofReal T ^ ((k+1)^2+((l+1)^2-(l+1))+((k+1)*(l+1)+(k+1)*((k+1)-1)/2)) *
      ENNReal.ofReal (frameGapWeight T w) * ENNReal.ofReal (frameGapWeight T w') *
      primaryFiberConstant (k+1) (l+1) := by
  dsimp only
  have ht := zero_lt_one.trans_le hT
  have hA := h.frameR_det_pos
  have hD := h'.frameR_det_pos
  have hc0 := zero_le_one.trans hc
  have hs := primary_block_summed_average m hA.ne' hD.ne' (one_le_mul_of_one_le_of_one_le hc hT)
    (h'.fixed_diagonal_tsum hc0 hT)
  simp only [Fintype.card_fin] at hs
  have hj := div_pos (pow_pos (abs_pos.mpr hA.ne') (l+1)) (pow_pos (abs_pos.mpr hD.ne') (k+1))
  refine (cancel_primary_cross (h.diagonal_tsum hc0 hT) hj hs).trans_eq ?_
  have h₁ := primary_blockConstant_nonneg k c
  have h₂ := primary_fixedBlockConstant_nonneg l c
  rw [ENNReal.ofReal_mul (mul_nonneg h₁ (pow_nonneg ht.le _)), ENNReal.ofReal_mul h₁,
    ENNReal.ofReal_mul (mul_nonneg h₂ (pow_nonneg ht.le _)), ENNReal.ofReal_mul h₂,
    ENNReal.ofReal_mul hc0, ENNReal.ofReal_pow ht.le, ENNReal.ofReal_pow ht.le,
    mul_pow,pow_add (ENNReal.ofReal T) ((k+1)^2+((l+1)^2-(l+1))),pow_add (ENNReal.ofReal T) ((k+1)^2)]
  unfold frameGapWeight gapWeight
  ac_rfl

theorem numeric_primary_bound (m : ℕ)
    {a : Fin (k+1) → ℝ} {b : Fin (l+1) → ℝ}
    {u : UpperPair (k+1) → ℝ} {v : UpperPair (l+1) → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hu : ∀ p, |u p| ≤ 1/2) (hv : ∀ p, |v p| ≤ 1/2)
    (hga : ∀ i j : Fin (k+1), j.val = i.val + 1 → sqrt 3 / 2 * a i ≤ a j)
    (hgb : ∀ i j : Fin (l+1), j.val = i.val + 1 → sqrt 3 / 2 * b i ≤ b j)
    {c T : ℝ} (hc : 1 ≤ c) (hT : 1 ≤ T) :
    let R := diagonal a * unitUpper u
    let S := diagonal b * unitUpper v
    ENNReal.ofReal (∏ i, ∏ j with i < j, a i / a j) *
      ENNReal.ofReal (∏ i, ∏ j with i < j, b i / b j) *
      ENNReal.ofReal ((∏ i, a i) ^ (l+1) / (∏ i, b i) ^ (k+1)) *
      (∫⁻ X in matrixCube (Fin (k+1)) (Fin (l+1)),
        primaryBlockCount m (c*T) (fromBlocks R (R * X) 0 S)
        ∂matrixVolume (Fin (k+1)) (Fin (l+1))) ≤
    ENNReal.ofReal (blockConstant (k+1) (2^k) c) * ENNReal.ofReal (fixedBlockConstant (l+1) (2^l) c) *
      ENNReal.ofReal c ^ ((k+1)*(l+1)+(k+1)*((k+1)-1)/2) *
      ENNReal.ofReal T ^ ((k+1)^2+((l+1)^2-(l+1))+((k+1)*(l+1)+(k+1)*((k+1)-1)/2)) *
      ENNReal.ofReal (gapWeight T (gapCoordinates k (fun i => log (a i))).2) *
      ENNReal.ofReal (gapWeight T (gapCoordinates l (fun i => log (b i))).2) *
      primaryFiberConstant (k+1) (l+1) := by
  have h := primary_weighted_average m (unitUpper_reduced_frame ha hu hga)
    (unitUpper_reduced_frame hb hv hgb) hc hT
  simp only [frameR,frameJacobian,frameGapWeight,numericW_norm ha,numericW_norm hb] at h
  dsimp only
  rw [← diagonal_unitUpper_abs_det ha u, ← diagonal_unitUpper_abs_det hb v]
  exact h

end Matrices
