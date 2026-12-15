module

public import Matrices.PrimaryBlockAverage
public import Matrices.TwoBlockSummedAverage

@[expose] public section


namespace Matrices
open Matrix MeasureTheory
open scoped ENNReal Classical
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def primaryUpper (m : ℕ) (B : Matrix ι ι ℤ) (C : Matrix κ κ ℤ) : Set (Matrix ι κ ℤ) :=
  {Z | minpoly ℚ (fromBlocks (B.map (Int.castRingHom ℚ)) (Z.map (Int.castRingHom ℚ))
    0 (C.map (Int.castRingHom ℚ))) = (B.map (Int.castRingHom ℚ)).charpoly ^ (m+2)}

def primaryBlockTerm (m : ℕ) (L : ℝ) (B : Matrix ι ι ℤ) (C : Matrix κ κ ℤ)
    (H : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : ℝ≥0∞ :=
  if Irreducible (B.map (Int.castRingHom ℚ)).charpoly ∧
     (C.map (Int.castRingHom ℚ)).charpoly = (B.map (Int.castRingHom ℚ)).charpoly ^ (m+1)
  then conjugateCount (fun Z : primaryUpper m B C =>
    fromBlocks (B.map Int.cast) (Z.val.map Int.cast) 0 (C.map Int.cast)) L H
  else 0

def primaryBlockCount (m : ℕ) (L : ℝ) (H : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : ℝ≥0∞ :=
  ∑' B : Matrix ι ι ℤ, ∑' C : Matrix κ κ ℤ, primaryBlockTerm m L B C H

theorem measurable_primaryBlockTerm (m : ℕ) (L : ℝ) (B : Matrix ι ι ℤ) (C : Matrix κ κ ℤ) :
    Measurable (primaryBlockTerm m L B C) := by
  have : Countable (Matrix ι κ ℤ) := inferInstanceAs (Countable (ι → κ → ℤ))
  unfold primaryBlockTerm
  split_ifs
  · exact measurable_conjugateCount _ _
  · exact measurable_const

theorem measurable_primaryBlockCount (m : ℕ) (L : ℝ) :
    Measurable (primaryBlockCount (ι := ι) (κ := κ) m L) := by
  have : Countable (Matrix ι ι ℤ) := inferInstanceAs (Countable (ι → ι → ℤ))
  have : Countable (Matrix κ κ ℤ) := inferInstanceAs (Countable (κ → κ → ℤ))
  exact Measurable.tsum fun B => Measurable.tsum fun C => measurable_primaryBlockTerm m L B C

theorem primaryBlockCount_left_orthogonal (m : ℕ) (L : ℝ)
    (H : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) {U : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hU : Uᵀ * U = 1) : primaryBlockCount m L (U * H) = primaryBlockCount m L H := by
  apply tsum_congr
  intro B
  apply tsum_congr
  intro C
  unfold primaryBlockTerm
  split_ifs
  · exact conjugateCount_left_orthogonal _ _ _ hU
  · rfl

variable {R : Matrix ι ι ℝ} {S : Matrix κ κ ℝ} {L : ℝ}

theorem primary_block_term_average (m : ℕ) (B : Matrix ι ι ℤ) (C : Matrix κ κ ℤ)
    (hR : R.det ≠ 0) (hS : S.det ≠ 0) (hL : 1 ≤ L) :
    (∫⁻ X in matrixCube ι κ, primaryBlockTerm m L B C (fromBlocks R (R * X) 0 S)
      ∂matrixVolume ι κ) ≤
    frobIndicator L (R * B.map Int.cast * R⁻¹) *
    ({D : Matrix κ κ ℤ | (D.map (Int.castRingHom ℚ)).charpoly =
      (B.map (Int.castRingHom ℚ)).charpoly ^ (m+1)}.indicator
      (fun D => frobIndicator L (S * D.map Int.cast * S⁻¹)) C) *
    (ENNReal.ofReal ((|R.det| ^ Fintype.card κ / |S.det| ^ Fintype.card ι)⁻¹) *
      (primaryFiberConstant (Fintype.card ι) (Fintype.card κ) *
        ENNReal.ofReal L ^ (Fintype.card ι * Fintype.card κ +
          Fintype.card ι * (Fintype.card ι - 1)/2))) := by
  unfold primaryBlockTerm
  split_ifs with h
  swap
  · simp
  rw [Set.indicator_of_mem (show C ∈ _ from h.2)]
  have he (X : Matrix ι κ ℝ) (Z : primaryUpper m B C) :
      fromBlocks R (R * X) 0 S * fromBlocks (B.map Int.cast) (Z.val.map Int.cast) 0 (C.map Int.cast) *
        (fromBlocks R (R * X) 0 S)⁻¹ = fromBlocks (R * B.map Int.cast * R⁻¹)
        (R * (Z.val.map Int.cast + sylvester (B.map Int.cast) (C.map Int.cast) X) * S⁻¹)
        0 (S * C.map Int.cast * S⁻¹) := by
    rw [Matrix.inv_eq_right_inv (flag_right_inverse (R.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hR))
      (S.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hS)) X), flag_conjugation, add_sub_assoc]
    rfl
  by_cases hh : frob (R * B.map Int.cast * R⁻¹) ≤ L ∧ frob (S * C.map Int.cast * S⁻¹) ≤ L
  · have hon {α : Type} [Fintype α] {Y : Matrix α α ℝ} (hy : frob Y ≤ L) :
        frobIndicator L Y = 1 := by simp [Set.indicator,frobIndicator,hy]
    rw [hon hh.1,hon hh.2,one_mul,one_mul]
    have hsi : IsUnit S⁻¹.det := by
      rw [det_nonsing_inv, Ring.inverse_eq_inv, isUnit_iff_ne_zero]
      exact inv_ne_zero hS
    have hc {α : Type} (D : Matrix α α ℤ) :
        realMatrixCast (D.map (Int.castRingHom ℚ)) = D.map Int.cast := by
      ext; simp [realMatrixCast]
    have hi {α : Type} (D : Matrix α α ℤ) :
        realMatrixCast (D.map (Int.castRingHom ℚ)) ∈ integralBlock α α := by
      rw [hc]
      exact (integralBlockEquiv α α D).property
    have ha := primary_block_average h.1 rfl h.2 (hi B) (hi C)
      (isUnit_iff_ne_zero.mpr hR) hsi hL (by rw [hc]; exact hh.1) (primaryUpper m B C)
      (fun _ hz => hz)
    rw [det_nonsing_inv, Ring.inverse_eq_inv, abs_inv, inv_pow, ← div_eq_mul_inv, hc, hc] at ha
    refine le_trans ?_ ha
    apply lintegral_mono
    intro X
    dsimp only
    rw [← tsum_subtype (primaryUpper m B C) (fun Z => frobIndicator L
      (R * (Z.map Int.cast + sylvester (B.map Int.cast) (C.map Int.cast) X) * S⁻¹))]
    unfold conjugateCount
    apply ENNReal.tsum_le_tsum
    intro Z
    rw [he]
    let Y := R * (Z.val.map Int.cast + sylvester (B.map Int.cast) (C.map Int.cast) X) * S⁻¹
    by_cases hY : frob Y ≤ L
    · have hY' : frobIndicator L Y = 1 := by simp [Set.indicator,frobIndicator,hY]
      change _ ≤ frobIndicator L Y
      rw [hY']
      exact Set.indicator_le_self _ _ _
    · apply le_trans (le_of_eq (Set.indicator_of_notMem _ _)) bot_le
      exact fun hp => hY ((frob_le_fromBlocks₁₂ _ _ _ _).trans hp)
  · have hz (X : Matrix ι κ ℝ) : conjugateCount (fun Z : primaryUpper m B C =>
        fromBlocks (B.map Int.cast) (Z.val.map Int.cast) 0 (C.map Int.cast)) L
        (fromBlocks R (R * X) 0 S) = 0 := by
      apply ENNReal.tsum_eq_zero.mpr
      intro Z
      apply Set.indicator_of_notMem
      rw [he]
      intro hZ
      exact hh ⟨(frob_le_fromBlocks₁₁ _ _ _ _).trans hZ, (frob_le_fromBlocks₂₂ _ _ _ _).trans hZ⟩
    simp only [hz, lintegral_zero, zero_le]

theorem primary_block_summed_average (m : ℕ)
    (hR : R.det ≠ 0) (hS : S.det ≠ 0) (hL : 1 ≤ L)
    {W M : ℝ≥0∞}
    (hc : ∀ p : Polynomial ℚ, W *
      (∑' C : Matrix κ κ ℤ, {D : Matrix κ κ ℤ | (D.map (Int.castRingHom ℚ)).charpoly = p}.indicator
        (fun D => frobIndicator L (S * D.map Int.cast * S⁻¹)) C) ≤ M) :
    W * (∫⁻ X in matrixCube ι κ, primaryBlockCount m L (fromBlocks R (R * X) 0 S)
      ∂matrixVolume ι κ) ≤
    (∑' B : Matrix ι ι ℤ, frobIndicator L (R * B.map Int.cast * R⁻¹)) * M *
      (ENNReal.ofReal ((|R.det| ^ Fintype.card κ / |S.det| ^ Fintype.card ι)⁻¹) *
        (primaryFiberConstant (Fintype.card ι) (Fintype.card κ) *
          ENNReal.ofReal L ^ (Fintype.card ι * Fintype.card κ +
            Fintype.card ι * (Fintype.card ι - 1)/2))) := by
  have : Countable (Matrix ι ι ℤ) := inferInstanceAs (Countable (ι → ι → ℤ))
  have : Countable (Matrix κ κ ℤ) := inferInstanceAs (Countable (κ → κ → ℤ))
  let F := fun B C (X : Matrix ι κ ℝ) => primaryBlockTerm m L B C (fromBlocks R (R * X) 0 S)
  have hm (B C) : Measurable (F B C) :=
    (measurable_primaryBlockTerm m L B C).comp (measurable_twoBlockShear R S)
  unfold primaryBlockCount
  rw [lintegral_tsum (f := fun B X => ∑' C, F B C X)
    (fun B => (Measurable.tsum (hm B)).aemeasurable),
    ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro B
  rw [lintegral_tsum (f := F B) (fun C => (hm B C).aemeasurable)]
  refine (mul_le_mul_of_nonneg_left (ENNReal.tsum_le_tsum
    (fun C => primary_block_term_average m B C hR hS hL)) (bot_le : 0 ≤ W)).trans ?_
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ← mul_assoc W, mul_left_comm W]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc _) bot_le) bot_le

end
end Matrices
