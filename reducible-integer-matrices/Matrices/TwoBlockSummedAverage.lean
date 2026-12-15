module

public import Matrices.LogBox
public import Matrices.DiagonalTsum
public import Matrices.RationalBlocks
public import Matrices.ConjugateCount

@[expose] public section


namespace Matrices
open Matrix MeasureTheory
open scoped ENNReal

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

open scoped Classical in
noncomputable def twoBlockTerm (L : ℝ) (B : Matrix ι ι ℤ) (C : Matrix κ κ ℤ)
    (H : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : ℝ≥0∞ :=
  if IsCoprime (B.map (Int.castRingHom ℚ)).charpoly (C.map (Int.castRingHom ℚ)).charpoly
  then conjugateCount (fun Z : Matrix ι κ ℤ =>
    fromBlocks (B.map Int.cast) (Z.map Int.cast) 0 (C.map Int.cast)) L H
  else 0

noncomputable def twoBlockCount (L : ℝ) (H : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : ℝ≥0∞ :=
  ∑' B : Matrix ι ι ℤ, ∑' C : Matrix κ κ ℤ, twoBlockTerm L B C H

theorem measurable_twoBlockTerm (L : ℝ) (B : Matrix ι ι ℤ) (C : Matrix κ κ ℤ) :
    Measurable (twoBlockTerm L B C) := by
  have : Countable (Matrix ι κ ℤ) := inferInstanceAs (Countable (ι → κ → ℤ))
  unfold twoBlockTerm
  split_ifs
  · exact measurable_conjugateCount _ _
  · exact measurable_const

theorem measurable_twoBlockCount (L : ℝ) :
    Measurable (twoBlockCount (ι := ι) (κ := κ) L) := by
  have : Countable (Matrix ι ι ℤ) := inferInstanceAs (Countable (ι → ι → ℤ))
  have : Countable (Matrix κ κ ℤ) := inferInstanceAs (Countable (κ → κ → ℤ))
  exact Measurable.tsum fun B => Measurable.tsum fun C => measurable_twoBlockTerm L B C

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] in
theorem measurable_twoBlockShear (R : Matrix ι ι ℝ) (S : Matrix κ κ ℝ) :
    Measurable (fun X : Matrix ι κ ℝ => fromBlocks R (R * X) 0 S) := by
  apply Measurable.of_eval_matrix
  rintro (i|i) (j|j)
  · exact measurable_const
  · exact (measurable_rect_mul (measurable_const (a := R)) measurable_id).eval_matrix
  · exact measurable_const
  · exact measurable_const

variable {R : Matrix ι ι ℝ} {S : Matrix κ κ ℝ} {L : ℝ}

private theorem castRatReal_eq {α : Type*} (A : Matrix α α ℤ) :
    (A.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) = A.map Int.cast := by
  ext i j; simp

theorem two_block_term_average (B : Matrix ι ι ℤ) (C : Matrix κ κ ℤ)
    (hR : R.det ≠ 0) (hS : S.det ≠ 0) (hL : 0 < L) :
    (∫⁻ X in matrixCube ι κ, twoBlockTerm L B C (fromBlocks R (R * X) 0 S)
      ∂matrixVolume ι κ) ≤
    frobIndicator L (R * B.map Int.cast * R⁻¹) * frobIndicator L (S * C.map Int.cast * S⁻¹) *
      (ENNReal.ofReal ((|R.det| ^ Fintype.card κ / |S.det| ^ Fintype.card ι)⁻¹) *
        (ENNReal.ofReal L ^ (Fintype.card ι * Fintype.card κ) *
          matrixVolume ι κ {X | frob X ≤ 1})) := by
  by_cases hp : IsCoprime (B.map (Int.castRingHom ℚ)).charpoly (C.map (Int.castRingHom ℚ)).charpoly
  · have hh := rational_blocks_coprime hp
    rw [castRatReal_eq, castRatReal_eq] at hh
    simp only [twoBlockTerm, ite_eq_left hp]
    exact two_block_average_bound (fun i j => ⟨B i j,rfl⟩) (fun i j => ⟨C i j,rfl⟩) hh hR hS hL
  · simp only [twoBlockTerm, ite_eq_right hp, lintegral_zero, zero_le]

theorem two_block_summed_average (hR : R.det ≠ 0) (hS : S.det ≠ 0) (hL : 0 < L) :
    (∫⁻ X in matrixCube ι κ, twoBlockCount L (fromBlocks R (R * X) 0 S) ∂matrixVolume ι κ) ≤
    (∑' B : Matrix ι ι ℤ, frobIndicator L (R * B.map Int.cast * R⁻¹)) *
    (∑' C : Matrix κ κ ℤ, frobIndicator L (S * C.map Int.cast * S⁻¹)) *
      (ENNReal.ofReal ((|R.det| ^ Fintype.card κ / |S.det| ^ Fintype.card ι)⁻¹) *
        (ENNReal.ofReal L ^ (Fintype.card ι * Fintype.card κ) *
          matrixVolume ι κ {X | frob X ≤ 1})) := by
  have : Countable (Matrix ι ι ℤ) := inferInstanceAs (Countable (ι → ι → ℤ))
  have : Countable (Matrix κ κ ℤ) := inferInstanceAs (Countable (κ → κ → ℤ))
  let F := fun B C (X : Matrix ι κ ℝ) => twoBlockTerm L B C (fromBlocks R (R * X) 0 S)
  have hm (B C) : Measurable (F B C) :=
    (measurable_twoBlockTerm L B C).comp (measurable_twoBlockShear R S)
  unfold twoBlockCount
  rw [lintegral_tsum (f := fun B X => ∑' C, F B C X)
    (fun B => (Measurable.tsum (hm B)).aemeasurable),
    ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro B
  rw [lintegral_tsum (f := F B) (fun C => (hm B C).aemeasurable),
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum fun C => two_block_term_average B C hR hS hL

section Weighted

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k l : ℕ}

noncomputable def frameR {d : ℕ} (w : Fin d → E) (u : Fin d → Fin d → ℝ) :=
  diagonal (fun i => ‖w i‖) * Matrix.of u

noncomputable def frameJacobian {d : ℕ} (w : Fin d → E) : ℝ :=
  ∏ i, ∏ j with i < j, ‖w i‖ / ‖w j‖

noncomputable def frameGapWeight (T : ℝ) (w : Fin (k+1) → E) :=
  gapWeight T (gapCoordinates k (fun j => Real.log ‖w j‖)).2

theorem ReducedFrame.frameR_det_pos {d : ℕ} {v w : Fin d → E} {u : Fin d → Fin d → ℝ}
    (h : ReducedFrame v w u) : 0 < (frameR w u).det := by
  have ht : (Matrix.of u).IsUpperTriangular := fun {_ _} hij => h.lower _ _ hij
  rw [frameR,det_mul,det_diagonal,det_of_isUpperTriangular ht]
  simp only [Matrix.of_apply,h.diag,Finset.prod_const_one,mul_one]
  exact Finset.prod_pos fun i _ => norm_pos_iff.mpr (h.nz i)

private theorem cancel_cross {a b x y u v s z : ℝ≥0∞} {j : ℝ}
    (ha : a*x ≤ u) (hb : b*y ≤ v) (hj : 0 < j)
    (hs : s ≤ x*y*(ENNReal.ofReal j⁻¹*z)) :
    a*b*ENNReal.ofReal j*s ≤ u*v*z := by
  have h : ENNReal.ofReal j * ENNReal.ofReal j⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hj.le, mul_inv_cancel₀ hj.ne', ENNReal.ofReal_one]
  refine (mul_le_mul_right hs _).trans ?_
  calc
    _ = (a*x)*(b*y)*(ENNReal.ofReal j*ENNReal.ofReal j⁻¹)*z := by ac_rfl
    _ ≤ _ := by rw [h,mul_one]; gcongr

private theorem blockConstant_nonneg (d : ℕ) (c : ℝ) : 0 ≤ blockConstant (d+1) (2^d) c := by
  have hD : 0 ≤ entryFactor (d+1) (2^d) c := zero_le_one.trans (le_max_left _ _)
  unfold blockConstant
  dsimp only
  exact mul_nonneg (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)) (by positivity)

theorem two_block_weighted_average
    {v w : Fin (k+1) → E} {u : Fin (k+1) → Fin (k+1) → ℝ}
    {v' w' : Fin (l+1) → F} {u' : Fin (l+1) → Fin (l+1) → ℝ}
    (h : ReducedFrame v w u) (h' : ReducedFrame v' w' u')
    {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T) :
    let A := frameR w u
    let D := frameR w' u'
    ENNReal.ofReal (frameJacobian w) * ENNReal.ofReal (frameJacobian w') *
      ENNReal.ofReal (|A.det| ^ (l+1) / |D.det| ^ (k+1)) *
      (∫⁻ X in matrixCube (Fin (k+1)) (Fin (l+1)),
        twoBlockCount (c*T) (fromBlocks A (A * X) 0 D)
        ∂matrixVolume (Fin (k+1)) (Fin (l+1))) ≤
    ENNReal.ofReal (blockConstant (k+1) (2^k) c) * ENNReal.ofReal (blockConstant (l+1) (2^l) c) *
      ENNReal.ofReal c ^ ((k+1)*(l+1)) *
      ENNReal.ofReal T ^ ((k+1)^2+(l+1)^2+(k+1)*(l+1)) *
      ENNReal.ofReal (frameGapWeight T w) * ENNReal.ofReal (frameGapWeight T w') *
      matrixVolume (Fin (k+1)) (Fin (l+1)) {X | frob X ≤ 1} := by
  dsimp only
  have ht := zero_lt_one.trans_le hT
  have hA := h.frameR_det_pos
  have hD := h'.frameR_det_pos
  have hs := two_block_summed_average hA.ne' hD.ne' (mul_pos hc ht)
  simp only [Fintype.card_fin] at hs
  have hj := div_pos (pow_pos (abs_pos.mpr hA.ne') (l+1)) (pow_pos (abs_pos.mpr hD.ne') (k+1))
  refine (cancel_cross (h.diagonal_tsum hc.le hT) (h'.diagonal_tsum hc.le hT) hj hs).trans_eq ?_
  have h₁ := blockConstant_nonneg k c
  have h₂ := blockConstant_nonneg l c
  rw [ENNReal.ofReal_mul (mul_nonneg h₁ (pow_nonneg ht.le _)), ENNReal.ofReal_mul h₁,
    ENNReal.ofReal_mul (mul_nonneg h₂ (pow_nonneg ht.le _)), ENNReal.ofReal_mul h₂,
    ENNReal.ofReal_mul hc.le, ENNReal.ofReal_pow ht.le, ENNReal.ofReal_pow ht.le,
    mul_pow,pow_add,pow_add]
  unfold frameGapWeight gapWeight
  ac_rfl

end Weighted
end Matrices
