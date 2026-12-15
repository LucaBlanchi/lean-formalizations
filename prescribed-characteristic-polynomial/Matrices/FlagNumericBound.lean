module

public import Matrices.FlagSummedAverage
public import Matrices.NumericTwoBlockBound
public import Matrices.FlagDimRank
public import Matrices.FlagDegrees
public import Matrices.FrobCube

@[expose] public section


namespace Matrices
open Matrix MeasureTheory Real
open scoped ENNReal
noncomputable section

variable {r : ℕ}

abbrev flagSizes (d : Fin r → ℕ) (i : Fin r) := d i + 1

def flagNumericR {m : Fin r → ℕ} (t : ∀ i, Fin (m i) → ℝ)
    (u : ∀ i, UpperPair (m i) → ℝ) : FlagDiagonal m ℝ :=
  fun i => diagonal (exp ∘ t i) * unitUpper (u i)

def localDensity {n : ℕ} (t : Fin n → ℝ) :=
  ENNReal.ofReal (∏ i, ∏ j with i < j, exp (t i) / exp (t j))

private theorem local_diagonal_bound {n : ℕ} (t : Fin (n+1) → ℝ)
    (u : UpperPair (n+1) → ℝ) (hu : ∀ p, |u p| ≤ 1/2)
    (hg : ∀ i j : Fin (n+1), i.val+1=j.val → sqrt 3/2*exp (t i) ≤ exp (t j))
    {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T) :
    let R := diagonal (exp ∘ t) * unitUpper u
    localDensity t * (∑' B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ,
      frobIndicator (c*T) (R * B.map Int.cast * R⁻¹)) ≤
    ENNReal.ofReal (blockConstant (n+1) (2^n) c) * ENNReal.ofReal T ^ ((n+1)^2) *
      ENNReal.ofReal (gapWeight T (gapCoordinates n t).2) := by
  have ha : ∀ i, 0 < (exp ∘ t) i := fun i => exp_pos _
  have h := (unitUpper_reduced_frame ha hu (fun i j e => hg i j e.symm)).diagonal_tsum hc.le hT
  have hD : 0 ≤ entryFactor (n+1) (2^n) c := zero_le_one.trans (le_max_left _ _)
  have he : 0 ≤ blockConstant (n+1) (2^n) c := by
    unfold blockConstant
    dsimp only
    exact mul_nonneg (mul_nonneg (by positivity)
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)) (by positivity)
  have ht := zero_le_one.trans hT
  simp only [numericW_norm ha, Function.comp_apply, log_exp] at h
  rw [ENNReal.ofReal_mul (mul_nonneg he (pow_nonneg ht _)), ENNReal.ofReal_mul he,
    ENNReal.ofReal_pow ht] at h
  exact h

def flagNumericCoeff (d : Fin r → ℕ) (c : ℝ) :=
  (∏ i, ENNReal.ofReal (blockConstant (d i+1) (2^(d i)) c)) *
    flagCrossMass (flagSizes d) c

theorem flagNumericCoeff_ne_top (d : Fin r → ℕ) (c : ℝ) : flagNumericCoeff d c ≠ ⊤ := by
  unfold flagNumericCoeff flagCrossMass
  exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top (by finiteness) (ENNReal.prod_ne_top fun _ _ => frob_unit_volume_finite))

theorem flagCrossMass_scale (m : Fin r → ℕ) {c T : ℝ} (hc : 0 < c) :
    flagCrossMass m (c*T) = flagCrossMass m c * ENNReal.ofReal T ^ crossDegree m := by
  unfold flagCrossMass crossDegree
  rw [upperPair_sum (fun i j => m i * m j), ENNReal.ofReal_mul hc.le, mul_pow, mul_right_comm]
  simp only [Finset.sum_filter]

private theorem regroup (a b c d e : ℝ≥0∞) :
    a * b * c * (d * e) = a * d * (b * e) * c := by ac_rfl

theorem flag_numeric_bound (d : Fin r → ℕ)
    (t : ∀ i, Fin (d i+1) → ℝ) (u : ∀ i, UpperPair (d i+1) → ℝ)
    (hu : ∀ i p, |u i p| ≤ 1/2)
    (hg : ∀ i (a b : Fin (d i+1)), a.val+1=b.val → sqrt 3/2*exp (t i a) ≤ exp (t i b))
    {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T) :
    let R := flagNumericR (m := flagSizes d) t u
    let S := fun i => (R i)⁻¹
    (∏ i, localDensity (t i)) *
      ((∫⁻ x in flagCube (flagSizes d), flagSliceCount R S (c*T) x) * flagCrossDensity R S) ≤
    flagNumericCoeff d c * ENNReal.ofReal T ^ ((∑ i, flagSizes d i)^2-crossDegree (flagSizes d)) *
      ∏ i, ENNReal.ofReal (gapWeight T (gapCoordinates (d i) (t i)).2) := by
  intro R S
  have hr (i) : (R i).det ≠ 0 := by
    apply abs_pos.mp
    rw [show R i = diagonal (exp ∘ t i) * unitUpper (u i) from rfl,
      diagonal_unitUpper_abs_det (a := exp ∘ t i) (fun _ => exp_pos _)]
    exact Finset.prod_pos fun _ _ => exp_pos _
  have hs (i) : (S i).det ≠ 0 := by
    rw [show S i = (R i)⁻¹ from rfl, det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero (hr i)
  refine (mul_le_mul_right (flag_summed_average (R := R) (S := S) hr hs
    (mul_pos hc (zero_lt_one.trans_le hT))) _).trans ?_
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  refine (mul_le_mul_left (Finset.prod_le_prod (fun i _ =>
    local_diagonal_bound (t i) (u i) (hu i) (hg i) hc hT)) _).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    flagCrossMass_scale _ hc, ← sum_sq_add_crossDegree, pow_add, flagNumericCoeff]
  exact regroup _ _ _ _ _

end
end Matrices
