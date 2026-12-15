module

public import Matrices.FlagCoordinateSplit
public import Matrices.FlagCoordinateUpper
public import Matrices.TwoBlockDensity

@[expose] public section


namespace Matrices
open Real Matrix
open scoped ENNReal
noncomputable section

variable {r : ℕ} (m : Fin r → ℕ)

theorem flag_sum_logs (t : ∀ i, Fin (m i) → ℝ) :
    (∑ j, flagLogsJoin m t j) = ∑ i, ∑ j, t i j := by
  rw [← (orderedBlockIndex m).sum_comp (flagLogsJoin m t), Fintype.sum_sigma]
  simp only [flagLogsJoin_apply]

theorem flag_pair_prod {M : Type*} [CommMonoid M] (f : Fin (∑ i, m i) → Fin (∑ i, m i) → M) :
    let e := orderedBlockIndex m
    (∏ i, ∏ j with i < j, f i j) =
      (∏ i, ∏ a : Fin (m i), ∏ b : Fin (m i) with a < b, f (e ⟨i,a⟩) (e ⟨i,b⟩)) *
      ∏ p : UpperPair r, ∏ a : Fin (m p.val.1), ∏ b : Fin (m p.val.2),
        f (e ⟨p.val.1,a⟩) (e ⟨p.val.2,b⟩) := by
  intro e
  rw [← upperPair_product f, ← (flagUpperEquiv m).prod_comp (fun a => f a.val.1 a.val.2),
    Fintype.prod_sum_type, Fintype.prod_sigma, Fintype.prod_sigma]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    exact upperPair_product (fun a b : Fin (m i) => f (e ⟨i,a⟩) (e ⟨i,b⟩))
  · apply Finset.prod_congr rfl
    intro p _
    rw [Fintype.prod_prod_type]
    rfl

private theorem ratio_density {n : ℕ} (t : Fin n → ℝ) :
    ENNReal.ofReal (∏ i, ∏ j with i < j, exp (t i) / exp (t j)) =
      ∏ i, ∏ j with i < j, ENNReal.ofReal (exp (t i) / exp (t j)) := by
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)]
  exact Finset.prod_congr rfl fun _ _ => ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)

private theorem mixed_density {k l : ℕ} (x : Fin k → ℝ) (y : Fin l → ℝ)
    (u : UpperPair k → ℝ) (v : UpperPair l → ℝ) :
    (∏ i, ∏ j, ENNReal.ofReal (exp (x i) / exp (y j))) =
      ENNReal.ofReal (|(diagonal (exp ∘ x) * unitUpper u).det|^l *
        |((diagonal (exp ∘ y) * unitUpper v)⁻¹).det|^k) := by
  rw [det_nonsing_inv, Ring.inverse_eq_inv, abs_inv,
    diagonal_unitUpper_abs_det (a := exp ∘ x) (fun _ => exp_pos _),
    diagonal_unitUpper_abs_det (a := exp ∘ y) (fun _ => exp_pos _), inv_pow,
    ← div_eq_mul_inv, ← two_block_cross]
  simp only [Function.comp_apply]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)]
  exact Finset.prod_congr rfl fun _ _ => (ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)).symm

def qrFlatDensity {n : ℕ} (t : Fin n → ℝ) :=
  ENNReal.ofReal ((∏ i, exp (t i)) ^ n * ∏ i, ∏ j with i < j, exp (t i) / exp (t j))

theorem flag_density_split (t : ∀ i, Fin (m i) → ℝ) (u : FlagInternal m) :
    let R := flagNumericR (m := m) t u
    qrFlatDensity (flagLogsJoin m t) = flagDetDensity (m := m) t *
      ((∏ i, localDensity (t i)) * flagCrossDensity R (fun i => (R i)⁻¹)) := by
  intro R
  let v := flagLogsJoin m t
  unfold qrFlatDensity flagDetDensity
  rw [← exp_sum, flag_sum_logs, ← exp_nat_mul, ENNReal.ofReal_mul (exp_pos _).le, ratio_density,
    flag_pair_prod m (fun i j => ENNReal.ofReal (exp (v i) / exp (v j)))]
  simp only [v, flagLogsJoin_apply]
  congr 1
  congr 1
  · exact Finset.prod_congr rfl fun i _ => (ratio_density (t i)).symm
  · exact Finset.prod_congr rfl fun p _ =>
      mixed_density (t p.val.1) (t p.val.2) (u p.val.1) (u p.val.2)

end
end Matrices
