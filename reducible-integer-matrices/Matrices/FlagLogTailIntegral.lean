module

public import Matrices.FlagGapTail

@[expose] public section


open Real MeasureTheory
namespace Matrices

theorem flag_log_tail_integral {n : ℕ} (d : Fin (n+1) → ℕ) (j : Σ i, Fin (d i)) {T c D A B a : ℝ}
    (ht : 1 ≤ T) (hc : 0 ≤ c) (hd : 0 ≤ D) (hA : 0 ≤ A) (hb : 0 ≤ B) (ha : 0 ≤ a) :
    (∫ p in (Set.Icc (-A) A ×ˢ Set.univ.pi (fun _ : Fin n => Set.Icc (-(B*log T)) (B*log T)))
        ×ˢ flagGapTailBox d T c D a j, ∏ i, gapWeight T (p.2 i)) ≤
      2*A*(2*B)^n*((D*log T*T⁻¹+exp (-a))*(c+D+exp c)^((∑ i, d i)-1))*(log T)^n := by
  have ht' := log_nonneg ht
  rw [← show (fun p : (ℝ × (Fin n → ℝ)) × ((i : Fin (n+1)) → Fin (d i) → ℝ) =>
      1 * ∏ i, gapWeight T (p.2 i)) = (fun p => ∏ i, gapWeight T (p.2 i)) by simp]
  simp only [Measure.volume_eq_prod]
  rw [setIntegral_prod_mul (fun _ => (1:ℝ))
    (fun v : ((i : Fin (n+1)) → Fin (d i) → ℝ) => ∏ i, gapWeight T (v i)),
    setIntegral_const, Measure.real, Measure.prod_prod, ENNReal.toReal_mul, volume_pi_pi,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Icc,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith [mul_nonneg hb ht'] :
      0 ≤ B * log T - -(B * log T))]
  refine (mul_le_mul_of_nonneg_left (flag_gaps_tail d j ht hc hd ha)
    (mul_nonneg (by linarith) (pow_nonneg (by linarith [mul_nonneg hb ht']) _))).trans ?_
  rw [show B*log T - -(B*log T) = 2*B*log T by ring, mul_pow]
  exact le_of_eq (by ring)
end Matrices
