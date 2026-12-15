module

public import Matrices.LogBox

@[expose] public section


open Real MeasureTheory
namespace Matrices

theorem flag_gaps {n : ℕ} (d : Fin (n+1) → ℕ) {T c D : ℝ} (ht : 1 ≤ T)
    (hc : 0 ≤ c) (hd : 0 ≤ D) :
    (∫ v in Set.univ.pi (fun i => gapBox (d i) T c D), ∏ i, gapWeight T (v i)) ≤
      (c+D+exp c)^(∑ i, d i) := by
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod
    (fun i => @gapWeight (d i) T), ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀
  · intro i _
    exact integral_nonneg fun v => Finset.prod_nonneg fun _ _ =>
      (exp_pos _).le.trans (le_max_right ..)
  · intro i _
    exact gap_cube_uniform (d i) ht hc hd

theorem flag_log_integral {n : ℕ} (d : Fin (n+1) → ℕ) {T c D A B : ℝ}
    (ht : 1 ≤ T) (hc : 0 ≤ c) (hd : 0 ≤ D) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    (∫ p in (Set.Icc (-A) A ×ˢ Set.univ.pi (fun _ : Fin n => Set.Icc (-(B*log T)) (B*log T)))
        ×ˢ Set.univ.pi (fun i => gapBox (d i) T c D), ∏ i, gapWeight T (p.2 i)) ≤
      2*A*(2*B)^n*(c+D+exp c)^(∑ i, d i)*(log T)^n := by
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
  refine (mul_le_mul_of_nonneg_left (flag_gaps d ht hc hd)
    (mul_nonneg (by linarith) (pow_nonneg (by linarith [mul_nonneg hb ht']) _))).trans ?_
  rw [show B*log T - -(B*log T) = 2*B*log T by ring, mul_pow]
  exact le_of_eq (by ring)
end Matrices
