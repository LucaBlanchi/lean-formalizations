module

public import Matrices.AdelicAdditiveProfileChain
public import Matrices.PrescribedTypeOrbital
public import Matrices.PrescribedInputCoefficients
public import Matrices.PrescribedFieldBound

@[expose] public section

namespace Matrices.Prescribed.Factors
open NumberField MeasureTheory Matrix Polynomial Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2600000
attribute [local instance] active_irred

theorem offWeight_chain_eventually (n : ℕ) {R : ℝ} (hR : 0 ≤ R) (hn : 0 < n) :
    ∀ᶠ T : ℝ in atTop, ∀ {r : ℕ} (F : Factors n r) (w : Columns n r),
      F.Inputs w T → ∀ g : Layers (F.dims w),
      (∀ i, LayerTest (F.standardBlock w i) (testRadius n T) (g i)) →
      (∀ i, Representative (orderIndex (F.p (primary w i))) (g i)) →
    (∫⁻ x in Set.univ.pi (fun i => chainBand (F.activeField w i) (length w i) R (testRadius n T)),
        adelicJac (F.dims w) (liftedLayers (F.activeIndices w) g x) *
        (∫⁻ u in adelicUnipotentCell ℚ (F.dims w), ∑' M : F.AllowedMatrix w,
          F.offWeight w (testRadius n T) (liftedLayers (F.activeIndices w) g x) u M.val
          ∂adelicUnipotentHaar ℚ (F.dims w))
        ∂Measure.pi (fun i => canonicalAdelicHaar (F.activeField w i) (length w i))) ≤
      ENNReal.ofReal (2*testRadius n T)^(∑ p : UpperPair (countActive w), F.dims w p.val.1 * F.dims w p.val.2) *
      (chainFactor n (squareBudget n (inputDegreeBudget n) R) R (testRadius n T) ^ countActive w *
        ∏ i, adelicSqrtDiscr (F.activeField w i) ^ (length w i ^ 2)) := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 (profile_chain_eventually n (inputDegreeBudget n) hR)
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (2*n+2:ℝ),eventually_ge_atTop ((2:ℝ)^(n+1)*(2*n+1:ℝ)^(2*n*n))]
    with T ht ht1 hdeg hlarge
  intro r F w a g hg hgr
  have hc : T ≤ testRadius n T := by
    have hu : (1:ℝ) ≤ n := by exact_mod_cast hn
    unfold testRadius
    exact (le_mul_of_one_le_left (by linarith : 0 ≤ T) hu).trans
      ((le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ n+1 by linarith)).trans
        (le_mul_of_one_le_right (by positivity) (by linarith)))
  have hb := pow_le_pow_left₀ (by linarith : 0 ≤ T) hc (inputDegreeBudget n)
  have hw : 0 < countActive w := by
    by_contra! h
    have hu : ∀ i : Fin (countActive w), F.dims w i = 0 := fun i => (Nat.not_lt_of_ge (h.trans (Nat.zero_le i.val)) i.isLt).elim
    have hs := inputs_size a
    simp only [hu,Finset.sum_const_zero] at hs
    omega
  have hd (i : Fin (countActive w)) :
      2^(Module.finrank ℚ (F.profileField w i)+1)*adelicSqrtDiscr (F.profileField w i) ≤
        ENNReal.ofReal ((testRadius n T)^(squareBudget n (inputDegreeBudget n) R)) := by
    apply (field_size_bound (F.monic (primary w i)) (F.integral _) (F.inputs_prop w T a).1
      (F.input_factor_dvd w a _) ht1 hlarge).trans
    apply ENNReal.ofReal_le_ofReal
    have hu : 2*n*n+1 ≤ inputDegreeBudget n := by unfold inputDegreeBudget;omega
    refine (pow_le_pow_right₀ ht1 hu).trans (hb.trans ?_)
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (ht1.trans hc)
    unfold squareBudget
    exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hp (i : Fin r) : ∃ P : ℤ[X], P.map (Int.castRingHom ℚ) = F.p i ∧ P.natDegree ≤ n ∧
      ∀ k,|(P.coeff k : ℝ)| ≤ testRadius n T^(inputDegreeBudget n) := by
    obtain ⟨P,hP,hpn,hq⟩ := F.input_coefficients w a i hdeg
    exact ⟨P,hP,hpn,fun k => (hq k).trans hb⟩
  exact hL _ (ht.trans hc) F w a hw hd (fun i => orderIndex (F.p i))
    (fun i => orderIndex_pos (F.monic i) (F.integral i))
    (fun i => (F.input_index w a i hdeg).trans hb) hp g hg hgr

end
end Matrices.Prescribed.Factors
