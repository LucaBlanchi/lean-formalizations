module

public import Matrices.SylvesterLog
public import Matrices.GapDecay

@[expose] public section


namespace Matrices
open Real Matrix MeasureTheory Filter
open scoped ENNReal

theorem lowOrder_majorant_integral (k l : ℕ) {B D : ℝ} (hB : 0 ≤ B)
    (hD : 0 ≤ D) (c : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {δ : ℝ}, 0 < δ → ∃ a : ℝ, 0 ≤ a ∧
      ∀ᶠ T : ℝ in atTop, (∫⁻ t, lowOrderMajorant k l B D c T a δ t) ≤
        C * ENNReal.ofReal δ * ENNReal.ofReal (log T) := by
  let d : Fin 2 → ℕ := ![k,l]
  obtain ⟨K,hK,hs⟩ := flag_log_region_bound (r := 1) d hB hD
  obtain ⟨J,hJ,hb⟩ := flag_log_bad_region_bound (r := 1) d hB hD
  let U := lowOrderMain k l D c
  let V := twoBlockCoeff (k+1) (l+1) D c
  have hU : U ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lowOrderCoeff_ne_top k l c)
  have hV : V ≠ ⊤ := twoBlockCoeff_ne_top (k+1) (l+1) D c
  let F := J * (4*B+1)
  have hF : 0 < F := by unfold F; positivity
  refine ⟨U * ENNReal.ofReal K + V * ENNReal.ofReal F,
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hU ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top hV ENNReal.ofReal_ne_top⟩,?_⟩
  intro δ hδ
  let a := max 0 (-log δ)
  have ha : 0 ≤ a := le_max_left ..
  have hδa : exp (-a) ≤ δ := by
    conv_rhs => rw [← exp_log hδ]
    exact exp_le_exp.mpr (by linarith [show -log δ ≤ a from le_max_right ..])
  refine ⟨a,ha,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually
    (eventually_ge_atTop (2*a))] with T ht hl
  have ht0 : 0 < T := by linarith
  have hlog := log_nonneg ht
  have he : log T*T⁻¹ ≤ 2*δ := (log_inv_le_half_exp ht0).trans
    (mul_le_mul_of_nonneg_left ((exp_le_exp.mpr (show -(log T/2) ≤ -a by linarith)).trans hδa)
      (by norm_num))
  have hv : (∫⁻ t in flagLogRegion d T B D \ flagSmallGaps d a,flagGapWeight d T t) ≤
      ENNReal.ofReal (F*δ*log T) := by
    refine (hb ht ha).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [pow_one]
    apply mul_le_mul_of_nonneg_right _ hlog
    unfold F
    rw [mul_assoc J]
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left he hB]) hJ.le
  have hu := hs ht
  rw [pow_one] at hu
  have hG : Measurable (flagGapWeight d T) := by
    unfold flagGapWeight
    exact Finset.measurable_prod _ fun i _ =>
      ((continuous_gapWeight _ T).comp (((gapCoordinates _).continuous_of_finiteDimensional.comp
        (continuous_apply i)).snd)).measurable.ennreal_ofReal
  have hg := hG.indicator (flagLogRegion_measurable d T B D)
  have h₁ := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := δ)) hU
  change (∫⁻ t, ENNReal.ofReal δ * U * (flagLogRegion d T B D).indicator (flagGapWeight d T) t +
    V * (flagLogRegion d T B D \ flagSmallGaps d a).indicator (flagGapWeight d T) t) ≤ _
  have hme : Measurable (fun t => ENNReal.ofReal δ * U * (flagLogRegion d T B D).indicator (flagGapWeight d T) t) := measurable_const.mul hg
  rw [lintegral_add_left hme,lintegral_const_mul' _ _ h₁,
    lintegral_const_mul' _ _ hV,lintegral_indicator (flagLogRegion_measurable ..),
    lintegral_indicator ((flagLogRegion_measurable ..).diff (flagSmallGaps_measurable ..))]
  refine (add_le_add (mul_le_mul_right hu _) (mul_le_mul_right hv _)).trans_eq ?_
  rw [ENNReal.ofReal_mul hK.le,ENNReal.ofReal_mul (mul_pos hF hδ).le,
    ENNReal.ofReal_mul hF.le,add_mul,add_mul]
  congr 1 <;> ac_rfl

end Matrices
namespace Matrices
open Real Matrix MeasureTheory Filter
open scoped ENNReal

theorem low_order_integral_decay (k l : ℕ) {B D c ε η : ℝ} (hB : 0 ≤ B)
    (hD : 0 ≤ D) (hc : 0 < c) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop,
    (∫⁻ A in qrUpper ⁻¹' twoBlockReductionDomain (k+1) (l+1) (B*log T) D,
      lowOrderCountFin (k+1) (l+1) (lowOrderCutoff k l T ε) (c*T) A
      ∂matrixVolume (Fin ((k+1)+(l+1))) (Fin ((k+1)+(l+1)))) ≤
    ENNReal.ofReal (η * T ^ ((k+1)^2+(l+1)^2+(k+1)*(l+1)) * log T) := by
  obtain ⟨C,hC,h⟩ := lowOrder_majorant_integral k l hB hD c
  let P := qrSphereMass ((k+1)+(l+1)) * C
  have hp : P ≠ ⊤ := ENNReal.mul_ne_top (qrSphereMass_ne_top _) hC
  let δ := η/(P.toReal+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : P * ENNReal.ofReal δ ≤ ENNReal.ofReal η := by
    have hh : P.toReal * δ ≤ η := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq
        (div_mul_cancel₀ η (by positivity : P.toReal+1 ≠ 0))
    simpa only [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hp] using
      ENNReal.ofReal_le_ofReal hh
  obtain ⟨a,ha,hh⟩ := h hδ
  filter_upwards [eventually_ge_atTop (1:ℝ),hh,lowOrder_shear_bound k l hc ha hε hδ B D]
    with T ht hmaj hs
  have ht0 : 0 < T := by linarith
  let n := (k+1)^2+(l+1)^2+(k+1)*(l+1)
  let F := lowOrderMajorant k l B D c T a δ
  rw [lowOrderCountFin_qr]
  have hi : (∫⁻ t, twoBlockDensity (k := k+1) (l := l+1) t *
      ∫⁻ u, lowOrderSlice (k+1) (l+1) (lowOrderCutoff k l T ε) (B*log T) D (c*T) t u) ≤
      ENNReal.ofReal T ^ n * (C * ENNReal.ofReal δ * ENNReal.ofReal (log T)) := by
    refine le_trans ?_ (mul_le_mul_right hmaj _)
    rw [← pairedLogsIntegral,← lintegral_const_mul' _ _ (by finiteness)]
    apply lintegral_mono
    intro t
    dsimp only
    rw [lintegral_upper_shear (k := k+1) (l := l+1) (measurable_lowOrderSlice _ _ _ _ _ _ t)]
    apply twoBlock_integrate_cubes (k := k+1) (l := l+1) ENNReal.ofReal_ne_top
    exact hs t
  refine (mul_le_mul_right hi _).trans ?_
  rw [ENNReal.ofReal_mul (show 0 ≤ η*T^n by positivity), ENNReal.ofReal_mul hη.le,
    ENNReal.ofReal_pow ht0.le]
  refine le_trans (le_of_eq ?_) (mul_le_mul_left (mul_le_mul_left hδ' (ENNReal.ofReal T ^ n))
    (ENNReal.ofReal (log T)))
  unfold P
  ac_rfl

end Matrices
