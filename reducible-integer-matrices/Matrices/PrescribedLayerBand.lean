module

public import Matrices.PrescribedAdeleJac
public import Matrices.AdelicAdditiveFiniteBound
public import Matrices.AdelicAdditiveRows

@[expose] public section
namespace Matrices.Prescribed
open NumberField Matrix Module MeasureTheory
open scoped ENNReal
noncomputable section
variable {K : Type} [Field K] [NumberField K] {n a N : ℕ}
theorem representative_volume {q : ℕ} (hq : q≠0) {g : LayerGroup n} (hg : Representative q g) :
    1 ≤ layerVolume g ∧ layerVolume g ≤ (q:ℝ≥0∞)^n := by
  rw [layerVolume,hg.1,ENNReal.ofReal_one,one_mul]
  constructor
  · exact finiteVolume_lower _ ((finiteIntegral_entries _).mp hg.2.1)
  · apply finiteVolume_upper _ hq
    have he := (finiteIntegral_entries _).mp hg.2.2
    intro i j
    exact he i j

theorem layerVolume_action (e : Fin n ≃ Fin a × FiniteIndex K) (h : AdelicGL K a) :
    layerVolume (layerAction e h) = ENNReal.ofReal (adelicAdditiveModule h) := by
  have he := (finiteCoords e).adelicImageVolume_restrict (rationalCoords e) h
  change _ = _ at he
  have hr : layerVolume (layerAction e h) = adelicImageVolume h := he.symm
  rw [hr]
  exact (ENNReal.ofReal_toReal (adelicImageVolume_ne_top h)).symm

theorem representative_volume_real {q D : ℕ} {T : ℝ} (hT : 1≤T) (hn : n≤N)
    (hq : q≠0) (hqT : (q:ℝ)≤T^D) {g : LayerGroup n} (hg : Representative q g) :
    1 ≤ (layerVolume g).toReal ∧ (layerVolume g).toReal ≤ T^(D*N) := by
  have hc := representative_volume hq hg
  have htop : layerVolume g ≠ ∞ := ne_top_of_le_ne_top (by finiteness) hc.2
  constructor
  · have h := ENNReal.toReal_mono htop hc.1
    simpa only [ENNReal.toReal_one] using h
  · have h := ENNReal.toReal_mono (by finiteness : (q:ℝ≥0∞)^n≠∞) hc.2
    rw [ENNReal.toReal_pow,ENNReal.toReal_natCast] at h
    apply h.trans
    calc
      (q:ℝ)^n ≤ (T^D)^n := pow_le_pow_left₀ (Nat.cast_nonneg _) hqT n
      _ = T^(D*n) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hT (Nat.mul_le_mul_left D hn)
theorem layer_band_transfer (e : Fin n ≃ Fin a × FiniteIndex K)
    {q D : ℕ} {T B : ℝ} (hT : 1≤T) (hn : n≤N)
    (hq : q≠0) (hqT : (q:ℝ)≤T^D) {g : LayerGroup n} (hg : Representative q g)
    {h : AdelicGL K a}
    (hl : ENNReal.ofReal (T^(-B)) ≤ layerVolume (g*layerAction e h))
    (hu : layerVolume (g*layerAction e h) ≤ ENNReal.ofReal (T^B)) :
    adelicAdditiveModule h ∈ Set.Icc (T^(-(B+(D*N:ℕ)))) (T^(B+(D*N:ℕ))) := by
  have ht : 0<T := zero_lt_one.trans_le hT
  have hc := representative_volume_real hT hn hq hqT hg
  have htop : layerVolume g ≠ ∞ :=
    ne_top_of_le_ne_top (by finiteness) (representative_volume hq hg).2
  have he : layerVolume (g*layerAction e h) = layerVolume g * ENNReal.ofReal (adelicAdditiveModule h) := by
    rw [layerVolume_mul,layerVolume_action]
  have hlt : T^(-B) ≤ (layerVolume g).toReal*adelicAdditiveModule h := by
    have hx := ENNReal.toReal_mono (by rw [he];exact ENNReal.mul_ne_top htop ENNReal.ofReal_ne_top) hl
    rw [ENNReal.toReal_ofReal (Real.rpow_pos_of_pos ht _).le,he,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (adelicAdditiveModule_pos h).le] at hx
    exact hx
  have hut : (layerVolume g).toReal*adelicAdditiveModule h ≤ T^B := by
    have hx := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
    rw [he,ENNReal.toReal_mul,ENNReal.toReal_ofReal (adelicAdditiveModule_pos h).le,
      ENNReal.toReal_ofReal (Real.rpow_pos_of_pos ht _).le] at hx
    exact hx
  constructor
  · rw [show -(B+(D*N:ℕ)) = -B-(D*N:ℕ) by ring,Real.rpow_sub ht]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos ht _)).mpr
    rw [Real.rpow_natCast]
    simpa only [mul_comm] using hlt.trans (mul_le_mul_of_nonneg_right hc.2 (adelicAdditiveModule_pos h).le)
  · apply (le_mul_of_one_le_left (adelicAdditiveModule_pos h).le hc.1).trans
    apply hut.trans
    exact Real.rpow_le_rpow_of_exponent_le hT (le_add_of_nonneg_right (by positivity))
end
end Matrices.Prescribed
