module
public import Proofs.Raj.Restriction

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology
open ComplexConjugate

abbrev φ : Torus ≃ₜ Circle := homeomorphCircle one_ne_zero

lemma φpow (x : Torus) (n : ℤ) : (φ x:ℂ)^n = fourier n x := by
  rw [φ,homeomorphCircle_apply,fourier_apply,toCircle_zsmul];rfl

abbrev uniform : Measure Circle := haar.map φ

instance uprob : IsProbabilityMeasure uniform := (Measure.isProbabilityMeasure_map_iff φ.continuous.measurable.aemeasurable).mpr prob

instance uatom : NullSingletonClass uniform := by
  constructor; intro x
  rw [uniform,Measure.map_apply φ.continuous.measurable (measurableSet_singleton _)]
  have : NullSingletonClass haar := by
    apply diffuse
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_cofinite_ne 0] with n hn
    have H := integral_add_right_eq_self (μ:=haar) (fun x => fourier n x) ((↑((1:ℝ)/2/n)) : Torus)
    simp_rw [fourier_add_half_inv_index hn zero_lt_one,integral_neg] at H
    rw [coeff,show (∫ x, fourier n x ∂haar) = 0 from by linear_combination -(1/2:ℂ) * H,norm_zero]
  exact (Set.Subsingleton.preimage Set.subsingleton_singleton φ.injective).measure_zero _

lemma upow (i : ℤ) : (∫ x, (x:ℂ)^i ∂uniform) = if i = 0 then 1 else 0 := by
  rw [uniform,integral_map φ.continuous.measurable.aemeasurable
    (show Continuous (fun x : Circle => (x:ℂ)^i) by fun_prop (disch:=simp)).aestronglyMeasurable]
  simp_rw [φpow]
  split
  next h => simp [h]
  next h =>
    have H := integral_add_right_eq_self (μ:=haar) (fun x => fourier i x) ((↑((1:ℝ)/2/i)) : Torus)
    simp_rw [fourier_add_half_inv_index h zero_lt_one,integral_neg] at H
    linear_combination -(1/2:ℂ) * H

def coord (x : Circle) : ℝ := (x:ℂ).re

@[fun_prop] lemma cont_coord : Continuous coord := by unfold coord; fun_prop

lemma coord_null (σ : Measure Circle) [NullSingletonClass σ] (c : ℝ) :
    σ {x | coord x = c} = 0 := by
  have sub : {x | coord x = c} ⊆ (fun z : Circle => (z:ℂ)) ⁻¹'
      {⟨c,Real.sqrt (1-c^2)⟩,⟨c,-Real.sqrt (1-c^2)⟩} := by
    intro x hx
    change (x:ℂ).re = c at hx
    subst c
    have e := Complex.sq_norm_sub_sq_re (x:ℂ)
    rw [Circle.norm_coe,one_pow] at e
    rw [e,Real.sqrt_sq_eq_abs]
    rcases le_total 0 (x:ℂ).im with h|h
    · exact Or.inl (Complex.ext rfl (abs_of_nonneg h).symm)
    · exact Or.inr (Complex.ext rfl (by simp [abs_of_nonpos h]))
  apply measure_mono_null sub
  apply Set.Finite.measure_zero
  exact Set.Finite.preimage (f:=fun z : Circle => (z:ℂ)) Circle.coe_injective.injOn
    ((Set.finite_singleton _).insert _)

end SpectralMultiplicity.Raj
