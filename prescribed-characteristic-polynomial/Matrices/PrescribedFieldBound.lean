module

public import Matrices.PrescribedIndexBound
public import Matrices.AdelicAdditiveArch

@[expose] public section
namespace Matrices.Prescribed
open Polynomial NumberField
open scoped ENNReal
noncomputable section
variable {n : ℕ} {p : ℚ[X]} [Fact (Irreducible p)] {T : ℝ} {A : Mat n}
theorem field_discriminant_bound (hm : p.Monic)
    (hi : ∃ f : ℤ[X],f.Monic ∧ f.map (Int.castRingHom ℚ)=p)
    (ha : InRegion .box T A) (hf : p∣A.charpoly) (ht : 1≤T) :
    |(NumberField.discr (AdjoinRoot p):ℝ)| ≤ ((2*n+1:ℝ)*T)^(2*n*n) := by
  have hd := discriminant_bound hm ha hf ht
  rw [power_discr hm hi,map_mul,map_pow,map_natCast,map_intCast,norm_mul,norm_pow,
    Complex.norm_natCast,Complex.norm_intCast] at hd
  have hm₁ : (1:ℝ) ≤ orderIndex p := by exact_mod_cast orderIndex_pos hm hi
  exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hm₁)).trans hd
theorem field_sqrt_discriminant_bound (hm : p.Monic)
    (hi : ∃ f : ℤ[X],f.Monic ∧ f.map (Int.castRingHom ℚ)=p)
    (ha : InRegion .box T A) (hf : p∣A.charpoly) (ht : 1≤T) :
    adelicSqrtDiscr (AdjoinRoot p) ≤ ENNReal.ofReal (((2*n+1:ℝ)*T)^(2*n*n)) := by
  have hD : 1 ≤ |(NumberField.discr (AdjoinRoot p):ℝ)| := by
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero _)
  have hs : (adelicSqrtDiscr (AdjoinRoot p)).toReal ≤ |(NumberField.discr (AdjoinRoot p):ℝ)| := by
    rw [adelicSqrtDiscr,ENNReal.coe_toReal,Real.coe_sqrt,coe_nnnorm,Int.norm_eq_abs]
    exact Real.sqrt_le_self_iff.mpr (Or.inr hD)
  apply (ENNReal.toReal_le_toReal (adelicSqrtDiscr_ne_top _) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (by positivity)]
  exact hs.trans (field_discriminant_bound hm hi ha hf ht)
theorem field_size_bound (hm : p.Monic)
    (hi : ∃ f : ℤ[X],f.Monic ∧ f.map (Int.castRingHom ℚ)=p)
    (ha : InRegion .box T A) (hf : p∣A.charpoly) (ht : 1≤T)
    (hlarge : (2:ℝ)^(n+1)*(2*n+1:ℝ)^(2*n*n) ≤ T) :
    (2:ℝ≥0∞)^(Module.finrank ℚ (AdjoinRoot p)+1)*adelicSqrtDiscr (AdjoinRoot p) ≤
      ENNReal.ofReal (T^(2*n*n+1)) := by
  have hk : Module.finrank ℚ (AdjoinRoot p) ≤ n := by
    rw [(AdjoinRoot.powerBasis hm.ne_zero).finrank]
    simpa using Polynomial.natDegree_le_of_dvd hf A.charpoly_monic.ne_zero
  have hb := field_sqrt_discriminant_bound hm hi ha hf ht
  have hb' : (adelicSqrtDiscr (AdjoinRoot p)).toReal ≤ ((2*n+1:ℝ)*T)^(2*n*n) := by
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rw [ENNReal.toReal_ofReal (by positivity)] at he
    exact he
  apply (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top (by finiteness) (adelicSqrtDiscr_ne_top _)) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal (by positivity)]
  calc
    _ ≤ (2:ℝ)^(n+1)*((2*n+1:ℝ)*T)^(2*n*n) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) hb' (by positivity) (by positivity)
    _ = ((2:ℝ)^(n+1)*(2*n+1:ℝ)^(2*n*n))*T^(2*n*n) := by rw [mul_pow];ring
    _ ≤ T*T^(2*n*n) := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = T^(2*n*n+1) := by rw [pow_succ];ring
end
end Matrices.Prescribed
