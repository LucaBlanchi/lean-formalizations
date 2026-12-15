module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Matrices.BinaryRegular
public import Matrices.BinaryScale

@[expose] public section

namespace Matrices
open MeasureTheory Submodule Filter Module Real
open scoped Topology ENNReal
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} {a x y : ℝ}

theorem binary_span_shear (ha : 0 < a) (hy : 0 < y) (x : ℝ) :
    span ℝ ({a • u, (a*x) • u + (a*y) • v} : Set E) = span ℝ {u,v} := by
  apply le_antisymm
  · rw [span_le]
    refine Set.insert_subset (smul_mem _ _ (subset_span (by simp))) (Set.singleton_subset_iff.mpr ?_)
    exact add_mem (smul_mem _ _ (subset_span (by simp))) (smul_mem _ _ (subset_span (by simp)))
  · let S := span ℝ ({a • u, (a*x) • u + (a*y) • v} : Set E)
    have hu : u ∈ S := by
      have hh : a • u ∈ S := subset_span (by simp)
      simpa [ha.ne'] using smul_mem S a⁻¹ hh
    have hv : (a*y) • v ∈ S := by
      have hh : (a*x) • u + (a*y) • v ∈ S := subset_span (by simp)
      simpa using sub_mem hh (smul_mem S (a*x) hu)
    rw [span_le]
    exact Set.insert_subset hu (Set.singleton_subset_iff.mpr (by
      change v ∈ S; simpa only [inv_smul_smul₀ (mul_pos ha hy).ne'] using smul_mem S (a*y)⁻¹ hv))

theorem binary_polar_data (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : inner ℝ u v = 0)
    (ha : 0 < a) (hy : 0 < y) (x : ℝ) :
    binaryArea (a • u) ((a*x) • u + (a*y) • v) = a^2*y ∧
    (BinaryReduced (a • u) ((a*x) • u + (a*y) • v) ↔ |x| ≤ 1/2 ∧ 1 ≤ x^2+y^2) := by
  have he : binaryArea u v = 1 := by simp [binaryArea,hu,hv,ho]
  constructor
  · have hh := binaryArea_change u v a 0 (a*x) (a*y)
    rw [zero_smul,add_zero,zero_mul,sub_zero,abs_of_pos (by positivity),he] at hh
    rw [hh]; ring
  · rw [mul_smul,mul_smul,← smul_add,binaryReduced_smul_iff ha]
    have hs : 2 * |inner ℝ u (x • u + y • v)| ≤ ‖u‖^2 ↔ |x| ≤ 1/2 := by
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,ho,hu]
      simp only [one_pow,mul_one,mul_zero,add_zero]; constructor <;> intro h <;> linarith
    have hl : ‖u‖ ≤ ‖x • u + y • v‖ ↔ 1 ≤ x^2+y^2 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_add_sq_real,
        real_inner_smul_left,real_inner_smul_right,ho,norm_smul,norm_smul,Real.norm_eq_abs,
        Real.norm_eq_abs,hu,hv,mul_one,mul_one,sq_abs,sq_abs]
      simp
    exact ⟨fun h => ⟨hs.mp h.strip,hl.mp h.length⟩,
      fun h => ⟨norm_pos_iff.mp (by rw [hu]; norm_num),hs.mpr h.1,hl.mpr h.2⟩⟩

end
end Matrices

namespace Matrices
open Real MeasureTheory Set
open scoped ENNReal
noncomputable section

theorem binary_a_integral {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : 0 < y) :
    (∫⁻ a in Ioc (0:ℝ) (√(1/y)), ENNReal.ofReal (a^(2*n-1))) *
        ENNReal.ofReal (y^(n-2)) =
        ENNReal.ofReal (1 / (2*(n:ℝ))) * ENNReal.ofReal (1/y^2) := by
  have hc : Continuous (fun a : ℝ => a^(2*n-1)) := by fun_prop
  have h : ∀ᵐ a ∂volume.restrict (Ioc (0:ℝ) (√(1/y))), 0 ≤ a^(2*n-1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha using pow_nonneg ha.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Ioc h,
    ← intervalIntegral.integral_of_le (sqrt_nonneg _),integral_pow,
    show 2*n-1+1 = 2*n by omega,zero_pow (by omega : 2*n ≠ 0),sub_zero,
    pow_mul,sq_sqrt (by positivity),← Nat.cast_succ,show (2*n-1).succ = 2*n by omega,
    Nat.cast_mul,Nat.cast_ofNat,one_div,inv_pow]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  have he : y^n = y^(n-2) * y^2 := by rw [← pow_add,Nat.sub_add_cancel hn]
  rw [he]

theorem binary_y_integral {z Y : ℝ} (hz : 0 < z) (hy : z ≤ Y) :
    (∫⁻ y in Ico z Y, ENNReal.ofReal (1/y^2)) = ENNReal.ofReal (1/z-1/Y) := by
  have hc : ContinuousOn (fun y : ℝ => 1/y^2) (Icc z Y) :=
    continuousOn_const.div (continuousOn_id.pow 2) fun y hy => (pow_pos (hz.trans_le hy.1) 2).ne'
  have hn : ∀ᵐ y ∂volume.restrict (Ico z Y), 0 ≤ 1/y^2 :=
    Filter.Eventually.of_forall (fun _ => by positivity)
  have he : (∫ y in z..Y, 1/y^2) = 1/z-1/Y := by
    rw [show (1:ℝ)/z-1/Y = -(1/Y) - -(1/z) by ring]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro y h
      rw [uIcc_of_le hy] at h
      have hh := (hasDerivAt_id' y).inv (hz.trans_le h.1).ne'
      convert hh.neg using 1
      · funext t; simp
      · ring
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hy).mpr hc.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hc.integrableOn_Icc.mono_set Ico_subset_Icc_self) hn,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hy,he]

theorem binary_x_bounds {x : ℝ} (hx : x ∈ Icc (-(1/2):ℝ) (1/2)) :
    0 < √(1-x^2) ∧ √(1-x^2) ≤ 1 := by
  constructor
  · apply sqrt_pos_of_pos
    nlinarith [hx.1,hx.2]
  · exact sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith [sq_nonneg x]⟩

theorem binary_x_integral {Y : ℝ} (hy : 1 ≤ Y) :
    (∫⁻ x in Icc (-(1/2):ℝ) (1/2), ENNReal.ofReal (1/√(1-x^2) - 1/Y)) =
      ENNReal.ofReal (π/3 - 1/Y) := by
  have h : -(1/2:ℝ) ≤ 1/2 := by norm_num
  have hc : ContinuousOn (fun x : ℝ => 1/√(1-x^2)) (Icc (-(1/2):ℝ) (1/2)) :=
    continuousOn_const.div (by fun_prop) fun _ hx => (binary_x_bounds hx).1.ne'
  have hn : ∀ᵐ x ∂volume.restrict (Icc (-(1/2):ℝ) (1/2)), 0 ≤ 1/√(1-x^2) - 1/Y := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    obtain ⟨ha,hb⟩ := binary_x_bounds hx
    exact sub_nonneg.mpr (one_div_le_one_div_of_le ha (hb.trans hy))
  have hi : IntervalIntegrable (fun x : ℝ => 1/√(1-x^2)) volume (-(1/2)) (1/2) := (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr hc.integrableOn_Icc
  have he : (∫ x in -(1/2:ℝ)..1/2, 1/√(1-x^2)) = arcsin (1/2) - arcsin (-(1/2)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
    intro x hx
    rw [uIcc_of_le h] at hx
    exact hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])
  have hs : arcsin (1/2) = π/6 := by
    rw [← sin_pi_div_six,arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (show IntegrableOn (fun x : ℝ => 1/√(1-x^2) - 1/Y) (Icc (-(1/2)) (1/2)) volume from (hc.sub (continuousOn_const (c := 1/Y))).integrableOn_Icc) hn,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_sub hi intervalIntegrable_const,he,arcsin_neg,hs,
    intervalIntegral.integral_const,smul_eq_mul]
  congr 1
  ring

end
end Matrices

namespace Matrices
open Real MeasureTheory Set
open scoped ENNReal
noncomputable section

open scoped Classical in
def binaryRadial (n : ℕ) (Y a x y : ℝ) : ℝ≥0∞ :=
  if x ∈ Icc (-(1/2):ℝ) (1/2) ∧ y ∈ Ico (√(1-x^2)) Y ∧ a ≤ √(1/y) then
    ENNReal.ofReal (a^(2*n-1)) * ENNReal.ofReal (y^(n-2)) else 0

@[fun_prop] theorem measurable_binaryRadial (n : ℕ) (Y : ℝ) :
    Measurable (fun z : ℝ × ℝ × ℝ => binaryRadial n Y z.1 z.2.1 z.2.2) := by
  apply Measurable.ite
  · simp only [Set.mem_Icc,Set.mem_Ico,Set.ofPred_and]
    repeat' first | apply MeasurableSet.inter | exact measurableSet_le (by fun_prop) (by fun_prop) | exact measurableSet_lt (by fun_prop) (by fun_prop)
  · fun_prop
  · exact measurable_const

theorem binary_radial_mass {n : ℕ} (hn : 2 ≤ n) {Y : ℝ} (hy : 1 ≤ Y) :
    (∫⁻ a in Ioi (0:ℝ), ∫⁻ x, ∫⁻ y in Ioi (0:ℝ), binaryRadial n Y a x y) =
      ENNReal.ofReal (1 / (2*(n:ℝ))) * ENNReal.ofReal (π/3 - 1/Y) := by
  classical
  have hm := measurable_binaryRadial n Y
  rw [lintegral_lintegral_swap (f := fun a x => ∫⁻ y in Ioi (0:ℝ), binaryRadial n Y a x y) (by
    exact (hm.comp (show Measurable (fun z : (ℝ × ℝ) × ℝ =>
      (z.1.1,z.1.2,z.2)) by fun_prop)).lintegral_prod_right'.aemeasurable),
    ← binary_x_integral hy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Icc (-(1/2):ℝ) (1/2)
  · obtain ⟨hz,hz'⟩ := binary_x_bounds hx
    rw [Set.indicator_of_mem hx,← binary_y_integral hz (hz'.trans hy),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← Measure.restrict_restrict_of_subset (show Ico (√(1-x^2)) Y ⊆ Ioi (0:ℝ) from
        fun _ h => hz.trans_le h.1),
      ← lintegral_indicator measurableSet_Ico,lintegral_lintegral_swap (f := fun a y => binaryRadial n Y a x y)
        (hm.comp (show Measurable (fun p : ℝ × ℝ => (p.1,x,p.2)) by fun_prop)).aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy'
    by_cases h : y ∈ Ico (√(1-x^2)) Y
    · rw [Set.indicator_of_mem h,← binary_a_integral hn (show 0 < y from hy'),
        ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        ← Measure.restrict_restrict_of_subset (show Ioc (0:ℝ) (√(1/y)) ⊆ Ioi 0 from Ioc_subset_Ioi_self),
        ← lintegral_indicator measurableSet_Ioc]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      simp only [binaryRadial,hx,h,Set.indicator,Set.mem_Ioc,show 0 < a from ha,true_and]
    · simp [binaryRadial,h,Set.indicator_of_notMem]
  · simp only [binaryRadial,hx,Set.indicator_of_notMem hx,false_and,ite_false,lintegral_zero]

end
end Matrices
