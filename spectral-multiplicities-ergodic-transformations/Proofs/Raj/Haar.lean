module
public import Proofs.Carriers
public import Mathlib.Dynamics.Ergodic.AddCircle
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology

abbrev haar : Measure Torus := volume
instance prob : IsProbabilityMeasure haar := ⟨by simp [haar,AddCircle.measure_univ]⟩

def coeff (μ : Measure Torus) (n : ℤ) := ∫ x, fourier n x ∂μ

lemma normF (n : ℤ) (x : Torus) : ‖fourier n x‖ = 1 := Circle.norm_coe _

lemma intF (μ : Measure Torus) [IsFiniteMeasure μ] (n : ℤ) :
    Integrable (fun x : Torus => fourier n x) μ :=
  (fourier n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma coeff_one (μ : Measure Torus) [IsProbabilityMeasure μ] (n : ℤ) : ‖coeff μ n‖ ≤ 1 := by
  apply (norm_integral_le_integral_norm _).trans
  simp

lemma volume_le (x : Torus) {d : ℝ} (hd : 0 ≤ d) :
    haar.real (closedBall x d) ≤ 2*d := by
  rw [Measure.real,haar,volume_closedBall,ENNReal.toReal_ofReal (by positivity)]
  exact min_le_right _ _

def hat (r : ℝ) (x : Torus) : ℝ := max 0 (r - ‖x‖)
def weight (r : ℝ) := ∫ x, hat r x ∂haar

@[fun_prop] lemma cont (r : ℝ) : Continuous (hat r) := by unfold hat; fun_prop

lemma ihat (r : ℝ) : Integrable (hat r) haar :=
  (cont r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma mass {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) : r^2/2 ≤ weight r := by
  have h := integral_mono ((integrable_const (r/2)).indicator
    (measurableSet_closedBall (x:=(0 : Torus)) (ε:=r/2))) (ihat r) (by
      intro x
      rw [Set.indicator]
      split
      · next h => simp only [mem_closedBall,dist_zero_right] at h; exact le_max_of_le_right (by linarith)
      · exact le_max_left _ _)
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,Measure.real,haar,
    volume_closedBall,show 2*(r/2)=r by ring,min_eq_right hr',ENNReal.toReal_ofReal hr.le,
    smul_eq_mul] at h
  unfold weight haar
  nlinarith

lemma half (n : ℤ) (hn : n ≠ 0) : ‖(↑((1:ℝ)/2/n) : Torus)‖ ≤ 1/|(n:ℝ)| := by
  have h : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |n| by have := abs_pos.mpr hn; omega)
  rw [(norm_coe_eq_abs_iff 1 one_ne_zero).mpr,abs_div,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  · gcongr; norm_num
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<1/2),abs_one]
  exact div_le_self (by norm_num) h


def amplitude (r : ℝ) (n : ℤ) := ∫ x, (hat r x : ℂ) * fourier n x ∂haar

lemma smooth_int {E : Type} [NormedAddCommGroup E] {f : Torus → E}
    (h : Continuous f) : Integrable f haar :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma amp_le (r : ℝ) (n : ℤ) : ‖amplitude r n‖ ≤ weight r := by
  apply (norm_integral_le_integral_norm _).trans
  have e (x : Torus) : 0 ≤ hat r x := le_max_left _ _
  simp only [norm_mul, normF,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (e _)]
  exact le_rfl

lemma amp_high (r : ℝ) {n : ℤ} (hn : n ≠ 0) : 2*‖amplitude r n‖ ≤ 1/|(n:ℝ)| := by
  let a : Torus := ↑((1:ℝ)/2/n)
  let f (x : Torus) := (hat r x : ℂ)*fourier n x
  have hc : Continuous f := by unfold f; fun_prop
  have eq : amplitude r n + amplitude r n = ∫ x, f x + f (x+a) ∂haar := by
    rw [integral_add (smooth_int hc) (smooth_int (f:=fun x => f (x+a)) (by fun_prop)),
      integral_add_right_eq_self]; rfl
  have point (x : Torus) : ‖f x + f (x+a)‖ ≤ 1/|(n:ℝ)| := by
    unfold f
    rw [fourier_add_half_inv_index hn zero_lt_one, mul_neg,← sub_eq_add_neg, ← sub_mul,
      norm_mul,normF,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have h := abs_norm_sub_norm_le x (x+a)
    rw [show x-(x+a) = -a by abel,norm_neg] at h
    apply le_trans _ (half n hn)
    apply abs_le.mpr
    have := abs_le.mp h
    unfold hat
    constructor <;> grind
  have h := norm_integral_le_of_norm_le_const (μ:=haar) (ae_of_all _ point)
  rw [← eq, ← two_smul ℝ,norm_smul] at h
  simpa using h

/- Smooth one empirical distribution with the same triangular kernel at all points. -/
variable {N : ℕ}

def density (s : Fin N → Torus) (r : ℝ) (x : Torus) :=
  (↑N * weight r)⁻¹ * ∑ i, hat r (x - s i)

def smooth (s : Fin N → Torus) (r : ℝ) : Measure Torus :=
  haar.withDensity fun x => ENNReal.ofReal (density s r x)

@[fun_prop] lemma density_cont (s : Fin N → Torus) (r : ℝ) : Continuous (density s r) := by
  unfold density
  fun_prop

lemma density_pos (s : Fin N → Torus) (r : ℝ) (x : Torus) : 0 ≤ density s r x := by
  have hw : 0 ≤ weight r := integral_nonneg fun _ => le_max_left _ _
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => le_max_left _ _)

lemma smooth_prob (s : Fin N → Torus) (hn : 0 < N) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    IsProbabilityMeasure (smooth s r) := by
  have hw : 0 < weight r := lt_of_lt_of_le (by positivity) (mass hr hr')
  have eq (z : Torus) : ∫ x, hat r (x-z) ∂haar = weight r := by
    simp only [sub_eq_add_neg,integral_add_right_eq_self,weight]
  constructor
  rw [smooth,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (smooth_int (density_cont s r))
      (ae_of_all _ (density_pos s r))]
  unfold density
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => smooth_int (by fun_prop))]
  simp only [eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel₀ (by positivity :
    (N : ℝ) * weight r ≠ 0),ENNReal.ofReal_one]

lemma smooth_bound (s : Fin N → Torus) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ smooth s r ≤ ENNReal.ofReal C • haar := by
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image (density_cont s r).continuousOn
  refine ⟨max C 1,by positivity,?_⟩
  apply Measure.le_iff.mpr
  intro t ht
  rw [smooth,withDensity_apply _ ht,Measure.smul_apply,smul_eq_mul]
  have h : (fun x => ENNReal.ofReal (density s r x)) ≤ fun _ => ENNReal.ofReal (max C 1) :=
    fun x => ENNReal.ofReal_le_ofReal ((hC (Set.mem_image_of_mem _ (Set.mem_univ x))).trans (le_max_left _ _))
  exact (lintegral_mono h).trans (by simp)

lemma support_smooth (s : Fin N → Torus) (r : ℝ) :
    ∀ᵐ x ∂smooth s r, ∃ i, dist x (s i) ≤ r := by
  apply (ae_withDensity_iff (density_cont s r).measurable.ennreal_ofReal).mpr
  filter_upwards with x hx
  by_contra he
  apply hx
  have hz (i) : hat r (x-s i) = 0 := max_eq_left (sub_nonpos.mpr (by
    rw [← dist_eq_norm]; exact le_of_not_ge (fun h => he ⟨i,h⟩)))
  simp [density,hz]



def emp (s : Fin N → Torus) (n : ℤ) := (N:ℂ)⁻¹ * ∑ i, fourier n (s i)

lemma emp_norm (s : Fin N → Torus) (n : ℤ) : ‖emp s n‖ ≤ 1 := by
  rw [emp,norm_mul,norm_inv,Complex.norm_natCast]
  have h : ‖∑ i, fourier n (s i)‖ ≤ (N:ℝ) :=
    (norm_sum_le _ _).trans (by simp)
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (by by_cases hn : N = 0 <;> simp [hn])

lemma coeff_smooth (s : Fin N → Torus) (r : ℝ) (n : ℤ) :
    coeff (smooth s r) n = (weight r : ℂ)⁻¹ * amplitude r n * emp s n := by
  have shift (z : Torus) :
      ∫ x, (hat r (x-z) : ℂ) * fourier n x ∂haar = amplitude r n * fourier n z := by
    rw [← integral_add_right_eq_self (fun x => (hat r (x-z) : ℂ)*fourier n x) z]
    have e (x : Torus) : fourier n (x+z) = fourier n x * fourier n z := by
      rw [fourier_apply,zsmul_add,toCircle_add,Circle.coe_mul];rfl
    simp only [add_sub_cancel_right,e, ← mul_assoc,integral_mul_const,amplitude]
  rw [coeff,smooth,integral_withDensity_eq_integral_toReal_smul
    (density_cont s r).measurable.ennreal_ofReal]
  simp only [ENNReal.toReal_ofReal (density_pos s r _)]
  simp only [Complex.real_smul,density,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum,mul_assoc,sum_mul,integral_const_mul]
  rw [integral_finsetSum _ (fun i _ => smooth_int (by fun_prop))]
  simp only [shift,← mul_sum,emp,mul_inv]
  ring
  exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

lemma coeff_low (s : Fin N → Torus) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (n : ℤ) :
    ‖coeff (smooth s r) n‖ ≤ ‖emp s n‖ := by
  have hw : 0 < weight r := lt_of_lt_of_le (by positivity) (mass hr hr')
  rw [coeff_smooth,norm_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact (inv_mul_le_iff₀ hw).mpr (by simpa using amp_le r n)

lemma coeff_high (s : Fin N → Torus) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    {n : ℤ} (hn : n ≠ 0) : ‖coeff (smooth s r) n‖ ≤ 1/(|(n:ℝ)| * r^2) := by
  have hw : 0 < weight r := lt_of_lt_of_le (by positivity) (mass hr hr')
  rw [coeff_smooth,norm_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw]
  apply (mul_le_of_le_one_right (by positivity) (emp_norm s n)).trans
  rw [inv_mul_le_iff₀ hw]
  apply le_trans _ (mul_le_mul_of_nonneg_right (mass hr hr') (by positivity))
  rw [show r^2/2*(1/(|(n:ℝ)| * r^2))= 1/|(n:ℝ)|/2 by field_simp]
  linarith [amp_high r hn]

end SpectralMultiplicity.Raj
