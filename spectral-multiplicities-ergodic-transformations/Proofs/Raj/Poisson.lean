module
public import Proofs.Raj.Charts
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology
open ComplexConjugate
open scoped RealInnerProductSpace
open Word
variable {ρ : Measure Torus} [IsProbabilityMeasure ρ]
variable {μ ν : Measure Shift} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def layer (ρ : Measure Torus) (q n : ℕ) :=
  ENNReal.ofReal ((n.factorial:ℝ)⁻¹) • (base ρ n).map (freq q)

def chaos (ρ : Measure Torus) (q : ℕ) := Measure.sum (layer ρ q)

variable {q n : ℕ} {𝕜 : Type} [RCLike 𝕜]

def Factors (ρ : Measure Torus) (q : ℕ) (g : Torus → 𝕜) (h : Z → 𝕜) :=
  ∀ n : ℕ, ∀ᵐ z ∂base ρ n, g (freq q z) = ∏ i, h (z i)

variable {g : Torus → 𝕜} {h : Z → 𝕜}

lemma layer_int (hg : Measurable g) (ht : Factors ρ q g h) (n : ℕ) :
    (∫ x, g x ∂layer ρ q n) = (∫ x, h x ∂sym ρ)^n / (n.factorial:𝕜) := by
  rw [layer,integral_smul_measure,integral_map (freq_cont _).measurable.aemeasurable
    hg.aestronglyMeasurable,integral_congr_ae (ht n),base,integral_fintype_prod_eq_pow]
  rw [ENNReal.toReal_ofReal (by positivity),Fintype.card_fin, RCLike.real_smul_eq_coe_mul,
    RCLike.ofReal_inv,RCLike.ofReal_natCast,inv_mul_eq_div]

lemma factors_integrable (hg : Measurable g) (hc : Continuous h) (ht : Factors ρ q g h) :
    Integrable g (chaos ρ q) := by
  apply integrable_sum_measure
  · intro n
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    rw [integrable_map_measure hg.aestronglyMeasurable (freq_cont _).measurable.aemeasurable]
    refine Integrable.congr (f:=fun z : Y n => ∏ i, h (z i)) ?_ ((ht n).mono fun _ he => he.symm)
    exact (show Continuous (fun z : Y n => ∏ i, h (z i)) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · have H : Factors ρ q (fun x => ‖g x‖) (fun x => ‖h x‖) := by
      intro n
      filter_upwards [ht n] with z hz
      rw [hz,norm_prod]
    simp_rw [layer_int hg.norm H]
    exact (NormedSpace.expSeries_div_hasSum_exp (∫ z, ‖h z‖ ∂sym ρ)).summable

lemma poisson (hg : Measurable g) (hc : Continuous h) (ht : Factors ρ q g h) :
    (∫ x, g x ∂chaos ρ q) = NormedSpace.exp (∫ x, h x ∂sym ρ) := by
  rw [chaos,integral_sum_measure (factors_integrable hg hc ht)]
  simp_rw [layer_int hg ht]
  exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq

instance finite_chaos : IsFiniteMeasure (chaos ρ q) := by
  have H : Factors ρ q (fun _ => (1:ℝ)) (fun _ => 1) := by intro n; simp
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).mp
    (factors_integrable measurable_const continuous_const H)

end SpectralMultiplicity.Raj
