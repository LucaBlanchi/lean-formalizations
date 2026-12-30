module
public import Proofs.Raj.Approx

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology

variable {μ : Measure Torus} [IsProbabilityMeasure μ] {N : ℕ} {e : ℝ}

lemma restrict (hd : Fades μ) {K : Set Torus} (hK : MeasurableSet K) : Fades (μ.restrict K) := by
  apply tendsto_order.mpr
  constructor
  · exact fun a ha => Eventually.of_forall fun _ => ha.trans_le (norm_nonneg _)
  intro b hb
  let f := K.indicator (fun _ => (1:ℂ))
  have hi : Integrable f μ := (integrable_const _).indicator hK
  obtain ⟨g,hg,h⟩ := approx hi (show 0 < b/2 by positivity)
  have t := (tendsto_zero_iff_norm_tendsto_zero.mp (span_decay hd g hg))
  filter_upwards [t.eventually (gt_mem_nhds (show 0 < b/2 by positivity))] with n hn
  have est : ‖coeff (μ.restrict K) n - weighted μ g n‖ < b/2 := by
    rw [coeff,← integral_indicator hK,weighted,
      ← integral_sub ((intF μ n).indicator hK) (Wint g n)]
    apply (norm_integral_le_integral_norm _).trans_lt
    apply lt_of_eq_of_lt _ h
    apply integral_congr_ae
    filter_upwards with x
    have H : K.indicator (fun x => fourier n x) x = f x * fourier n x := by
      by_cases hx : x ∈ K <;> simp [f,hx]
    rw [H,← sub_mul,norm_mul,normF,mul_one]
  linarith [norm_sub_norm_le (coeff (μ.restrict K) n) (weighted μ g n)]

lemma diffuse (hd : Fades μ) : NullSingletonClass μ := by
  constructor
  intro x
  have t := restrict hd (measurableSet_singleton x)
  have hc : ∀ n : ℤ, ‖coeff (μ.restrict {x}) n‖ = μ.real {x} := by
    intro n
    rw [coeff,integral_singleton,norm_smul,normF,mul_one,Real.norm_of_nonneg measureReal_nonneg]
  unfold Fades at t
  simp_rw [hc] at t
  exact (ENNReal.toReal_eq_zero_iff _).mp (tendsto_nhds_unique tendsto_const_nhds t)
    |>.resolve_right (measure_ne_top μ _)

end SpectralMultiplicity.Raj
