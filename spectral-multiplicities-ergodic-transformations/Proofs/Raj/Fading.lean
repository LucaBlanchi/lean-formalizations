module
public import Proofs.Raj.Approx

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology

variable {τ : Measure Torus} [IsFiniteMeasure τ]

omit [IsFiniteMeasure τ] in
lemma weighted_int {f : Torus → ℂ} (hi : Integrable f τ) (n : ℤ) :
    Integrable (fun x => f x * fourier n x) τ :=
  hi.mono (hi.1.mul (fourier n).continuous.aestronglyMeasurable)
    (ae_of_all _ fun x => by rw [norm_mul,normF,mul_one])

lemma weighted_decay (hd : Fades τ) {f : Torus → ℂ} (hi : Integrable f τ) :
    Tendsto (weighted τ f) cofinite (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_order.mpr
  constructor
  · exact fun a ha => Eventually.of_forall fun _ => ha.trans_le (norm_nonneg _)
  intro b hb
  obtain ⟨g,hg,h⟩ := approx hi (show 0 < b/2 by positivity)
  have t := (tendsto_zero_iff_norm_tendsto_zero.mp (span_decay hd g hg))
  filter_upwards [t.eventually (gt_mem_nhds (show 0 < b/2 by positivity))] with n hn
  have est : ‖weighted τ f n - weighted τ g n‖ < b/2 := by
    rw [weighted,weighted,← integral_sub (weighted_int hi n) (Wint g n)]
    apply (norm_integral_le_integral_norm _).trans_lt
    apply lt_of_eq_of_lt _ h
    apply integral_congr_ae
    filter_upwards with x
    rw [← sub_mul,norm_mul,normF,mul_one]
  linarith [norm_sub_norm_le (weighted τ f n) (weighted τ g n)]

end SpectralMultiplicity.Raj
