module
public import Proofs.Raj.Nested
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology

lemma limit (S : ℕ → Stage) (h : Antitone (fun i => (S i).K))
    (hf : ∀ i j, i ≤ j → ∀ n, ‖coeff (S j).μ n‖ ≤ ‖coeff (S i).μ n‖ + 2 * err i) :
    ∃ μ : Measure Torus, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ ⋂ i, (S i).K) ∧ Fades μ := by
  let ν : ℕ → ProbabilityMeasure Torus := fun i => ⟨_,(S i).prob⟩
  obtain ⟨μ,φ,hφ,hμ⟩ := CompactSpace.tendsto_subseq ν
  refine ⟨μ,by infer_instance,?_,?_⟩
  · simp only [Set.mem_iInter,ae_all_iff]
    intro i
    have H := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ (S i).closed
    have eq : (fun j => (↑((ν ∘ φ) j) : Measure Torus) (S i).K) =ᶠ[atTop] fun _ => 1 := by
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop i)] with j hj
      change (S (φ j)).μ (S i).K = 1
      obtain ⟨d,hd,hx⟩ := (S (φ j)).inside
      have u : ∀ᵐ x ∂(S (φ j)).μ, x ∈ (S i).K := by
        filter_upwards [hx] with x hx
        exact h hj (hx (mem_closedBall_self hd.le))
      rw [measure_congr (ae_eq_univ.mpr (ae_iff.mp u)),measure_univ]
    rw [limsup_congr eq,limsup_const] at H
    exact ae_iff.mpr (by
      change (μ : Measure Torus) (S i).Kᶜ = 0
      rw [prob_compl_eq_one_sub (S i).closed.measurableSet,tsub_eq_zero_iff_le]
      exact H)
  · have bound (i : ℕ) (n : ℤ) :
        ‖coeff (↑μ) n‖ ≤ ‖coeff (S i).μ n‖ + 2 * err i := by
      have t := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ
        (BoundedContinuousFunction.mkOfCompact (fourier n))
      apply le_of_tendsto t.norm
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop i)] with j hj
      exact hf i _ hj n
    apply tendsto_order.mpr
    constructor
    · exact fun a ha => Eventually.of_forall fun _ => ha.trans_le (norm_nonneg _)
    intro b hb
    have et : Tendsto err atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨i,hi⟩ := (et.eventually (gt_mem_nhds (show 0 < b/4 by positivity))).exists
    filter_upwards [((S i).fades).eventually (gt_mem_nhds (show 0 < b/2 by positivity))] with n hn
    linarith [bound i n]

end SpectralMultiplicity.Raj
