module
public import Proofs.Raj.Mixture
public import Proofs.Raj.Cuts

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology
open ComplexConjugate

variable {b : ℝ} {ν : ProbabilityMeasure PairSpace} {M : ℕ → ProbabilityMeasure PairSpace}

lemma rect (ht : Tendsto M atTop (𝓝 ν)) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (he : (ν:Measure PairSpace) = law2 b) (x y : ℝ) :
    Tendsto (fun m => (M m : Measure PairSpace).real (below x ×ˢ below y)) atTop
      (𝓝 (b * uniform.real (below x ∩ below y) +
        (1-b) * (uniform.real (below x) * uniform.real (below y)))) := by
  rw [← mass_law hb _ _ (below_meas _) (below_meas _), ← he]
  apply ENNReal.tendsto_toReal (measure_ne_top _ _) |>.comp
  apply ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht
  have nul (z : ℝ) : uniform (frontier (below z)) = 0 :=
    measure_mono_null (frontier_le_subset_eq cont_coord continuous_const) (coord_null _ z)
  rw [he,frontier_prod_eq]
  apply measure_union_null
  · rw [law2,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
      Measure.map_apply mdi (isClosed_closure.measurableSet.prod isClosed_frontier.measurableSet),
      Measure.prod_prod,measure_mono_null (show diag ⁻¹' (closure (below x) ×ˢ frontier (below y)) ⊆ frontier (below y) from
        fun z hz => hz.2) (nul y),nul y]
    simp
  · rw [law2,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
      Measure.map_apply mdi (isClosed_frontier.measurableSet.prod isClosed_closure.measurableSet),
      Measure.prod_prod,measure_mono_null (show diag ⁻¹' (frontier (below x) ×ˢ closure (below y)) ⊆ frontier (below x) from
        fun z hz => hz.1) (nul x),nul x]
    simp

lemma box_change {X : Type} [MeasurableSpace X] (π : Measure X) [IsFiniteMeasure π]
    {A B C D : Set X} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hc : MeasurableSet C) (hd : MeasurableSet D)
    (hl : A ⊆ C ∨ C ⊆ A) (hr : B ⊆ D ∨ D ⊆ B) :
    |π.real (A ∩ B) - π.real (C ∩ D)| ≤ |π.real A - π.real C| + |π.real B - π.real D| := by
  have aux {a c : Set X} (b : Set X) (h : a ⊆ c) (hm : MeasurableSet a) :
      π.real (c ∩ b) - π.real (a ∩ b) ≤ π.real c - π.real a := by
    have H := measureReal_mono (μ:=π) (show (c ∩ b) \ a ⊆ c \ a from
      fun _ h => ⟨h.1.1,h.2⟩)
    have q := measureReal_inter_add_sdiff (μ:=π) (s:=c ∩ b) hm
    rw [measureReal_sdiff h hm] at H
    rw [show (c ∩ b) ∩ a = a ∩ b from by grind] at q
    linarith
  have claim {a c : Set X} (b : Set X) (h : a ⊆ c ∨ c ⊆ a)
      (hm : MeasurableSet a) (hn : MeasurableSet c) :
      |π.real (a ∩ b) - π.real (c ∩ b)| ≤ |π.real a - π.real c| := by
    rcases h with h | h
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (measureReal_mono (Set.inter_subset_inter h Set.Subset.rfl)
        (μ:=π))),abs_sub_comm (π.real a)]
      exact (aux b h hm).trans (le_abs_self _)
    · rw [abs_of_nonneg (sub_nonneg.mpr (measureReal_mono (Set.inter_subset_inter h Set.Subset.rfl)
        (μ:=π)))]
      exact (aux b h hn).trans (le_abs_self _)
  have e := claim C hr hb hd
  rw [Set.inter_comm B,Set.inter_comm D] at e
  exact (abs_sub_le _ (π.real (C ∩ B)) _).trans (add_le_add (claim B hl ha hc) e)

end SpectralMultiplicity.Raj
