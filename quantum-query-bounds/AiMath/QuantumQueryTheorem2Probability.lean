module

public import AiMath.QuantumQueryTheorem2Bounds

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Filter Topology
open OdlyzkoPoonen

/-- A deterministic relative-error window, tending to zero in the small-tail regime. -/
noncomputable def parallelRelativeDefect (n q : ℕ) : ℝ :=
  max (canonicalRelativeDefect n (missingFraction n q))
    (missingFraction n q/(1-missingFraction n q))

 theorem parallelRelativeDefect_tendsto (q : ℕ → ℕ)
    (hγ : Tendsto (fun n => missingFraction n (q n)) atTop (𝓝 0)) :
    Tendsto (fun n => parallelRelativeDefect n (q n)) atTop (𝓝 0) := by
  have hd := canonicalRelativeDefect_tendsto (fun n => missingFraction n (q n)) hγ
  have hr := hγ.div ((tendsto_const_nhds (x := (1:ℝ))).sub hγ) (by norm_num : (1:ℝ)-0≠0)
  simpa [parallelRelativeDefect] using hd.max hr

 theorem parallel_relative_bounds_of_not_bad (n q : ℕ) (f : Cube n → Bool)
    (hγ : 0<missingFraction n q) (hgood : ¬badParallelAverageError n q f) :
    |parallelAverageError n q f/(missingFraction n q/2)-1|≤parallelRelativeDefect n q ∧
      |parallelError n q f/(missingFraction n q/2)-1|≤parallelRelativeDefect n q := by
  have hb := parallel_ratios_bounds_of_not_bad n q f hγ hgood
  have hd : canonicalRelativeDefect n (missingFraction n q)≤parallelRelativeDefect n q := le_max_left _ _
  have he : missingFraction n q/(1-missingFraction n q)≤parallelRelativeDefect n q := le_max_right _ _
  have hα : 0<1-missingFraction n q := sub_pos.mpr (missingFraction_lt_one n q)
  have hu : 1/(1-missingFraction n q)=1+missingFraction n q/(1-missingFraction n q) := by
    field_simp [hα.ne']
    ring
  rw [hu] at hb
  constructor
  · apply abs_le.mpr
    constructor <;> linarith [hb.1,hb.2.1,hb.2.2]
  · apply abs_le.mpr
    constructor <;> linarith [hb.1,hb.2.1,hb.2.2]

/-- Failure of either physical optimal error to lie in the same shrinking
relative window around γ/2. -/
def badParallelRelativeError (n q : ℕ) (w : Cube n → Bool) : Prop :=
  parallelRelativeDefect n q< |parallelAverageError n q w/(missingFraction n q/2)-1| ∨
    parallelRelativeDefect n q< |parallelError n q w/(missingFraction n q/2)-1|

 theorem badParallelRelativeError_subset (n q : ℕ) (hγ : 0<missingFraction n q)
    (w : Cube n → Bool) (hw : badParallelRelativeError n q w) : badParallelAverageError n q w := by
  by_contra hg
  have hb := parallel_relative_bounds_of_not_bad n q w hγ hg
  rcases hw with hw|hw
  · exact (not_lt_of_ge hb.1) hw
  · exact (not_lt_of_ge hb.2) hw

/-- Theorem 2's simultaneous almost-every-function asymptotic for average-input
and worst-input optimal errors, with an explicit deterministic o(1) window. -/
theorem badParallelRelativeError_probability_tendsto (q : ℕ → ℕ)
    (hqn : ∀ᶠ n in atTop,q n<n)
    (hγ : Tendsto (fun n => missingFraction n (q n)) atTop (𝓝 0)) :
    Tendsto (fun n => uniformProbability (badParallelRelativeError n (q n))) atTop (𝓝 0) := by
  have hg0 : ∀ᶠ n in atTop,0<missingFraction n (q n) := by
    filter_upwards [hqn] with n hn
    rw [missingFraction_eq_binomialTail]
    exact binomialTail_pos hn
  apply squeeze_zero' (Filter.Eventually.of_forall (fun n => uniformProbability_nonneg _)) ?_
    (badParallelAverageError_probability_tendsto q hqn hγ)
  filter_upwards [hg0] with n hn
  exact uniformProbability_mono (badParallelRelativeError_subset n (q n) hn)

/-- The usual fixed-tolerance form of the same relative convergence in
probability, for both optimal errors simultaneously. -/
theorem parallel_relative_error_probability_tendsto (q : ℕ → ℕ)
    (hqn : ∀ᶠ n in atTop,q n<n)
    (hγ : Tendsto (fun n => missingFraction n (q n)) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0<δ) :
    Tendsto (fun n => uniformProbability (fun w : Cube n → Bool =>
      δ< |parallelAverageError n (q n) w/(missingFraction n (q n)/2)-1| ∨
        δ< |parallelError n (q n) w/(missingFraction n (q n)/2)-1|)) atTop (𝓝 0) := by
  have hd : ∀ᶠ n in atTop,parallelRelativeDefect n (q n)≤δ := by
    filter_upwards [(parallelRelativeDefect_tendsto q hγ).eventually (gt_mem_nhds hδ)] with n hn
    exact hn.le
  apply squeeze_zero' (Filter.Eventually.of_forall (fun n => uniformProbability_nonneg _)) ?_
    (badParallelRelativeError_probability_tendsto q hqn hγ)
  filter_upwards [hd] with n hn
  apply uniformProbability_mono
  intro w hw
  rcases hw with hw|hw
  · exact Or.inl (hn.trans_lt hw)
  · exact Or.inr (hn.trans_lt hw)

#print axioms badParallelRelativeError_probability_tendsto
#print axioms parallel_relative_error_probability_tendsto
end AiMath.Quantum
