module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Independence.CharacteristicFunction
public import AiMath.QuantumProbabilityUniformMeasure
public import Mathlib.Probability.CentralLimitTheorem

@[expose] public section

namespace AiMath.Quantum
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

/-- Independent coordinate transforms under the actual uniform word measure. -/
theorem fairWordMeasure_indep (n : ℕ) (f : Bool → ℝ) :
    iIndepFun (fun i : Fin n => fun w : Fin n → Bool => f (w i)) (fairWordMeasure n) := by
  rw [fairWordMeasure_eq_pi]
  exact iIndepFun_pi (X:=fun _ : Fin n => f)
    (fun _ => (measurable_of_countable f).aemeasurable)

theorem fairWordMeasure_coordinate_map {n : ℕ} (i : Fin n) (f : Bool → ℝ) :
    (fairWordMeasure n).map (fun w : Fin n → Bool => f (w i)) = fairBitMeasure.map f := by
  rw [fairWordMeasure_eq_pi]
  rw [show (fun w : Fin n → Bool => f (w i))=f ∘ (fun w => w i) from rfl,
    ← Measure.map_map (measurable_of_countable f) (measurable_pi_apply i)]
  rw [(measurePreserving_eval (fun _ : Fin n => fairBitMeasure) i).map_eq]

theorem fairWordMeasure_charFun_sum (n : ℕ) (f : Bool → ℝ) (t : ℝ) :
    charFun ((fairWordMeasure n).map (fun w => ∑ i, f (w i))) t =
      (charFun (fairBitMeasure.map f) t)^n := by
  have h := (fairWordMeasure_indep n f).charFun_map_fun_sum_eq_prod
    (fun i : Fin n => (measurable_of_countable (fun w : Fin n → Bool => f (w i))).aemeasurable)
  have ht := congrFun h t
  simpa only [Finset.prod_apply, fairWordMeasure_coordinate_map,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] using ht

noncomputable def normalizedWordSum (f : Bool → ℝ) (n : ℕ) (w : Fin n → Bool) : ℝ :=
  (Real.sqrt (n:ℝ))⁻¹*∑ i, f (w i)

noncomputable def normalizedWordLaw (f : Bool → ℝ) (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(fairWordMeasure n).map (normalizedWordSum f n), inferInstance⟩

noncomputable def standardNormalLaw : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 1, inferInstance⟩

theorem normalizedWordLaw_charFun (n : ℕ) (f : Bool → ℝ) (t : ℝ) :
    charFun (normalizedWordLaw f n) t =
      (charFun (fairBitMeasure.map f) ((Real.sqrt (n:ℝ))⁻¹*t))^n := by
  change charFun ((fairWordMeasure n).map (fun w => (Real.sqrt (n:ℝ))⁻¹*∑ i, f (w i))) t = _
  rw [charFun_map_mul_comp (measurable_of_countable (fun w : Fin n → Bool => ∑ i, f (w i))).aemeasurable]
  exact fairWordMeasure_charFun_sum n f _

/-- Finite-word CLT derived from the exact characteristic function and
Mathlib's proved centered/variance-one characteristic-function limit. -/
theorem normalizedWordLaw_tendsto (f : Bool → ℝ)
    (h0 : ∫ b, f b ∂fairBitMeasure=0) (h1 : ∫ b, f b^2 ∂fairBitMeasure=1) :
    Filter.Tendsto (normalizedWordLaw f) Filter.atTop (nhds standardNormalLaw) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  simp_rw [normalizedWordLaw_charFun]
  have h := tendsto_charFun_inv_sqrt_mul_pow (measurable_of_countable f).aemeasurable h0 h1 t
  simpa [standardNormalLaw, charFun_gaussianReal, neg_div] using h

#print axioms normalizedWordLaw_tendsto
end AiMath.Quantum
