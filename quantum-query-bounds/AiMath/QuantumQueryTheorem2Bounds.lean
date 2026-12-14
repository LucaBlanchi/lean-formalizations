module

public import AiMath.QuantumQueryBatchUpper
public import AiMath.QuantumQueryBatchHighProbability

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Filter Topology
open OdlyzkoPoonen

 theorem retainedFraction_one_sub_missing (n q : ℕ) :
    retainedFraction n q=1-missingFraction n q := by
  have hc : Fintype.card (RetainedFourier n q)=(cutoff n q).card := Fintype.card_coe _
  simpa only [retainedFraction,hc] using retainedFraction_eq_one_sub_missing n q

 theorem parallelError_le_worstParallelError (n q : ℕ) (f : Cube n → Bool) :
    parallelError n q f≤worstParallelError n q := by
  apply le_csSup (show BddAbove (Set.range (parallelError n q)) from ⟨1/2,?_⟩)
    (Set.mem_range_self f)
  rintro _ ⟨g,rfl⟩
  exact parallelError_le_half n q g

 theorem parallelError_ratio_upper (n q : ℕ) (f : Cube n → Bool) (hγ : 0<missingFraction n q) :
    parallelError n q f/(missingFraction n q/2) ≤ 1/(1-missingFraction n q) := by
  have hα : 0<1-missingFraction n q := sub_pos.mpr (missingFraction_lt_one n q)
  have hh := parallelError_interrogation_upper n q f
  rw [retainedFraction_one_sub_missing] at hh
  apply (div_le_iff₀ (by positivity : 0<missingFraction n q/2)).mpr
  have he : (1-(1-missingFraction n q))/(2*(1-missingFraction n q)) =
      (1/(1-missingFraction n q))*(missingFraction n q/2) := by field_simp [hα.ne']; ring
  rwa [← he]

 theorem worstParallelError_ratio_upper (n q : ℕ) (hγ : 0<missingFraction n q) :
    worstParallelError n q/(missingFraction n q/2) ≤ 1/(1-missingFraction n q) := by
  have hα : 0<1-missingFraction n q := sub_pos.mpr (missingFraction_lt_one n q)
  have hh := (worstParallelError_upper n q).trans (min_le_right _ _)
  rw [retainedFraction_one_sub_missing] at hh
  apply (div_le_iff₀ (by positivity : 0<missingFraction n q/2)).mpr
  have he : (1-(1-missingFraction n q))/(2*(1-missingFraction n q)) =
      (1/(1-missingFraction n q))*(missingFraction n q/2) := by field_simp [hα.ne']; ring
  rwa [← he]

 theorem exists_not_of_uniformProbability_lt_one {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (E : Ω → Prop) (h : uniformProbability E<1) : ∃ w,¬E w := by
  by_contra hn
  have hall : ∀ w,E w := by
    intro w
    by_contra hE
    exact hn ⟨w,hE⟩
  have he : E=(fun _ => True) := funext (fun w => propext (iff_of_true (hall w) True.intro))
  rw [he,uniformProbability_true] at h
  exact (lt_irrefl (1:ℝ)) h

 theorem worstParallelError_ratio_lower (n q : ℕ) (hγ : 0<missingFraction n q)
    (hgood : uniformProbability (badParallelAverageError n q)<1) :
    1-canonicalRelativeDefect n (missingFraction n q) ≤
      worstParallelError n q/(missingFraction n q/2) := by
  obtain ⟨f,hf⟩ := exists_not_of_uniformProbability_lt_one (badParallelAverageError n q) hgood
  have hl : (missingFraction n q/2)*(1-canonicalRelativeDefect n (missingFraction n q)) ≤
      parallelAverageError n q f := le_of_not_gt hf
  have hh := hl.trans ((parallelAverageError_le_parallelError n q f).trans
    (parallelError_le_worstParallelError n q f))
  apply (le_div_iff₀ (by positivity : 0<missingFraction n q/2)).mpr
  nlinarith

 theorem parallel_ratios_bounds_of_not_bad (n q : ℕ) (f : Cube n → Bool)
    (hγ : 0<missingFraction n q) (hgood : ¬badParallelAverageError n q f) :
    (1-canonicalRelativeDefect n (missingFraction n q) ≤ parallelAverageError n q f/(missingFraction n q/2)) ∧
    (parallelAverageError n q f/(missingFraction n q/2) ≤ parallelError n q f/(missingFraction n q/2)) ∧
    (parallelError n q f/(missingFraction n q/2) ≤ 1/(1-missingFraction n q)) := by
  have hl : (missingFraction n q/2)*(1-canonicalRelativeDefect n (missingFraction n q)) ≤
      parallelAverageError n q f := le_of_not_gt hgood
  refine ⟨?_,?_,parallelError_ratio_upper n q f hγ⟩
  · apply (le_div_iff₀ (by positivity : 0<missingFraction n q/2)).mpr
    nlinarith
  · exact (div_le_div_iff_of_pos_right (by positivity : 0<missingFraction n q/2)).mpr
      (parallelAverageError_le_parallelError n q f)

#print axioms worstParallelError_ratio_lower
end AiMath.Quantum
