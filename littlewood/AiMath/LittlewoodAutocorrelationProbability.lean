module

public import AiMath.LittlewoodAutocorrelationCompetitor
public import AiMath.LittlewoodTheorem13

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- The probability statement for all n+1 independent sign entries, against
arbitrary integer coefficient windows of the same length. -/
theorem aperiodic_competitor_exponential_probability :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ n : ℕ,
      uniformProbability (fun w : Fin (n+1) → Bool =>
        HasAperiodicCompetitor n (fullSignPolynomial w))≤C*Real.exp (-c*n) := by
  obtain ⟨c,C,hc,hC,hbound⟩ := integral_competitor_exponential_probability
  refine ⟨c,C,hc,hC,?_⟩
  intro n
  have hscalar : ∀ s P,HasAperiodicCompetitor n (Polynomial.C (sign s)*P) ↔ HasAperiodicCompetitor n P := by
    intro s P
    cases s <;> simp [sign,hasAperiodicCompetitor_neg]
  rw [uniformProbability_fullSign_eq n (HasAperiodicCompetitor n) hscalar]
  apply le_trans (uniformProbability_mono (fun w hw => ?_)) (hbound n)
  exact aperiodic_competitor_implies_integral_competitor (signPolynomial_monic w)
    (signPolynomial_natDegree w) (signPolynomial_constant_sign w) hw

#print axioms aperiodic_competitor_exponential_probability
end AiMath.Littlewood
