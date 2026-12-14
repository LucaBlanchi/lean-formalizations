module

public import AiMath.LittlewoodAutocorrelationProbability
public import AiMath.LittlewoodSequenceCoordinates

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- The abstract's event in integer-array coordinates: arbitrary integral
competitors, all nonnegative aperiodic lags, and precisely sign and reversal
as the excluded trivial symmetries. -/
def HasIntegerSequenceCompetitor (n : ℕ) (w : Fin (n+1) → Bool) : Prop :=
  ∃ z : Fin (n+1) → ℤ,
    (∀ k : ℕ,k≤n → aperiodicCorrelation n (ofFn (n+1) z) k=
      aperiodicCorrelation n (fullSignPolynomial w) k) ∧
    z≠(fun i => sign (w i)) ∧ z≠(fun i => -sign (w i)) ∧
    z≠(fun i => sign (w i.rev)) ∧ z≠(fun i => -sign (w i.rev))

theorem integerSequenceCompetitor_implies_aperiodic {n : ℕ} (w : Fin (n+1) → Bool)
    (h : HasIntegerSequenceCompetitor n w) : HasAperiodicCompetitor n (fullSignPolynomial w) := by
  obtain ⟨z,hcorr,h₁,h₂,h₃,h₄⟩ := h
  have hdeg : (ofFn (n+1) z).natDegree≤n := Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) z)
  refine ⟨ofFn (n+1) z,hdeg,hcorr,?_,?_,?_,?_⟩
  · intro he
    exact h₁ (injective_ofFn (n+1) he)
  · intro he
    apply h₂
    apply injective_ofFn (n+1)
    rw [ofFn_neg_window]
    exact he
  · intro he
    apply h₃
    apply injective_ofFn (n+1)
    rw [← reflect_ofFn_window n (fun i => sign (w i))]
    exact he
  · intro he
    apply h₄
    apply injective_ofFn (n+1)
    rw [ofFn_neg_window,← reflect_ofFn_window n (fun i => sign (w i))]
    exact he

/-- The claimed answer concerning arbitrary integer sequences of length
n+1, on the full sample space of n+1 independent fair signs. -/
theorem integer_sequence_uniqueness_exponential_probability :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ n : ℕ,
      uniformProbability (HasIntegerSequenceCompetitor n)≤C*Real.exp (-c*n) := by
  obtain ⟨c,C,hc,hC,hbound⟩ := aperiodic_competitor_exponential_probability
  refine ⟨c,C,hc,hC,?_⟩
  intro n
  exact (uniformProbability_mono (fun w hw => integerSequenceCompetitor_implies_aperiodic w hw)).trans (hbound n)

#print axioms integer_sequence_uniqueness_exponential_probability
end AiMath.Littlewood
