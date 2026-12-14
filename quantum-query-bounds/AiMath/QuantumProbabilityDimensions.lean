module

public import AiMath.QuantumProbabilityHighProbability
public import AiMath.QuantumTailBinomial
public import AiMath.QuantumParallelFourierDimensions

@[expose] public section

namespace AiMath.Quantum
open OdlyzkoPoonen
open scoped Classical

/-- The excluded Fourier dimension is exactly the fair-binomial tail,
including the endpoints q=0 and q≥n. -/
theorem missingFraction_eq_binomialTail (n q : ℕ) :
    missingFraction n q=binomialTail n q := by
  have hsub : uniformProbability (fun S : Finset (Fin n) => q<S.card) = missingFraction n q := by
    unfold uniformProbability missingFraction
    rw [← Fintype.card_subtype]
    let e : {S : Finset (Fin n) // q<S.card} ≃ MissingFourier n q :=
      Equiv.subtypeEquivRight (fun S => by simp [cutoff])
    rw [Fintype.card_congr e]
    simp
  have hword : uniformProbability (fun w : Fin n → Bool => q<trueBitCount w) =
      uniformProbability (fun S : Finset (Fin n) => q<S.card) := by
    have he := uniformProbability_equiv (booleanWordFinsetEquiv n)
      (fun S : Finset (Fin n) => q<S.card)
    exact (tailProbability_fintype_congr _ _ _).trans he
  unfold binomialTail
  exact hsub.symm.trans hword.symm

/-- The matrix and probability blocks use literally the same fourth moment. -/
theorem realFourierKappa_eq_quantumKappa {n : ℕ} (w : Cube n → Bool) :
    realFourierKappa (fun x => fairSign (w x))=quantumKappa w := by
  rfl

#print axioms missingFraction_eq_binomialTail
end AiMath.Quantum
