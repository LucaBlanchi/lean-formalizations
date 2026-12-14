module

public import AiMath.QuantumSOSZero
public import AiMath.QuantumRestrictedSOSTail

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators

/-- Theorem 3: the literal worst-function SOS approximation error, its
attained dual maximum, and both finite tail bounds, including an empty tail.
The complex low-degree cone correspondence is `fourier_complexSOS_iff`. -/
theorem quantum_theorem_three (n q : ℕ) :
    ∃ l∈normalizedSOSDual (LinearMap.range (cutoffMatrix n q).mulVecLin),
      worstSOSError (LinearMap.range (cutoffMatrix n q).mulVecLin)=negativeMass l ∧
      (∀ a∈normalizedSOSDual (LinearMap.range (cutoffMatrix n q).mulVecLin),
        negativeMass a≤negativeMass l) ∧
      (missingFraction n q)^2/32≤
        worstSOSError (LinearMap.range (cutoffMatrix n q).mulVecLin) ∧
      worstSOSError (LinearMap.range (cutoffMatrix n q).mulVecLin)≤
        min (1/2) ((missingFraction n q)^2/
          ((missingFraction n q)^2+(1-missingFraction n q)^2)) := by
  obtain ⟨l,hl,heq,hmax⟩ := quantum_sos_dual_formula n q
  refine ⟨l,hl,heq,hmax,?_,quantum_sos_upper n q⟩
  rw [missingFraction_eq_binomialTail]
  exact quantum_sos_lower_binomialTail n q

#print axioms quantum_theorem_three
end AiMath.Quantum
