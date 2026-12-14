module

public import AiMath.QuantumAGZClassification
public import AiMath.QuantumAGZReadoutPhysical
public import AiMath.QuantumQuerySingletonComplement

@[expose] public section

namespace AiMath.Quantum

/-- Every non-singleton/non-cosingleton function is exactly computable at
the one-missing-character budget in the actual physical model. -/
theorem quantumError_one_missing_nonNeedle_zero (n : ℕ) (hn : 0<n)
    (f : Cube n → Bool) (hf : ¬IsNeedle f) : quantumError n (n-1) f=0 :=
  readoutComputableInMod2_quantumError_eq_zero f (readout_nonNeedle n hn f hf)

/-- The literal unrestricted optimum of every singleton or cosingleton. -/
theorem quantumError_one_missing_needle_exact (n : ℕ) (hn : 0<n)
    (f : Cube n → Bool) (hf : IsNeedle f) :
    quantumError n (n-1) f=1/(1+((2:ℝ)^n-1)^2) := by
  classical
  obtain ⟨p,b,hf⟩ := (isNeedle_iff_indicator f).mp hf
  cases b with
  | false =>
    have he : f=(fun x=>decide (x=p)) := by
      funext x
      rw [hf]
      by_cases hx : x=p <;> simp [hx]
    rw [he]
    exact quantumError_one_missing_singleton_exact n hn p
  | true =>
    have he : f=(fun x=>decide (x≠p)) := by
      funext x
      rw [hf]
      by_cases hx : x=p <;> simp [hx]
    rw [he]
    exact quantumError_one_missing_cosingleton_exact n hn p

/-- Exact worst-function error for unrestricted q=n−1 physical bit-query
algorithms. No external classification theorem is assumed in this proof. -/
theorem worstQuantumError_one_missing_exact (n : ℕ) (hn : 0<n) :
    worstQuantumError n (n-1)=1/(1+((2:ℝ)^n-1)^2) := by
  classical
  apply le_antisymm _ (worstQuantumError_one_missing_singleton_lower n hn)
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨f,rfl⟩
  by_cases hf : IsNeedle f
  · exact (quantumError_one_missing_needle_exact n hn f hf).le
  · rw [quantumError_one_missing_nonNeedle_zero n hn f hf]
    positivity

#print axioms worstQuantumError_one_missing_exact
end AiMath.Quantum
