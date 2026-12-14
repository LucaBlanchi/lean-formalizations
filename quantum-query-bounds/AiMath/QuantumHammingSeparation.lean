module

public import AiMath.QuantumHammingFinalAdaptiveUpper

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

/-- The adaptive half of the manuscript's explicit separation, with the
physical Hamming-weight algorithm supplied by its unconditional construction. -/
theorem symmetricBent_quantumError_tendsto_zero :
    Tendsto (fun n => quantumError n (bentSeparationBudget n)
      (symmetricBentFunction n)) atTop (𝓝 0) :=
  quantumError_tendsto_zero_of_cubeRootUpperBound symmetricBentFunction
    Hamming.symmetricBent_fixed_error_cubeRoot

#print axioms symmetricBent_quantumError_tendsto_zero
end AiMath.Quantum
