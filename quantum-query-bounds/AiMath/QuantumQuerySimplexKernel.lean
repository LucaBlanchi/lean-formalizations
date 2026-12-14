module

public import AiMath.QuantumQuerySingletonMissingCharacter
public import AiMath.QuantumQueryWalshSubsetProjection

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

/-- Removing the full-parity character is exactly a rank-one complement. -/
theorem cutoff_one_missing_kernel (n : ℕ) (hn : 0<n) (x y : Cube n) :
    cutoffMatrix n (n-1) x y=(1:Matrix (Cube n) (Cube n) ℝ) x y-
      ((2:ℝ)^n)⁻¹*(walsh Finset.univ x*walsh Finset.univ y) := by
  have hf := walshSubsetProjection_kernel
    (Finset.univ : Finset (Finset (Fin n))) x y
  rw [walshSubsetProjection_full] at hf
  have hs := Finset.sum_erase_add (Finset.univ : Finset (Finset (Fin n)))
    (fun S=>walsh S x*walsh S y) (Finset.mem_univ Finset.univ)
  have hm := congrArg (fun t : ℝ=>((2:ℝ)^n)⁻¹*t) hs
  simp only [mul_add] at hm
  rw [←walshSubsetProjection_cutoff,walshSubsetProjection_kernel,cutoff_one_missing n hn]
  linarith

#print axioms cutoff_one_missing_kernel
end AiMath.Quantum
