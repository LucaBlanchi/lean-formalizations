module

public import AiMath.QuantumQueryUniformStates

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators

/-- The actual normalized Walsh transform of the queried uniform subset state. -/
noncomputable def realInterrogationOutput (n q : ℕ) (x y : Cube n) : ℝ :=
  (Real.sqrt ((2:ℝ)^n))⁻¹ * ∑ S : Finset (Fin n),
    walsh S y*(walsh S x*uniformSubsetCoefficient n q S)

/-- Exact projection-column identification, retaining both normalization factors. -/
theorem realInterrogationOutput_projection (n q : ℕ) (x y : Cube n) :
    realInterrogationOutput n q x y =
      (Real.sqrt ((2:ℝ)^n) / Real.sqrt ((cutoff n q).card : ℝ))*cutoffKernel n q y x := by
  have hN : (0:ℝ)<(2:ℝ)^n := by positivity
  have hN0 : (2:ℝ)^n ≠ 0 := hN.ne'
  have hs : (Real.sqrt ((2:ℝ)^n))^2 = (2:ℝ)^n := Real.sq_sqrt hN.le
  have hs0 : Real.sqrt ((2:ℝ)^n) ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  have hm : (0:ℝ)<(cutoff n q).card := by exact_mod_cast (cutoff_nonempty n q).card_pos
  have hm0 : Real.sqrt ((cutoff n q).card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  have hsum : (∑ S : Finset (Fin n),walsh S y*(walsh S x*uniformSubsetCoefficient n q S)) =
      (Real.sqrt ((cutoff n q).card : ℝ))⁻¹ * ∑ S ∈ cutoff n q,walsh S y*walsh S x := by
    simp only [uniformSubsetCoefficient,mul_ite,mul_zero]
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    ring
  have hscale : (Real.sqrt ((2:ℝ)^n))⁻¹ = Real.sqrt ((2:ℝ)^n) / (2:ℝ)^n := by
    field_simp
    nlinarith [hs]
  rw [realInterrogationOutput,hsum,cutoffKernel,hscale]
  ring

 theorem realInterrogationOutput_projection_normalized (n q : ℕ) (x y : Cube n) :
    realInterrogationOutput n q x y =
      cutoffKernel n q y x / Real.sqrt ((cutoff n q).card / (2:ℝ)^n) := by
  have hN : Real.sqrt ((2:ℝ)^n) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hm : (0:ℝ)<(cutoff n q).card := by exact_mod_cast (cutoff_nonempty n q).card_pos
  have hM : Real.sqrt ((cutoff n q).card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  rw [realInterrogationOutput_projection,Real.sqrt_div (by positivity)]
  field_simp

#print axioms realInterrogationOutput_projection_normalized
end AiMath.Quantum
