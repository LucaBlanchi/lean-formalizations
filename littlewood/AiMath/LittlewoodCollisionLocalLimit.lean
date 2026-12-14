module

public import AiMath.LittlewoodCollisionVectorProbability
public import OdlyzkoPoonen.Probability.PeriodicBernoulliIntegral
public import OdlyzkoPoonen.Analysis.LatticeGaussianLeadingTerm

@[expose] public section

namespace AiMath.Littlewood
noncomputable section
open Polynomial OdlyzkoPoonen MeasureTheory Filter Asymptotics
open scoped BigOperators Topology Classical

def collisionAmplitude (d r : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  finiteCharacterAmplitude (fun w : Fin ((d+1)*r) → Bool =>
    ∑ i,bitValue (w i) • collisionPeriod d (i.val+1))

theorem collisionAmplitude_zero (d r : ℕ) : collisionAmplitude d r 0=1 :=
  finiteCharacterAmplitude_zero _

/-- Exact Fourier integral. The residual block is arbitrary; choosing r=0,1
will cover both parities of the number of trials. -/
theorem collisionProbability_periodic_integral (d k r : ℕ) :
    primeCollisionMass (d+1) (2*k+r)=
      ∫ x in unitFourierCube (Fin d),collisionAmplitude d r x*
        cosineSquareProduct (fun i : Fin (d+1) =>
          Real.pi • integerLinearForm (collisionVector d i)) x^k := by
  rw [← uniformProbability_collision_vector_zero]
  unfold collisionBitSum
  have hlen : (d+1)*(2*k+r)=2*(d+1)*k+(d+1)*r := by ring
  rw [hlen]
  have hv (i : Fin (d+1)) : collisionPeriod d i.val=collisionVector d i := by
    simp only [collisionPeriod,Nat.mod_eq_of_lt i.isLt]
  have h := uniformProbability_periodic_bit_vector_zero (0 : Fin d → ℤ) (collisionPeriod d)
    (by omega : 0<d+1) (collisionPeriod_periodic d) (collisionPeriod_sum d) k ((d+1)*r)
  simpa only [zero_add,hv,collisionAmplitude] using h

/-- Gaussian leading term with an error one full inverse power smaller,
separately for every fixed residual block. No local-limit assertion is an
input: the general analytic lattice theorem supplies the proved remainder. -/
theorem collision_local_limit_block (d r : ℕ) :
    (fun k : ℕ => primeCollisionMass (d+1) (2*k+r)-
      (k:ℝ)^(-(d:ℝ)/2)*(Real.pi^(-(d:ℝ)/2)/Real.sqrt ((d:ℝ)+1)))=O[atTop]
      (fun k : ℕ => (k:ℝ)^(-(d:ℝ)/2-1)) := by
  have h := lattice_cosine_integral_leading_term (collisionVector d) (collisionBasisEmbedding d)
    (by
      intro i
      ext j
      rw [collisionVector_basis]
      by_cases hj : j=i <;> simp [Pi.single_apply,hj]) (h:=collisionAmplitude d r)
    (finiteCharacterAmplitude_continuous _) (finiteCharacterAmplitude_analyticAt _ 0)
  simpa only [← collisionProbability_periodic_integral,collisionAmplitude_zero,mul_one,
    Fintype.card_fin,collisionGaussianVolume] using h

#print axioms collision_local_limit_block
end
end AiMath.Littlewood
