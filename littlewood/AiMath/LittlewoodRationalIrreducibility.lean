module

public import AiMath.LittlewoodQualitativeIrreducibility
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen Filter
open scoped Topology Classical

/-- Explicit Gauss-lemma bridge to irreducibility over the rational field,
which is the interpretation in the manuscript. -/
theorem signProbability_rational_irreducible_eq (N : ℕ) :
    signProbability N (fun p => Irreducible (p.map (Int.castRingHom ℚ)))=
      signProbability N (fun p => Irreducible p) := by
  change uniformProbability (fun v : Fin N → Bool =>
    Irreducible ((signPolynomial v).map (Int.castRingHom ℚ)))=
      uniformProbability (fun v : Fin N → Bool => Irreducible (signPolynomial v))
  congr 1
  funext v
  apply propext
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (signPolynomial_monic v).isPrimitive).symm

/-- The probability of rational irreducibility tends to one along the full
sequence of degrees, without any restriction on their arithmetic. -/
theorem signProbability_rational_irreducible_tendsto_one :
    Tendsto (fun N : ℕ => signProbability N
      (fun p => Irreducible (p.map (Int.castRingHom ℚ)))) atTop (𝓝 1) := by
  have he := funext signProbability_rational_irreducible_eq
  rw [he]
  exact signProbability_irreducible_tendsto_one

#print axioms signProbability_rational_irreducible_tendsto_one
end AiMath.Littlewood
