module

public import AiMath.LittlewoodMainProbability
public import AiMath.LittlewoodLeastPrimeEquivalent
public import AiMath.LittlewoodRationalIrreducibility
public import AiMath.LittlewoodIntegerSequenceUniqueness

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen Filter
open scoped Classical Topology

/-- The irreducible noncyclotomic factor is interpreted over Q, as in the
introduction. Monicity makes the integer and rational statements equivalent. -/
def HasRationalNoncyclotomicPart (P : ℤ[X]) : Prop :=
  ∃ Φ I : ℤ[X],P=Φ*I ∧ IsCyclotomicProduct Φ ∧ I.Monic ∧
    Irreducible (I.map (Int.castRingHom ℚ)) ∧ ¬HasCyclotomicDivisor I

/-- Exact probability form of Theorem 1.1, retaining common positive
constants for the good event and the entire cyclotomic-part tail. -/
def ManuscriptTheorem11 : Prop :=
  ∃ c C : ℝ,0<c ∧ 0<C ∧
    (∀ n : ℕ,2≤n → 1-C*Real.exp (-c*n/Real.log (n:ℝ)^4)≤
      signProbability n HasRationalNoncyclotomicPart) ∧
    (∀ n L : ℕ,1≤L → L≤n → uniformProbability (fun w : Fin n → Bool =>
      L≤(fullCyclotomicPart (signPolynomial w) (signPolynomial_monic w)).natDegree)≤C*Real.exp (-c*L))

theorem manuscript_theorem_11 : ManuscriptTheorem11 := by
  obtain ⟨c,C,hc,hC,hmain,htail⟩ := theorem_11_probability
  refine ⟨c,C,hc,hC,?_,htail⟩
  intro n hn
  apply (hmain n hn).trans
  apply uniformProbability_mono
  intro w hw
  obtain ⟨Φ,I,hPI,hΦ,hI,hirr,hcyc,_hdeg⟩ := hw
  exact ⟨Φ,I,hPI,hΦ,hI,(IsPrimitive.Int.irreducible_iff_irreducible_map_cast hI.isPrimitive).mp hirr,hcyc⟩

/-- All named main statements, including the introductory irreducibility
limit and the full integer-sequence autocorrelation consequence. The target
contains no supplied bounds, factorization data or asymptotic hypotheses. -/
def LittlewoodManuscriptResults : Prop :=
  ManuscriptTheorem11 ∧ Corollary12Quantitative ∧ Theorem13 ∧
    Tendsto (fun n : ℕ => signProbability n (fun p => Irreducible (p.map (Int.castRingHom ℚ)))) atTop (𝓝 1) ∧
    (∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ n : ℕ,
      uniformProbability (HasIntegerSequenceCompetitor n)≤C*Real.exp (-c*n))

theorem littlewood_manuscript_results : LittlewoodManuscriptResults :=
  ⟨manuscript_theorem_11,corollary_12_quantitative,theorem_13,
    signProbability_rational_irreducible_tendsto_one,integer_sequence_uniqueness_exponential_probability⟩

#print axioms littlewood_manuscript_results
end AiMath.Littlewood
