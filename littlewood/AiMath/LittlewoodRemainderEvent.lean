module

public import AiMath.LittlewoodCyclotomicRemainder
public import OdlyzkoPoonen.Probability.FiniteEvents

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- A cyclotomic product divisor, with all multiplicities retained. -/
def HasLargeCyclotomicProductDivisor (L : ℕ) (P : ℤ[X]) : Prop :=
  ∃ Φ : ℤ[X], IsCyclotomicProduct Φ ∧ Φ ∣ P ∧ L≤Φ.natDegree

/-- The noncyclotomic part is irreducible and the entire cyclotomic part has
degree below L. This is the good event in the quantitative first theorem. -/
def HasSignIrreducibleNoncyclotomicPartBelow (L : ℕ) (P : ℤ[X]) : Prop :=
  ∃ Φ R : ℤ[X], P=Φ*R ∧ IsCyclotomicProduct Φ ∧ R.Monic ∧ Irreducible R ∧
    ¬HasCyclotomicDivisor R ∧ Φ.natDegree<L

/-- The cyclotomic degree cutoff also excludes the possible unit remainder;
it is not silently discarded after the irreducibility dichotomy. -/
theorem sign_irreducible_noncyclotomic_part_below {N L : ℕ} (v : Fin N → Bool) (hL : L≤N)
    (hcomp : ¬HasIntegralCompetitor N (signPolynomial v))
    (hbad : ¬HasSignedNoncyclotomicReciprocalDivisor (signPolynomial v))
    (htail : ¬HasLargeCyclotomicProductDivisor L (signPolynomial v)) :
    HasSignIrreducibleNoncyclotomicPartBelow L (signPolynomial v) := by
  obtain ⟨Φ,R,hPR,hΦ,hR,hcyc,hRi⟩ := sign_polynomial_cyclotomic_remainder v hcomp hbad
  have hΦlt : Φ.natDegree<L := by
    by_contra hn
    exact htail ⟨Φ,hΦ,⟨R,hPR⟩,by omega⟩
  rcases hRi with hR1 | hirr
  · have he : signPolynomial v=Φ := by simpa only [hR1,mul_one] using hPR
    have hdeg : Φ.natDegree=N := by rw [← he,signPolynomial_natDegree]
    omega
  · exact ⟨Φ,R,hPR,hΦ,hR,hirr,hcyc,hΦlt⟩

/-- Exact finite event inclusion for the first theorem: the three exceptional
probabilities are each added once, before any asymptotic comparison. -/
theorem sign_bad_remainder_probability_le (N L : ℕ) (hL : L≤N) :
    uniformProbability (fun v : Fin N → Bool =>
      ¬HasSignIrreducibleNoncyclotomicPartBelow L (signPolynomial v)) ≤
        uniformProbability (fun v : Fin N → Bool => HasIntegralCompetitor N (signPolynomial v))+
        uniformProbability (fun v : Fin N → Bool => HasSignedNoncyclotomicReciprocalDivisor (signPolynomial v))+
        uniformProbability (fun v : Fin N → Bool => HasLargeCyclotomicProductDivisor L (signPolynomial v)) := by
  let E := fun v : Fin N → Bool => HasIntegralCompetitor N (signPolynomial v)
  let F := fun v : Fin N → Bool => HasSignedNoncyclotomicReciprocalDivisor (signPolynomial v)
  let G := fun v : Fin N → Bool => HasLargeCyclotomicProductDivisor L (signPolynomial v)
  calc
    _ ≤ uniformProbability (fun v => (E v ∨ F v) ∨ G v) := by
      apply uniformProbability_mono
      intro v hv
      by_cases he : E v
      · exact Or.inl (Or.inl he)
      by_cases hf : F v
      · exact Or.inl (Or.inr hf)
      by_cases hg : G v
      · exact Or.inr hg
      exact (hv (sign_irreducible_noncyclotomic_part_below v hL he hf hg)).elim
    _ ≤ uniformProbability (fun v => E v ∨ F v)+uniformProbability G := uniformProbability_or_le_add _ _
    _ ≤ _ := add_le_add (uniformProbability_or_le_add E F) (le_refl _)

#print axioms sign_irreducible_noncyclotomic_part_below
#print axioms sign_bad_remainder_probability_le
end AiMath.Littlewood
