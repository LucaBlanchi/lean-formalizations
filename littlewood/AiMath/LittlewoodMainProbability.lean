module

public import AiMath.LittlewoodTheorem11
public import OdlyzkoPoonen.Probability.EventComplement

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- The entire cyclotomic factor, with multiplicity, selected from the full
factorization whose remainder has no cyclotomic divisor. -/
noncomputable def fullCyclotomicPart (P : ℤ[X]) (hP : P.Monic) : ℤ[X] :=
  Classical.choose (exists_cyclotomic_factorization hP)

theorem fullCyclotomicPart_spec (P : ℤ[X]) (hP : P.Monic) :
    ∃ R : ℤ[X], P=fullCyclotomicPart P hP*R ∧ IsCyclotomicProduct (fullCyclotomicPart P hP) ∧
      R.Monic ∧ ¬HasCyclotomicDivisor R :=
  Classical.choose_spec (exists_cyclotomic_factorization hP)

/-- The probability formulation and full cyclotomic-part tail of manuscript
Theorem 1.1, with the same absolute constants for both conclusions. -/
theorem theorem_11_probability : ∃ c C : ℝ, 0<c ∧ 0<C ∧
    (∀ N : ℕ, 2≤N → 1-C*Real.exp (-c*N/Real.log (N:ℝ)^4) ≤
      uniformProbability (fun v : Fin N → Bool =>
        HasSignIrreducibleNoncyclotomicPartBelow N (signPolynomial v))) ∧
    (∀ N L : ℕ, 1≤L → L≤N → uniformProbability (fun v : Fin N → Bool =>
      L≤(fullCyclotomicPart (signPolynomial v) (signPolynomial_monic v)).natDegree)≤C*Real.exp (-c*L)) := by
  obtain ⟨c,C,hc,hC,hmain,htail⟩ := theorem_11
  refine ⟨c,C,hc,hC,?_,?_⟩
  · intro N hN
    have hb := hmain N hN
    rw [uniformProbability_not] at hb
    linarith
  · intro N L _hL _hLN
    apply le_trans (uniformProbability_mono (fun v hv => ?_)) (htail N L)
    obtain ⟨R,hPR,hΦ,_hR,_hcyc⟩ := fullCyclotomicPart_spec (signPolynomial v) (signPolynomial_monic v)
    exact ⟨fullCyclotomicPart (signPolynomial v) (signPolynomial_monic v),hΦ,⟨R,hPR⟩,hv⟩

#print axioms theorem_11_probability
end AiMath.Littlewood
