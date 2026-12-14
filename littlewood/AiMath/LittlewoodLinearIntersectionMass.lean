module

public import AiMath.LittlewoodCyclotomicFourCancellation
public import AiMath.LittlewoodEqualResidueBlocks
public import AiMath.LittlewoodDisjointFiniteEvents

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical BigOperators

theorem linear_pair_equal_residue_blocks_iff (m : ℕ) (w : Fin (2*m) → Bool) :
    (cyclotomic 1 ℤ∣fullSignPolynomial w ∧ cyclotomic 2 ℤ∣fullSignPolynomial w) ↔
      ∀ r : Fin 2,(fullSignPolynomial (residueBlockWordEquiv 2 m (by omega) w r)).eval 1=0 := by
  have hblock (r : Fin 2) :
      (fullSignPolynomial (residueBlockWordEquiv 2 m (by omega) w r)).eval 1=paritySignSum w r.val := by
    simpa only [paritySignSum,residueSignSum,fullSignPolynomial,ofFn_eq_sum_monomial,
      eval_finsetSum,eval_monomial,one_pow,mul_one] using
        (residueSignSum_eq_block (by omega : 0<2) w r).symm
  rw [linear_factors_full_iff]
  simp_rw [hblock]
  constructor
  · rintro ⟨h0,h1⟩ r
    fin_cases r
    · exact h0
    · exact h1
  · intro h
    exact ⟨h 0,h 1⟩

/-- The two independent parity blocks give the exact joint mass in §4. -/
theorem fullSign_linear_pair_mass (m : ℕ) :
    uniformProbability (fun w : Fin (2*m) → Bool =>
      cyclotomic 1 ℤ∣fullSignPolynomial w ∧ cyclotomic 2 ℤ∣fullSignPolynomial w)=
      (balancedSignMass m)^2 := by
  calc
    _=uniformProbability (fun w : Fin (2*m) → Bool =>
      ∀ r : Fin 2,(fullSignPolynomial (residueBlockWordEquiv 2 m (by omega) w r)).eval 1=0) := by
        congr 1
        funext w
        exact propext (linear_pair_equal_residue_blocks_iff m w)
    _=uniformProbability (fun b : Fin 2 → Fin m → Bool =>
      ∀ r : Fin 2,(fullSignPolynomial (b r)).eval 1=0) := by
        let E : (Fin 2 → Fin m → Bool) → Prop := fun b => ∀ r,(fullSignPolynomial (b r)).eval 1=0
        exact (uniformProbability_fintype_congr _ _
          (fun w : Fin (2*m) → Bool => E (residueBlockWordEquiv 2 m (by omega) w))).trans
          ((uniformProbability_equiv (residueBlockWordEquiv 2 m (by omega)) E).trans
            (uniformProbability_fintype_congr _ _ E))
    _=∏ _r : Fin 2,uniformProbability (fun b : Fin m → Bool => (fullSignPolynomial b).eval 1=0) := by
        exact (uniformProbability_fintype_congr _ _
          (fun b : Fin 2 → Fin m → Bool => ∀ r,(fullSignPolynomial (b r)).eval 1=0)).trans
          (uniformProbability_pi (fun _r : Fin 2 => fun b : Fin m → Bool => (fullSignPolynomial b).eval 1=0))
    _=_ := by simp [uniformProbability_sign_sum_zero,pow_two]

/-- Native monic samples with 2m coefficients. This includes the impossible
case m odd, since balancedSignMass m is then zero. -/
theorem signProbability_linear_pair_mass {n m : ℕ} (hN : n+1=2*m) :
    signProbability n (fun p => cyclotomic 1 ℤ∣p ∧ cyclotomic 2 ℤ∣p)=(balancedSignMass m)^2 := by
  rw [← uniformProbability_fullSign_eq n (fun p => cyclotomic 1 ℤ∣p ∧ cyclotomic 2 ℤ∣p)
    (fun s p => by simp only [sign_scalar_divisibility])]
  let mass (M : ℕ) := uniformProbability (fun w : Fin M → Bool =>
    cyclotomic 1 ℤ∣fullSignPolynomial w ∧ cyclotomic 2 ℤ∣fullSignPolynomial w)
  change mass (n+1)=_
  rw [hN]
  exact fullSign_linear_pair_mass m

#print axioms signProbability_linear_pair_mass
end AiMath.Littlewood
