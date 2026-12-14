module

public import AiMath.LittlewoodLinearFactors
public import AiMath.LittlewoodPrimeDivisorAsymptotic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- The transformation x -> -x is exactly complementation of the signs at
odd exponents, on the full finite sample space. -/
theorem fullSignPolynomial_comp_neg {m : ℕ} (w : Fin m → Bool) :
    (fullSignPolynomial w).comp (-X)=fullSignPolynomial (alternatingSignWord w) := by
  simp only [fullSignPolynomial,ofFn_eq_sum_monomial,sum_comp,monomial_comp]
  apply Finset.sum_congr rfl
  intro i _
  have he : (-X : ℤ[X])^i.val=C ((-1:ℤ)^i.val)*X^i.val := by
    rw [map_pow,map_neg,map_one,neg_pow]
  rw [he,← mul_assoc,← map_mul,signed_sign,C_mul_X_pow_eq_monomial]
  rfl

/-- For an odd prime, negating x changes the cyclotomic order from ell to
2ell. The proof uses exact polynomial products, not a root-count heuristic. -/
theorem cyclotomic_prime_comp_neg {ell : ℕ} (hp : ell.Prime) (ho : Odd ell) :
    (cyclotomic ell ℤ).comp (-X)=cyclotomic (2*ell) ℤ := by
  letI : Fact ell.Prime := ⟨hp⟩
  have hnot : ¬2 ∣ ell := by
    obtain ⟨a,ha⟩ := ho
    rintro ⟨b,hb⟩
    omega
  have hA := cyclotomic_prime_mul_X_sub_one ℤ ell
  have hcomp := congrArg (fun p : ℤ[X] => p.comp (-X)) hA
  simp only [mul_comp,sub_comp,X_comp,one_comp,X_pow_comp,ho.neg_pow] at hcomp
  have hF : (cyclotomic ell ℤ).comp (-X)*(X+1)=X^ell+1 := by
    calc
      _ = -((cyclotomic ell ℤ).comp (-X)*(-X-1)) := by ring
      _ = -(-X^ell-1) := by rw [hcomp]
      _ = _ := by ring
  have hexp := congrArg (expand ℤ 2) hA
  simp only [map_mul,map_sub,map_pow,expand_X,map_one,
    cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two hnot] at hexp
  have hpow : ((X : ℤ[X])^2)^ell=(X^ell)^2 := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
  rw [hpow] at hexp
  have hprod : ((cyclotomic ell ℤ).comp (-X)*cyclotomic ell ℤ)*(X^2-1)=(X^ell)^2-1 := by
    calc
      _ = (cyclotomic ell ℤ*(X-1))*((cyclotomic ell ℤ).comp (-X)*(X+1)) := by ring
      _ = (X^ell-1)*(X^ell+1) := by rw [hA,hF]
      _ = _ := by ring
  rw [Nat.mul_comm 2 ell]
  apply mul_right_cancel₀ (cyclotomic_ne_zero ell ℤ)
  apply mul_right_cancel₀ (show (X^2-1 : ℤ[X])≠0 by
    simpa only [C_1] using X_pow_sub_C_ne_zero (R:=ℤ) (by omega : 0<2) 1)
  exact hprod.trans hexp.symm

/-- Equality of probabilities under the actual monic law; the sign change
of a possible leading coefficient is handled by the full-sign equivalence. -/
theorem signProbability_twice_prime_eq {ell : ℕ} (hp : ell.Prime) (ho : Odd ell) (N : ℕ) :
    signProbability N (fun p => cyclotomic (2*ell) ℤ ∣ p)=
      signProbability N (fun p => cyclotomic ell ℤ ∣ p) := by
  rw [← uniformProbability_fullSign_divisor,← uniformProbability_fullSign_divisor,
    ← cyclotomic_prime_comp_neg hp ho]
  simp_rw [← dvd_comp_neg_X_iff,fullSignPolynomial_comp_neg]
  exact uniformProbability_bijective (alternatingSignWord_involutive (N+1)).bijective
    (fun w : Fin (N+1) → Bool => cyclotomic ell ℤ ∣ fullSignPolynomial w)

#print axioms signProbability_twice_prime_eq
end AiMath.Littlewood
