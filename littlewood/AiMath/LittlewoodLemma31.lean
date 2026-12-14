module

public import AiMath.LittlewoodSignedResidueProbability
public import AiMath.LittlewoodSignPolynomialFacts
public import OdlyzkoPoonen.Polynomial.UniformResidueDeterminingPrime
public import OdlyzkoPoonen.Analysis.FiniteExponentialExtension

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- The fixed-prime estimate at the native degree N of the sign model. -/
theorem sign_reciprocal_prime_bound_degree {N q : ℕ} {B : ℝ}
    (hN : 1≤N) (hq : q.Prime) (hq3 : 3≤q) (hqn : 4*q≤N) (hqB : (q:ℝ)≤B) :
    uniformProbability (fun v : Fin N → Bool =>
      HasSignSeparatedReciprocalDivisor (N-1) q (signPolynomial v)) ≤
        (N:ℝ)*Real.exp (-(N:ℝ)/(16*B)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N≠0 by omega)
  simpa only [Nat.succ_eq_add_one,Nat.add_sub_cancel] using sign_reciprocal_divisor_prime_bound (m:=m) hq hq3 hqn hqB

/-- The determining prime is chosen from one fixed finite set before the
sign sample. Every noncyclotomic reciprocal witness is covered by this set. -/
theorem signed_reciprocal_divisor_prefactor_bound :
    ∃ a : ℝ, 0<a ∧ ∃ N₀ : ℕ, 2≤N₀ ∧ ∀ N : ℕ, N₀≤N →
      uniformProbability (fun v : Fin N → Bool =>
        HasSignedNoncyclotomicReciprocalDivisor (signPolynomial v)) ≤
          (N:ℝ)^2*Real.exp (-a*N/Real.log (N:ℝ)^4) := by
  obtain ⟨K,hK,N₀,hN₀,hprime⟩ := exists_uniform_residue_determining_prime
  have hK0 : 0<K := by linarith
  refine ⟨1/(256*K),by positivity,N₀,hN₀,?_⟩
  intro N hN
  have hN2 : 2≤N := hN₀.trans hN
  obtain ⟨_hlog,_hscale,hchoose⟩ := hprime N hN
  let B : ℝ := 16*K*Real.log (N:ℝ)^4
  let primes := (Finset.range N).filter (fun q => q.Prime ∧ 3≤q ∧ 4*q≤N ∧ (q:ℝ)≤B)
  have hbound : uniformProbability (fun v : Fin N → Bool =>
      HasSignedNoncyclotomicReciprocalDivisor (signPolynomial v)) ≤
      primes.card*((N:ℝ)*Real.exp (-(N:ℝ)/(16*B))) := by
    refine (uniformProbability_mono ?_).trans
      (uniformProbability_exists_mem_le_card_mul primes
        (fun q (v : Fin N → Bool) => HasSignSeparatedReciprocalDivisor (N-1) q (signPolynomial v))
        ((N:ℝ)*Real.exp (-(N:ℝ)/(16*B))) ?_)
    · intro v hv
      obtain ⟨J,hJ,hirr,hcyc,hJP,hJS⟩ := signed_reciprocal_divisor_witness hv
      have hconst : J.coeff 0≠0 := by
        obtain ⟨A,hA⟩ := hJP
        obtain ⟨hc,_⟩ := factor_constant_signs (signPolynomial v) J A (signPolynomial_constant_sign v) hA.symm
        rcases hc with hc | hc <;> rw [hc] <;> norm_num
      have hdeg : J.natDegree≤N := by
        have hd := natDegree_le_of_dvd hJP (signPolynomial_monic v).ne_zero
        rwa [signPolynomial_natDegree] at hd
      obtain ⟨q,hq,hq3,hqn,_hqlo,hqB,hdet⟩ := hchoose J hJ hirr hconst hcyc hdeg
      refine ⟨q,?_,J,hdet,hJP,hJS⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hq,hq3,hqn,hqB⟩
    · intro q hq
      obtain ⟨_,hqp,hq3,hqn,hqB⟩ := Finset.mem_filter.mp hq
      exact sign_reciprocal_prime_bound_degree (by omega) hqp hq3 hqn hqB
  calc
    _ ≤ primes.card*((N:ℝ)*Real.exp (-(N:ℝ)/(16*B))) := hbound
    _ ≤ (N:ℝ)*((N:ℝ)*Real.exp (-(N:ℝ)/(16*B))) := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast (Finset.card_filter_le (Finset.range N) _).trans_eq (Finset.card_range N)
      · positivity
    _ = _ := by
      dsimp [B]
      have he : -(N:ℝ)/(16*(16*K*Real.log (N:ℝ)^4))=
          -(1/(256*K))*N/Real.log (N:ℝ)^4 := by ring
      rw [he]
      ring

/-- Manuscript Lemma 3.1, with the normalized reciprocal convention including
antireciprocal divisors. No separation or arithmetic hypotheses remain. -/
theorem lemma_31 : ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ N : ℕ, 3≤N →
    uniformProbability (fun v : Fin N → Bool =>
      HasSignedNoncyclotomicReciprocalDivisor (signPolynomial v)) ≤
        C*Real.exp (-c*N/Real.log (N:ℝ)^4) := by
  obtain ⟨a,ha,N₀,_hN₀,hbound⟩ := signed_reciprocal_divisor_prefactor_bound
  obtain ⟨N₁,_hN₁,habsorb⟩ := exists_threshold_absorb_quadratic_logarithmic_exp ha
  have he : ∀ N : ℕ, max N₀ N₁≤N →
      uniformProbability (fun v : Fin N → Bool =>
        HasSignedNoncyclotomicReciprocalDivisor (signPolynomial v)) ≤
          Real.exp (-(a/2)*N/Real.log (N:ℝ)^4) := by
    intro N hN
    exact (hbound N ((le_max_left _ _).trans hN)).trans (habsorb N ((le_max_right _ _).trans hN))
  obtain ⟨C,hC,hfinal⟩ := extend_logarithmic_exponential_bound (show 0<a/2 by positivity)
    (fun N => uniformProbability_le_one (fun v : Fin N → Bool =>
      HasSignedNoncyclotomicReciprocalDivisor (signPolynomial v))) he
  exact ⟨a/2,C,by positivity,hC,hfinal⟩

#print axioms lemma_31
end AiMath.Littlewood
