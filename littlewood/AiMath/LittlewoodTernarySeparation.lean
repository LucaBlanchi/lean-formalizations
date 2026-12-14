module

public import AiMath.LittlewoodExactSeparationPrime
public import OdlyzkoPoonen.Polynomial.ResidueDivisorUniqueness
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical BigOperators

/-- The contracted shifted polynomial has the required Mahler upper bound
for every ternary polynomial of bounded degree, including a nonzero constant
coefficient. No binary-word representation is assumed. -/
theorem mahler_contract_shifted_ternary_le {n q a : ℕ} (hq : 0<q) (ha : a≤q)
    (P : ℤ[X]) (hdeg : P.natDegree≤n) (hcoeff : ∀ k : ℕ,|P.coeff k|≤1) :
    ((contract q (X^a*P)).map (Int.castRingHom ℂ)).mahlerMeasure≤
      Real.sqrt ((n+q+1:ℕ):ℝ) := by
  let R := (contract q (X^a*P)).map (Int.castRingHom ℂ)
  have hc (k : ℕ) : ‖R.coeff k‖≤(1:ℝ) := by
    dsimp [R]
    rw [coeff_map,coeff_contract hq.ne',coeff_X_pow_mul']
    split_ifs
    · change ‖((P.coeff (k*q-a):ℤ):ℂ)‖≤1
      rw [Complex.norm_intCast]
      exact_mod_cast hcoeff (k*q-a)
    · simp
  have hs : R.support⊆Finset.range (n+q+1) := by
    intro k hk
    apply Finset.mem_range.mpr
    by_contra h
    have hkm : n+q<k := by omega
    have hqk : k≤k*q := Nat.le_mul_of_pos_right k hq
    have hle : a≤k*q := by omega
    have hout : n<k*q-a := by omega
    have hz : P.coeff (k*q-a)=0 := coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hout)
    apply mem_support_iff.mp hk
    simp only [R,coeff_map,coeff_contract hq.ne',coeff_X_pow_mul',ite_eq_left hle,hz,map_zero]
  have hcard : R.support.card≤n+q+1 := by simpa using Finset.card_le_card hs
  have hc2 (k : ℕ) : ‖R.coeff k‖^2≤(1:ℝ) := by nlinarith [hc k,norm_nonneg (R.coeff k)]
  calc
    R.mahlerMeasure≤Real.sqrt (∑ k∈R.support,‖R.coeff k‖^2) := mahlerMeasure_le_sqrt_sum_sq_norm_coeff R
    _≤Real.sqrt (∑ _k∈R.support,(1:ℝ)) := Real.sqrt_le_sqrt (Finset.sum_le_sum (fun k _ => hc2 k))
    _=Real.sqrt (R.support.card:ℝ) := by simp
    _≤_ := Real.sqrt_le_sqrt (by exact_mod_cast hcard)

/-- The literal sparse-polynomial exclusion used in §3. Coefficients with
absolute value at most one are exactly the integer alphabet {-1,0,1}. -/
theorem no_ternary_residue_multiple {n q a : ℕ} (hq : 0<q) (ha : a<q)
    {J : ℤ[X]} (hJ : IsResidueDeterminingFactor n q J)
    (P : ℤ[X]) (hdeg : P.natDegree≤n) (hcoeff : ∀ k : ℕ,|P.coeff k|≤1)
    (hs : ∀ k : ℕ,k%q≠a → P.coeff k=0) (hdiv : J∣P) : P=0 := by
  rcases hJ with ⟨hm,hirr,hsep,hlarge⟩
  by_contra hP
  let R := contract q (X^(q-a)*P)
  have he : expand ℤ q R=X^(q-a)*P := expand_contract_shifted_of_residue_support hq ha P hs
  have hR : R≠0 := by
    intro hz
    rw [hz,map_zero] at he
    exact hP ((mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ X_ne_zero))
  have hd : J∣expand ℤ q R := by rw [he]; exact dvd_mul_of_dvd_right hdiv _
  have hmap : J.map (Int.castRingHom ℂ)∣expand ℂ q (R.map (Int.castRingHom ℂ)) := by
    simpa only [map_expand] using Polynomial.map_dvd (Int.castRingHom ℂ) hd
  have hlow := mahlerMeasure_pow_le_of_dvd_expand q (hm.map _)
    (one_le_norm_leadingCoeff_int_map hR) (complex_roots_nodup_of_rational_irreducible hirr) hsep hmap
  have hupp := mahler_contract_shifted_ternary_le hq (Nat.sub_le q a) P hdeg hcoeff
  exact (not_lt_of_ge (hlow.trans hupp)) hlarge

/-- The complete separation assertion in manuscript §3, with exactly
T=(log n)^4 and T<q≤2T and a uniform threshold chosen before J. -/
theorem exists_exact_ternary_separation_prime :
    ∃ N : ℕ, 3≤N ∧ ∀ n : ℕ, N≤n → ∀ J : ℤ[X], J.Monic →
      Irreducible (J.map (Int.castRingHom ℚ)) → J≠X →
      (¬HasCyclotomicDivisor J) → J.natDegree≤n →
      ∃ q : ℕ, q.Prime ∧ Real.log (n:ℝ)^4<(q:ℝ) ∧ (q:ℝ)≤2*Real.log (n:ℝ)^4 ∧
        ∀ a : ℕ, a<q → ∀ P : ℤ[X], P.natDegree≤n → (∀ k : ℕ,|P.coeff k|≤1) →
          (∀ k : ℕ,k%q≠a → P.coeff k=0) → J∣P → P=0 := by
  obtain ⟨N,hN,hprime⟩ := exists_exact_log_four_residue_determining_prime
  refine ⟨N,hN,?_⟩
  intro n hn J hJ hirr hnoX hcyc hdeg
  have hconst : J.coeff 0≠0 := by
    intro hz
    have hiZ : Irreducible J :=
      (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hJ.isPrimitive).mpr hirr
    have he := eq_of_monic_of_associated (monic_X : (X:ℤ[X]).Monic) hJ
      ((irreducible_X : Irreducible (X:ℤ[X])).associated_of_dvd hiZ (X_dvd_iff.mpr hz))
    exact hnoX he.symm
  obtain ⟨q,hq,hlo,hhi,_hqn,hdet⟩ := hprime n hn J hJ hirr hconst hcyc hdeg
  refine ⟨q,hq,hlo,hhi,?_⟩
  intro a ha P hP hc hs hd
  exact no_ternary_residue_multiple hq.pos ha hdet P hP hc hs hd

#print axioms exists_exact_ternary_separation_prime
end AiMath.Littlewood
