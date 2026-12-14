module

public import AiMath.LittlewoodReciprocalAlgebra
public import OdlyzkoPoonen.Polynomial.CyclotomicFactorization
public import OdlyzkoPoonen.Polynomial.IrreducibleDivisorFamily

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- Reciprocal includes the antireciprocal case: H equals its normalized
reciprocal, rather than necessarily its ordinary reversal. -/
def HasSignedNoncyclotomicReciprocalDivisor (P : ℤ[X]) : Prop :=
  ∃ H : ℤ[X], H.Monic ∧ H ∣ P ∧ normalizedReciprocal H=H ∧ ¬IsCyclotomicProduct H

noncomputable def signedReciprocalSum (P : ℤ[X]) : ℤ[X] := P+normalizedReciprocal P

theorem signed_reciprocal_divisor_witness {P : ℤ[X]}
    (h : HasSignedNoncyclotomicReciprocalDivisor P) :
    ∃ J : ℤ[X], J.Monic ∧ Irreducible (J.map (Int.castRingHom ℚ)) ∧
      ¬HasCyclotomicDivisor J ∧ J ∣ P ∧ J ∣ signedReciprocalSum P := by
  obtain ⟨H,hH,hHP,hrec,hnot⟩ := h
  obtain ⟨J,hJ,hirr,hcyc,hJH⟩ := exists_noncyclotomic_irreducible_divisor_of_not_product hH hnot
  have hHr : H ∣ normalizedReciprocal P := by
    obtain ⟨B,hB⟩ := hHP
    refine ⟨normalizedReciprocal B,?_⟩
    rw [hB,normalizedReciprocal_mul,hrec]
  exact ⟨J,hJ,hirr,hcyc,hJH.trans hHP,dvd_add (hJH.trans hHP) (hJH.trans hHr)⟩

theorem signedReciprocalSum_constant (P : ℤ[X]) (hP : P.Monic) :
    (signedReciprocalSum P).coeff 0=2*P.coeff 0 := by
  rw [signedReciprocalSum,coeff_add,normalizedReciprocal_constant P hP]
  ring

theorem signedReciprocalSum_ne_zero (P : ℤ[X]) (hP : P.Monic) (h0 : P.coeff 0≠0) :
    signedReciprocalSum P≠0 := by
  intro hz
  have hc := signedReciprocalSum_constant P hP
  rw [hz,coeff_zero] at hc
  exact h0 (by omega)

theorem signedReciprocalSum_natDegree (P : ℤ[X]) (hP : P.Monic)
    (h0 : P.coeff 0*P.coeff 0=1) : (signedReciprocalSum P).natDegree=P.natDegree := by
  have hR := normalizedReciprocal_monic P h0
  have hd := normalizedReciprocal_degree P h0
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply (natDegree_add_le _ _).trans
    rw [hd,max_self]
  · have hc : (signedReciprocalSum P).coeff P.natDegree=2 := by
      rw [signedReciprocalSum,coeff_add,hP.coeff_natDegree,← hd,hR.coeff_natDegree]
      norm_num
    rw [hc]
    norm_num

/-- Every arithmetic witness is in the actual finite family selected by the
signed reciprocal sum. Its cardinality is bounded by the ambient degree. -/
theorem signed_reciprocal_witness_in_family {P : ℤ[X]} (hP : P.Monic)
    (h0 : P.coeff 0≠0) (h : HasSignedNoncyclotomicReciprocalDivisor P) :
    ∃ J ∈ monicIrreducibleDivisorFamily (signedReciprocalSum P),
      ¬HasCyclotomicDivisor J ∧ J ∣ P := by
  obtain ⟨J,hJ,hirr,hcyc,hJP,hJS⟩ := signed_reciprocal_divisor_witness h
  exact ⟨J,(mem_monicIrreducibleDivisorFamily (signedReciprocalSum_ne_zero P hP h0)).mpr
    ⟨hJ,hirr,hJS⟩,hcyc,hJP⟩

#print axioms signed_reciprocal_divisor_witness
#print axioms signed_reciprocal_witness_in_family
end AiMath.Littlewood
