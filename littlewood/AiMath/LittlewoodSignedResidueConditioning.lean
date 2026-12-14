module

public import AiMath.LittlewoodSignedReciprocalStatistic
public import AiMath.LittlewoodResidueSignUniqueness
public import OdlyzkoPoonen.Probability.ReciprocalSumDivisors

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- The factor may be selected by the signed reciprocal sum after sampling;
it is not fixed in advance. -/
def HasSignSeparatedReciprocalDivisor (m q : ℕ) (P : ℤ[X]) : Prop :=
  ∃ J : ℤ[X], IsResidueDeterminingFactor m q J ∧ J ∣ P ∧ J ∣ signedReciprocalSum P

/-- Actual finite conditioning on the pair mask and central coefficient,
with at most m+1 irreducible candidates selected by the integer statistic. -/
theorem sign_reciprocal_divisor_conditioned_le {m q a : ℕ}
    (hq : 0<q) (ha : a<q) (s : Finset (Fin (m/2)))
    (hs : ∀ j∈s, ((lowerWordIndex j).val+1)%q=a ∧ ((upperWordIndex j).val+1)%q=a)
    (s₀ : Bool) (c : Fin (m/2) → Bool) (z : Fin (m%2) → Bool) :
    uniformProbability (fun u : Fin (m/2) → Bool =>
      HasSignSeparatedReciprocalDivisor m q
        (endpointSignPolynomial s₀ (signTwist s₀ (assembleOppositeWord u c z)))) ≤
      (m+1)*(1/2:ℝ)^selectedTrueCount s c := by
  let selected : Fin (m/2) → Prop := fun j => j∈s ∧ c j=true
  let statistic : (Fin (m/2) → Bool) → {S : ℤ[X] // S.natDegree≤m+1} :=
    fun u => ⟨signedReciprocalSum (endpointSignPolynomial s₀ (signTwist s₀ (assembleOppositeWord u c z))),
      (signedEndpointSum_natDegree _ _).le⟩
  let family : {S : ℤ[X] // S.natDegree≤m+1} → Finset ℤ[X] :=
    fun S => monicIrreducibleDivisorFamily S.val
  let E : ℤ[X] → (Fin (m/2) → Bool) → Prop := fun J u =>
    IsResidueDeterminingFactor m q J ∧ J ∣ endpointSignPolynomial s₀ (signTwist s₀ (assembleOppositeWord u c z))
  have hbound := uniformProbability_adaptive_selected_le selected statistic family E (m+1)
    (fun S => (monicIrreducibleDivisorFamily_card_le S.val).trans S.property)
    (by
      intro u v hfixed
      apply Subtype.ext
      apply signedReciprocalSum_assemble_eq
      intro j hj
      apply hfixed
      simp [selected,hj])
    (by
      intro J u v hu hv hfixed
      have hagree := assembleOppositeWord_agree_outside u v c z selected
        (fun i => (i.val+1)%q=a) (fun j hj => hs j hj.1) hfixed
      have htwist : ∀ i : Fin m, (i.val+1)%q≠a →
          signTwist s₀ (assembleOppositeWord u c z) i=signTwist s₀ (assembleOppositeWord v c z) i := by
        intro i hi
        dsimp only [signTwist]
        rw [hagree i hi]
      have he := endpoint_sign_eq_of_residue_divisibility hq ha hu.1.1 hu.1.2.1 hu.1.2.2.1 hu.1.2.2.2
        s₀ (signTwist s₀ (assembleOppositeWord u c z)) (signTwist s₀ (assembleOppositeWord v c z))
        hu.2 hv.2 htwist
      have hwords := (signTwistEquiv s₀).injective he
      funext j
      have hj := congrFun hwords (lowerWordIndex j)
      simpa only [assembleOppositeWord_lower] using hj)
  have hcard : Fintype.card {j : Fin (m/2) // selected j}=selectedTrueCount s c := by
    simp only [Fintype.card_subtype,selected,selectedTrueCount]
    congr 1
    ext j
    simp
  have hbound' : uniformProbability (fun u => ∃ J∈family (statistic u), E J u) ≤
      (m+1)*(1/2:ℝ)^selectedTrueCount s c := by
    convert hbound using 1
    congr 2
    · simp
    · convert hcard.symm using 1
      congr 1
      exact Subsingleton.elim _ _
  apply (uniformProbability_mono (fun u hu => ?_)).trans hbound'
  obtain ⟨J,hJ,hJP,hJS⟩ := hu
  have hP0 : (endpointSignPolynomial s₀ (signTwist s₀ (assembleOppositeWord u c z))).coeff 0≠0 := by
    rw [endpointSignPolynomial_constant]
    cases s₀ <;> decide
  have hS0 := signedReciprocalSum_ne_zero _ (endpointSignPolynomial_monic _ _) hP0
  exact ⟨J,(mem_monicIrreducibleDivisorFamily hS0).mpr ⟨hJ.1,hJ.2.1,hJS⟩,hJ,hJP⟩

#print axioms sign_reciprocal_divisor_conditioned_le
end AiMath.Littlewood
