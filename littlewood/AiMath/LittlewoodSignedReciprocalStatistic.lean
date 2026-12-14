module

public import AiMath.LittlewoodSignedPairSums
public import AiMath.LittlewoodSignedReciprocalDivisor

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

theorem endpointSignPolynomial_internal {m : ℕ} (s : Bool) (w : Fin m → Bool) (i : Fin m) :
    (endpointSignPolynomial s w).coeff (i.val+1)=sign (w i) := by
  rw [endpointSignPolynomial,signPolynomial_coeff_low _ (i.val+1) (by have := i.isLt; omega)]
  have he : (⟨i.val+1,by omega⟩ : Fin (m+1))=i.succ := by apply Fin.ext; rfl
  rw [he]
  simp

theorem endpointSignPolynomial_monic {m : ℕ} (s : Bool) (w : Fin m → Bool) :
    (endpointSignPolynomial s w).Monic := by
  simpa only [endpointSignPolynomial,signPolynomial,add_comm] using
    (monic_X_pow_add (ofFn_degree_lt (fun i : Fin (m+1) => sign ((Fin.cons s w : Fin (m+1) → Bool) i))))

theorem endpointSignPolynomial_natDegree {m : ℕ} (s : Bool) (w : Fin m → Bool) :
    (endpointSignPolynomial s w).natDegree=m+1 := by
  unfold endpointSignPolynomial signPolynomial
  rw [natDegree_add_eq_right_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using
      (ofFn_degree_lt (fun i : Fin (m+1) => sign ((Fin.cons s w : Fin (m+1) → Bool) i)))

theorem endpointSignPolynomial_reverse_internal {m : ℕ} (s : Bool) (w : Fin m → Bool) (i : Fin m) :
    (endpointSignPolynomial s w).reverse.coeff (i.val+1)=sign (w i.rev) := by
  rw [coeff_reverse,endpointSignPolynomial_natDegree,revAt_le (by have := i.isLt; omega)]
  have he : m+1-(i.val+1)=i.rev.val+1 := by rw [Fin.val_rev]; have := i.isLt; omega
  rw [he,endpointSignPolynomial_internal]

theorem signedEndpointSum_internal {m : ℕ} (s : Bool) (w : Fin m → Bool) (i : Fin m) :
    (signedReciprocalSum (endpointSignPolynomial s w)).coeff (i.val+1)=
      sign (w i)+sign s*sign (w i.rev) := by
  rw [signedReciprocalSum,normalizedReciprocal,coeff_add,coeff_C_mul,
    endpointSignPolynomial_constant,endpointSignPolynomial_internal,endpointSignPolynomial_reverse_internal]

theorem signedEndpointSum_constant {m : ℕ} (s : Bool) (w : Fin m → Bool) :
    (signedReciprocalSum (endpointSignPolynomial s w)).coeff 0=2*sign s := by
  rw [signedReciprocalSum_constant _ (endpointSignPolynomial_monic s w),endpointSignPolynomial_constant]

theorem signedEndpointSum_natDegree {m : ℕ} (s : Bool) (w : Fin m → Bool) :
    (signedReciprocalSum (endpointSignPolynomial s w)).natDegree=m+1 := by
  rw [signedReciprocalSum_natDegree _ (endpointSignPolynomial_monic s w),endpointSignPolynomial_natDegree]
  rw [endpointSignPolynomial_constant]
  cases s <;> decide

theorem signedEndpointSum_top {m : ℕ} (s : Bool) (w : Fin m → Bool) :
    (signedReciprocalSum (endpointSignPolynomial s w)).coeff (m+1)=2 := by
  rw [signedReciprocalSum,normalizedReciprocal,coeff_add,coeff_C_mul,endpointSignPolynomial_constant]
  have hp : (endpointSignPolynomial s w).coeff (m+1)=1 := by
    rw [← endpointSignPolynomial_natDegree s w]
    exact (endpointSignPolynomial_monic s w).coeff_natDegree
  rw [hp,coeff_reverse,endpointSignPolynomial_natDegree,revAt_le (le_refl _),Nat.sub_self,
    endpointSignPolynomial_constant]
  cases s <;> decide

/-- The actual integer statistic P+P† is unchanged when free unequal pairs
are swapped in twisted coordinates. This is stronger than congruence modulo
an integer and applies to either value of the fixed constant sign. -/
theorem signedReciprocalSum_assemble_eq {m : ℕ} (s : Bool)
    (u v c : Fin (m/2) → Bool) (z : Fin (m%2) → Bool)
    (hfixed : ∀ j, c j=false → u j=v j) :
    signedReciprocalSum (endpointSignPolynomial s (signTwist s (assembleOppositeWord u c z)))=
      signedReciprocalSum (endpointSignPolynomial s (signTwist s (assembleOppositeWord v c z))) := by
  ext k
  by_cases hk0 : k=0
  · subst k
    rw [signedEndpointSum_constant,signedEndpointSum_constant]
  · by_cases hk : k≤m
    · let i : Fin m := ⟨k-1,by omega⟩
      have hi : i.val+1=k := by dsimp [i]; omega
      rw [← hi,signedEndpointSum_internal,signedEndpointSum_internal]
      exact assembled_signed_pair_sum_eq s u v c z hfixed i
    · by_cases hktop : k=m+1
      · subst k
        rw [signedEndpointSum_top,signedEndpointSum_top]
      · rw [coeff_eq_zero_of_natDegree_lt,coeff_eq_zero_of_natDegree_lt]
        all_goals rw [signedEndpointSum_natDegree]; omega

#print axioms signedReciprocalSum_assemble_eq
end AiMath.Littlewood
