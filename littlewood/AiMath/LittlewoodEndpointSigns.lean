module

public import AiMath.LittlewoodModel
public import OdlyzkoPoonen.Polynomial.ContractedBinaryDifference

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- Fix the constant sign, retaining all m independently sampled interior
signs and the monic leading coefficient. -/
noncomputable def endpointSignPolynomial {m : ℕ} (s : Bool) (w : Fin m → Bool) : ℤ[X] :=
  signPolynomial (Fin.cons s w)

theorem sign_bitValue (b : Bool) : sign b=1-2*bitValue b := by cases b <;> decide

theorem endpointSignPolynomial_constant {m : ℕ} (s : Bool) (w : Fin m → Bool) :
    (endpointSignPolynomial s w).coeff 0=sign s := by
  rw [endpointSignPolynomial,signPolynomial_coeff_low _ 0 (by omega)]
  simp

theorem endpointSignPolynomial_difference {m : ℕ} (s : Bool) (v w : Fin m → Bool) :
    endpointSignPolynomial s v-endpointSignPolynomial s w=
      C (-2)*(wordPolynomial v-wordPolynomial w) := by
  ext k
  rw [coeff_sub,coeff_C_mul,coeff_sub]
  by_cases hout : k=0 ∨ m<k
  · have hext := coeff_wordPolynomial_sub_outside v w k hout
    rw [coeff_sub] at hext
    rw [hext,mul_zero]
    rcases hout with hk | hk
    · subst k
      rw [endpointSignPolynomial_constant,endpointSignPolynomial_constant,sub_self]
    · rw [endpointSignPolynomial,endpointSignPolynomial,signPolynomial_coeff_high _ k (by omega),
        signPolynomial_coeff_high _ k (by omega),sub_self]
  · have hk : 0<k ∧ k≤m := by omega
    let i : Fin m := ⟨k-1,by omega⟩
    have hi : i.val+1=k := by dsimp [i]; omega
    rw [← hi,coeff_wordPolynomial_internal,coeff_wordPolynomial_internal]
    rw [endpointSignPolynomial,endpointSignPolynomial,
      signPolynomial_coeff_low _ (i.val+1) (by have := i.isLt; omega),
      signPolynomial_coeff_low _ (i.val+1) (by have := i.isLt; omega)]
    have hv : (Fin.cons s v : Fin (m+1) → Bool) ⟨i.val+1,by omega⟩=v i := by
      have he : (⟨i.val+1,by omega⟩ : Fin (m+1))=i.succ := by apply Fin.ext; rfl
      rw [he]
      simp
    have hw : (Fin.cons s w : Fin (m+1) → Bool) ⟨i.val+1,by omega⟩=w i := by
      have he : (⟨i.val+1,by omega⟩ : Fin (m+1))=i.succ := by apply Fin.ext; rfl
      rw [he]
      simp
    rw [hv,hw]
    simp only [sign_bitValue]
    ring

#print axioms endpointSignPolynomial_difference
end AiMath.Littlewood
