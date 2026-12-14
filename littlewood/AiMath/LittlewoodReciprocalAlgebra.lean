module

public import AiMath.LittlewoodTargets
public import AiMath.LittlewoodFactorSigns

@[expose] public section

namespace AiMath.Littlewood
open Polynomial

/-- A nonzero constant coefficient prevents a degree drop on reversal. -/
theorem reverse_degree_of_constant_ne_zero (P : ℤ[X]) (h : P.coeff 0≠0) :
    P.reverse.natDegree=P.natDegree := by
  rw [reverse_natDegree,natTrailingDegree_eq_zero.mpr (Or.inr h),Nat.sub_zero]

theorem reverse_invol_of_constant_ne_zero (P : ℤ[X]) (h : P.coeff 0≠0) :
    P.reverse.reverse=P := by
  change reflect P.reverse.natDegree (reflect P.natDegree P)=P
  rw [reverse_degree_of_constant_ne_zero P h,reflect_reflect]

theorem normalizedReciprocal_degree (P : ℤ[X]) (h : P.coeff 0*P.coeff 0=1) :
    (normalizedReciprocal P).natDegree=P.natDegree := by
  have h0 : P.coeff 0≠0 := by intro hz; rw [hz,zero_mul] at h; exact zero_ne_one h
  rw [normalizedReciprocal,natDegree_C_mul h0,reverse_degree_of_constant_ne_zero P h0]

theorem normalizedReciprocal_monic (P : ℤ[X]) (h : P.coeff 0*P.coeff 0=1) :
    (normalizedReciprocal P).Monic := by
  unfold Monic
  rw [leadingCoeff,normalizedReciprocal_degree P h]
  simp only [normalizedReciprocal,coeff_C_mul,coeff_reverse,revAt_le (le_refl P.natDegree),
    Nat.sub_self]
  exact h

theorem normalizedReciprocal_constant (P : ℤ[X]) (hP : P.Monic) :
    (normalizedReciprocal P).coeff 0=P.coeff 0 := by
  rw [normalizedReciprocal,coeff_C_mul,coeff_zero_reverse,hP.leadingCoeff,mul_one]

theorem normalizedReciprocal_invol (P : ℤ[X]) (hP : P.Monic)
    (h : P.coeff 0*P.coeff 0=1) : normalizedReciprocal (normalizedReciprocal P)=P := by
  have h0 : P.coeff 0≠0 := by intro hz; rw [hz,zero_mul] at h; exact zero_ne_one h
  rw [normalizedReciprocal,normalizedReciprocal_constant P hP]
  change C (P.coeff 0)*(C (P.coeff 0)*P.reverse).reverse=P
  rw [reverse_mul_of_domain,reverse_C,reverse_invol_of_constant_ne_zero P h0,
    ← mul_assoc,← C_mul,h,C_1,one_mul]

theorem normalizedReciprocal_mul (P Q : ℤ[X]) :
    normalizedReciprocal (P*Q)=normalizedReciprocal P*normalizedReciprocal Q := by
  simp only [normalizedReciprocal,mul_coeff_zero,C_mul,reverse_mul_of_domain]
  ring

#print axioms normalizedReciprocal_invol
end AiMath.Littlewood
