module

public import AiMath.LittlewoodBinaryFactorizations

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

/-- Every monic binary polynomial has the unique coefficient-word form used
by the lift model. Coefficients and degree are not extra restrictions on it. -/
theorem binaryPolynomial_complete {d : ℕ} (p : (ZMod 2)[X]) (hm : p.Monic)
    (hd : p.natDegree=d) : ∃ a : Fin d → Bool, binaryPolynomial a=p := by
  have hbit : ∀ c : ZMod 2, (bitInt (decide (c≠0)):ZMod 2)=c := by decide
  let a : Fin d → Bool := fun i => decide (p.coeff i.val≠0)
  refine ⟨a,?_⟩
  ext i
  by_cases hi : i<d
  · simp only [binaryPolynomial,coeff_add,ofFn_coeff_eq_val_of_lt _ hi,
      coeff_X_pow,ne_of_lt hi,ite_false,add_zero]
    exact hbit (p.coeff i)
  · by_cases he : i=d
    · subst i
      have hc : p.coeff d=1 := by rw [← hd]; exact hm
      simp [binaryPolynomial,ofFn_coeff_eq_zero_of_ge _ (le_refl d),coeff_X_pow,hc]
    · have hzero : p.coeff i=0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [binaryPolynomial,ofFn_coeff_eq_zero_of_ge _ (show d ≤ i by omega),coeff_X_pow,he,hzero]

/-- Completeness and injectivity identify the actual binary reduction family
with coefficient words, rather than estimating a smaller encoded subfamily. -/
theorem binaryPolynomial_existsUnique {d : ℕ} (p : (ZMod 2)[X]) (hm : p.Monic)
    (hd : p.natDegree=d) : ∃! a : Fin d → Bool, binaryPolynomial a=p := by
  obtain ⟨a,ha⟩ := binaryPolynomial_complete p hm hd
  exact ⟨a,ha,fun b hb => binaryPolynomial_injective d (hb.trans ha.symm)⟩

/-- Every counted factorization has the word representation used by the local
lift estimates, with precisely the correct sum of factor degrees. -/
theorem binary_factorization_word_data {N : ℕ} (F : BinaryFactorization (allOnes N)) :
    ∃ (d e : ℕ) (a : Fin d → Bool) (b : Fin e → Bool),
      d+e=N ∧ binaryPolynomial a=F.val.1 ∧ binaryPolynomial b=F.val.2 := by
  obtain ⟨a,ha⟩ := binaryPolynomial_complete F.val.1 F.property.1 rfl
  obtain ⟨b,hb⟩ := binaryPolynomial_complete F.val.2 F.property.2.1 rfl
  refine ⟨F.val.1.natDegree,F.val.2.natDegree,a,b,?_,ha,hb⟩
  rw [← F.property.1.natDegree_mul F.property.2.1,F.property.2.2,allOnes_natDegree]

#print axioms binaryPolynomial_existsUnique
#print axioms binary_factorization_word_data
end AiMath.Littlewood
