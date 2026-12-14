module

public import AiMath.QuantumQuerySimplexClasses

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

/-- The actual interrogation states at q=n−1, after unobservable full-parity
phases, have the exact regular-simplex Gram matrix. -/
theorem simplexColumn_gram (n : ℕ) (hn : 0<n) (x z : Cube n) :
    simplexColumn n x ⬝ᵥsimplexColumn n z=
      if x=z then 1 else -(1/((2:ℝ)^n-1)) := by
  have hN : 0<(2:ℝ)^n := by positivity
  have hN1 : 1<(2:ℝ)^n := by exact_mod_cast Nat.one_lt_pow hn.ne' (by omega : 1<2)
  have hNm : (2:ℝ)^n-1≠0 := by linarith
  change (∑y,simplexColumn n x y*simplexColumn n z y)=_
  rw [simplexColumn_inner_kernel,cutoff_one_missing_kernel n hn,
    retainedFraction_one_missing n hn]
  by_cases hxz : x=z
  · subst z
    simp only [ite_true,Matrix.one_apply_eq]
    have hs : walsh Finset.univ x*walsh Finset.univ x=1 := by
      simpa only [pow_two] using walsh_sq Finset.univ x
    rw [hs]
    field_simp [hN.ne',hNm]
    <;> ring
  · simp only [hxz,ite_false,Matrix.one_apply_ne hxz]
    have hsq : (walsh Finset.univ x*walsh Finset.univ z)^2=1 := by
      rw [mul_pow]
      simp only [pow_two,walsh_sq]
      norm_num
    calc
      _ = -(walsh Finset.univ x*walsh Finset.univ z)^2/((2:ℝ)^n-1) := by
        field_simp [hN.ne',hNm]
        <;> ring
      _ = _ := by rw [hsq]; ring

#print axioms simplexColumn_gram
end AiMath.Quantum
