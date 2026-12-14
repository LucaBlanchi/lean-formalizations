module

public import AiMath.LittlewoodModel

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

theorem signPolynomial_monic {N : ℕ} (v : Fin N → Bool) : (signPolynomial v).Monic := by
  simpa only [signPolynomial,add_comm] using
    (monic_X_pow_add (ofFn_degree_lt (fun i : Fin N => sign (v i))))

theorem signPolynomial_natDegree {N : ℕ} (v : Fin N → Bool) : (signPolynomial v).natDegree=N := by
  unfold signPolynomial
  rw [natDegree_add_eq_right_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using (ofFn_degree_lt (fun i : Fin N => sign (v i)))

theorem signPolynomial_constant_sign {N : ℕ} (v : Fin N → Bool) :
    (signPolynomial v).coeff 0=1 ∨ (signPolynomial v).coeff 0= -1 := by
  by_cases hN : 0<N
  · exact (signPolynomial_spec v).2.1 0 hN
  · left
    have he : N=0 := by omega
    simpa only [he] using (signPolynomial_spec v).1

end AiMath.Littlewood
