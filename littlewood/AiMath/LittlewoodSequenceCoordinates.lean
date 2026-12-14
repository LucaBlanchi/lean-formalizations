module

public import AiMath.LittlewoodAperiodicCorrelation

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

/-- Ambient polynomial reversal is exactly reversal of the integer array,
even when an endpoint vanishes. -/
theorem reflect_ofFn_window (n : ℕ) (u : Fin (n+1) → ℤ) :
    reflect n (ofFn (n+1) u)=ofFn (n+1) (fun i => u i.rev) := by
  ext k
  rw [coeff_reflect]
  by_cases hk : k≤n
  · rw [revAt_le hk,ofFn_coeff_eq_val_of_lt _ (by omega),ofFn_coeff_eq_val_of_lt _ (by omega)]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  · rw [revAt_eq_self_of_lt (by omega),ofFn_coeff_eq_zero_of_ge _ (by omega),
      ofFn_coeff_eq_zero_of_ge _ (by omega)]

/-- Multiplication of an integer array by −1 is polynomial negation. -/
theorem ofFn_neg_window (n : ℕ) (u : Fin (n+1) → ℤ) :
    ofFn (n+1) (fun i => -u i)=-ofFn (n+1) u := by
  ext k
  by_cases hk : k<n+1
  · rw [coeff_neg,ofFn_coeff_eq_val_of_lt _ hk,ofFn_coeff_eq_val_of_lt _ hk]
  · rw [coeff_neg,ofFn_coeff_eq_zero_of_ge _ (by omega),ofFn_coeff_eq_zero_of_ge _ (by omega),neg_zero]

#print axioms reflect_ofFn_window
end AiMath.Littlewood
