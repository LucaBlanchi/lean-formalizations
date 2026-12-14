module

public import AiMath.LittlewoodFullSignModel
public import AiMath.LittlewoodSparseReversal

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical BigOperators

/-- Aperiodic correlation at nonnegative lag k of the length n+1 coefficient
window, with coefficients outside the window discarded. -/
noncomputable def aperiodicCorrelation (n : ℕ) (p : ℤ[X]) (k : ℕ) : ℤ :=
  ∑ j∈Finset.range (n+1-k),p.coeff j*p.coeff (j+k)

/-- The ambient reversal keeps the prescribed sequence length even for a
competitor whose last coefficient is zero. -/
noncomputable def ambientAutocorrelation (n : ℕ) (p : ℤ[X]) : ℤ[X] := p*reflect n p

theorem aperiodicCorrelation_eq_coefficient (n : ℕ) (p : ℤ[X]) {k : ℕ} (hk : k≤n) :
    aperiodicCorrelation n p k=(ambientAutocorrelation n p).coeff (n-k) := by
  rw [ambientAutocorrelation,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i*(reflect n p).coeff j)]
  unfold aperiodicCorrelation
  have hlen : n+1-k=n-k+1 := by omega
  rw [hlen]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j≤n-k := by have := Finset.mem_range.mp hj; omega
  rw [coeff_reflect,revAt_le (by omega)]
  congr 2
  omega

theorem ambientAutocorrelation_degree_le (n : ℕ) (p : ℤ[X]) (hp : p.natDegree≤n) :
    (ambientAutocorrelation n p).natDegree≤n+n := by
  have hr : (reflect n p).natDegree≤n := natDegree_reflect_le.trans (max_le (le_refl _) hp)
  exact (natDegree_mul_le).trans (Nat.add_le_add hp hr)

theorem ambientAutocorrelation_reflect (n : ℕ) (p : ℤ[X]) (hp : p.natDegree≤n) :
    reflect (n+n) (ambientAutocorrelation n p)=ambientAutocorrelation n p := by
  have hr : (reflect n p).natDegree≤n := natDegree_reflect_le.trans (max_le (le_refl _) hp)
  rw [ambientAutocorrelation,reflect_mul p (reflect n p) hp hr,reflect_reflect,mul_comm]

/-- Nonnegative lags determine the entire fixed-length reciprocal product;
negative lags add no independent information. -/
theorem aperiodicCorrelation_eq_iff_ambient_product {n : ℕ} {p q : ℤ[X]}
    (hp : p.natDegree≤n) (hq : q.natDegree≤n) :
    (∀ k : ℕ,k≤n → aperiodicCorrelation n p k=aperiodicCorrelation n q k) ↔
      ambientAutocorrelation n p=ambientAutocorrelation n q := by
  constructor
  · intro h
    have hlow : ∀ k : ℕ,k≤n → (ambientAutocorrelation n p).coeff k=(ambientAutocorrelation n q).coeff k := by
      intro k hk
      have he := h (n-k) (Nat.sub_le n k)
      rw [aperiodicCorrelation_eq_coefficient n p (Nat.sub_le n k),
        aperiodicCorrelation_eq_coefficient n q (Nat.sub_le n k),Nat.sub_sub_self hk] at he
      exact he
    ext k
    by_cases hkn : k≤n
    · exact hlow k hkn
    by_cases hk2 : k≤n+n
    · have hP := congrArg (fun r : ℤ[X] => r.coeff k) (ambientAutocorrelation_reflect n p hp)
      have hQ := congrArg (fun r : ℤ[X] => r.coeff k) (ambientAutocorrelation_reflect n q hq)
      rw [coeff_reflect,revAt_le hk2] at hP hQ
      exact hP.symm.trans ((hlow (n+n-k) (by omega)).trans hQ)
    · rw [coeff_eq_zero_of_natDegree_lt ((ambientAutocorrelation_degree_le n p hp).trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt ((ambientAutocorrelation_degree_le n q hq).trans_lt (by omega))]
  · intro h k hk
    rw [aperiodicCorrelation_eq_coefficient n p hk,aperiodicCorrelation_eq_coefficient n q hk,h]

theorem aperiodicCorrelation_last_lag (n : ℕ) (p : ℤ[X]) :
    aperiodicCorrelation n p n=p.coeff 0*p.coeff n := by
  simp [aperiodicCorrelation]

/-- Every length n+1 integer vector gives a polynomial of degree at most n,
and every such polynomial is recovered from its coefficient vector. -/
theorem ofFn_coefficient_window {n : ℕ} (p : ℤ[X]) (hp : p.natDegree≤n) :
    ofFn (n+1) (fun i => p.coeff i.val)=p := by
  ext k
  by_cases hk : k<n+1
  · rw [ofFn_coeff_eq_val_of_lt _ hk]
  · rw [ofFn_coeff_eq_zero_of_ge _ (by omega),coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega))]

/-- The fixed-length definition is invariant under an overall sign. -/
theorem ambientAutocorrelation_neg (n : ℕ) (p : ℤ[X]) :
    ambientAutocorrelation n (-p)=ambientAutocorrelation n p := by
  simp [ambientAutocorrelation,reflect_neg]

#print axioms aperiodicCorrelation_eq_iff_ambient_product
end AiMath.Littlewood
