module

public import AiMath.LittlewoodPrimeResidueCriterion
public import AiMath.LittlewoodLinearFactors
public import OdlyzkoPoonen.Probability.FiniteProduct

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped BigOperators Classical

/-- Quotient and remainder identify a complete set of k blocks of length m.
The first coordinate is the actual exponent residue, not an arbitrary block. -/
def residueProductEquiv (k m : ℕ) (hk : 0<k) : Fin (k*m) ≃ Fin k × Fin m where
  toFun i := (⟨i.val%k,Nat.mod_lt _ hk⟩,⟨i.val/k,by
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    simpa only [Nat.mul_comm] using i.isLt⟩)
  invFun v := ⟨k*v.2.val+v.1.val,by have := v.1.isLt; have := v.2.isLt; nlinarith⟩
  left_inv i := by
    apply Fin.ext
    dsimp
    have h := Nat.mod_add_div i.val k
    omega
  right_inv v := by
    apply Prod.ext
    · apply Fin.ext
      simp [Nat.add_mod,Nat.mod_eq_of_lt v.1.isLt]
    · apply Fin.ext
      simp only [Nat.mul_add_div hk,Nat.div_eq_of_lt v.1.isLt,Nat.add_zero]

def residueBlockWordEquiv (k m : ℕ) (hk : 0<k) :
    (Fin (k*m) → Bool) ≃ (Fin k → Fin m → Bool) :=
  (Equiv.arrowCongr (residueProductEquiv k m hk) (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

theorem residueSignSum_eq_block {k m : ℕ} (hk : 0<k)
    (w : Fin (k*m) → Bool) (r : Fin k) :
    residueSignSum k r.val w=∑ j : Fin m,sign (residueBlockWordEquiv k m hk w r j) := by
  let e := residueProductEquiv k m hk
  have h := e.sum_comp (fun p : Fin k × Fin m => if p.1=r then sign (w (e.symm p)) else 0)
  have he (i : Fin (k*m)) : (e i).1=r ↔ i.val%k=r.val := Fin.ext_iff
  simp only [Equiv.symm_apply_apply,he] at h
  rw [Fintype.sum_prod_type] at h
  have hs (r' : Fin k) : (∑ j : Fin m,if r'=r then sign (w (e.symm (r',j))) else 0)=
      (if r'=r then ∑ j : Fin m,sign (w (e.symm (r',j))) else 0) := by
    by_cases hr : r'=r <;> simp [hr]
  simp_rw [hs] at h
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  exact h

/-- Equality of residue sign sums becomes equality of binomial counts,
because every residue block has exactly m independent signs. -/
theorem cyclotomic_prime_dvd_blocks_iff {ell m : ℕ} (hp : ell.Prime)
    (w : Fin (ell*m) → Bool) :
    cyclotomic ell ℤ ∣ fullSignPolynomial w ↔
      ∀ r : Fin ell,trueBitCount (residueBlockWordEquiv ell m hp.pos w r)=
        trueBitCount (residueBlockWordEquiv ell m hp.pos w ⟨ell-1,by have := hp.pos; omega⟩) := by
  rw [cyclotomic_prime_dvd_fullSign_iff hp]
  apply forall_congr'
  intro r
  rw [residueSignSum_eq_block hp.pos w r,
    residueSignSum_eq_block hp.pos w ⟨ell-1,by have := hp.pos; omega⟩]
  have hsum (v : Fin m → Bool) : (∑ j,sign (v j))=(m:ℤ)-2*(trueBitCount v:ℤ) := by
    simpa only [fullSignPolynomial,ofFn_eq_sum_monomial,eval_finsetSum,eval_monomial,one_pow,mul_one] using
      fullSignPolynomial_eval_one v
  rw [hsum,hsum]
  omega

#print axioms cyclotomic_prime_dvd_blocks_iff
end AiMath.Littlewood
