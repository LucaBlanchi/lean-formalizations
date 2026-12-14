module

public import AiMath.LittlewoodCollisionAsymptotic
public import AiMath.LittlewoodPrimeDivisorFormula

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen Filter Asymptotics
open scoped Classical

/-- Main term for a fixed prime-order divisor, with the coefficient count
and its necessary arithmetic indicator explicitly retained. -/
noncomputable def primeDivisorLeadingTerm (ell n : ℕ) : ℝ :=
  if ell ∣ n+1 then (1/Real.sqrt (ell:ℝ))*
    (2*(ell:ℝ)/(Real.pi*((n+1:ℕ):ℝ)))^(((ell-1:ℕ):ℝ)/2) else 0

/-- Transfer of (4.3) to the native monic polynomial law, uniformly over all
polynomial degrees and with the full one-power improvement in the error. -/
theorem signProbability_prime_asymptotic {ell : ℕ} (hp : ell.Prime) :
    (fun n : ℕ => signProbability n (fun p => cyclotomic ell ℤ ∣ p)-primeDivisorLeadingTerm ell n)=O[atTop]
      (fun n : ℕ => ((n+1:ℕ):ℝ)^(-((ell-1:ℕ):ℝ)/2-1)) := by
  apply isBigO_of_residue_classes hp.pos
  intro r
  by_cases hr : r.val+1=ell
  · let a : ℝ := -((ell-1:ℕ):ℝ)/2-1
    have hs := (prime_collision_local_limit hp).comp_tendsto
      (nat_affine_tendsto (by omega : 0<1) 1)
    simp only [Function.comp_def,one_mul] at hs
    have hsmall : (fun k : ℕ => ((k+1:ℕ):ℝ)^a)=O[atTop] (fun k : ℕ => (k:ℝ)^a) := by
      simpa only [one_mul] using (nat_affine_rpow_isTheta (by omega : 0<1) 1 a).isBigO
    have hfull := (hs.trans hsmall).trans (nat_affine_rpow_isTheta hp.pos (r.val+1) a).symm.isBigO
    apply hfull.congr'
    · apply Filter.Eventually.of_forall
      intro k
      have hlen : ell*k+r.val=ell*(k+1)-1 := by rw [Nat.mul_add,Nat.mul_one]; omega
      have hcount : ell*k+r.val+1=ell*(k+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      have hdiv : ell ∣ ell*k+r.val+1 := ⟨k+1,hcount⟩
      have hcast : ((ell*k+r.val+1:ℕ):ℝ)=(ell:ℝ)*((k+1:ℕ):ℝ) := by exact_mod_cast hcount
      have hfrac : 2*(ell:ℝ)/(Real.pi*((ell*k+r.val+1:ℕ):ℝ))=2/(Real.pi*((k+1:ℕ):ℝ)) := by
        rw [hcast]
        have hell0 : (ell:ℝ)≠0 := Nat.cast_ne_zero.mpr hp.ne_zero
        field_simp
      change primeCollisionMass ell (k+1)-_=
        signProbability (ell*k+r.val) (fun p => cyclotomic ell ℤ ∣ p)-primeDivisorLeadingTerm ell (ell*k+r.val)
      rw [primeDivisorLeadingTerm,if_pos hdiv,hfrac,hlen,
        signProbability_prime_collision hp (by omega : 1≤k+1)]
    · apply Filter.Eventually.of_forall
      intro k
      simp only [a,Nat.add_assoc]
  · have hnot (k : ℕ) : ¬ell ∣ ell*k+r.val+1 := by
      have hrlt : r.val+1<ell := by have := r.isLt; omega
      intro hd
      have hm := Nat.mod_eq_zero_of_dvd hd
      have he : ell*k+r.val+1=ell*k+(r.val+1) := by omega
      rw [he,Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod,zero_add,
        Nat.mod_eq_of_lt hrlt] at hm
      simp only [Nat.mod_eq_of_lt hrlt] at hm
      omega
    refine isBigO_iff.mpr ⟨0,Filter.Eventually.of_forall (fun k => ?_)⟩
    rw [primeDivisorLeadingTerm,if_neg (hnot k),signProbability_prime_eq_zero hp (hnot k)]
    simp

#print axioms signProbability_prime_asymptotic
end AiMath.Littlewood
