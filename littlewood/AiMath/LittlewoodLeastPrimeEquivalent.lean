module

public import AiMath.LittlewoodLeastPrimeError

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen Filter Asymptotics
open scoped Classical Topology

/-- One inverse power is genuinely negligible relative to a fixed real
power, along the full coefficient-count sequence. -/
theorem add_one_rpow_one_power_smaller (a : ℝ) :
    (fun n : ℕ => ((n+1:ℕ):ℝ)^(a-1))=o[atTop]
      (fun n : ℕ => ((n+1:ℕ):ℝ)^a) := by
  have hn (n : ℕ) : (0:ℝ)<((n+1:ℕ):ℝ) := by positivity
  apply (isLittleO_iff_tendsto (fun n h => False.elim ((Real.rpow_pos_of_pos (hn n) a).ne' h))).mpr
  have hN : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop := by
    simpa only [Function.comp_def,one_mul] using tendsto_natCast_atTop_atTop.comp
      (nat_affine_tendsto (by omega : 0<1) 1)
  have ht : Tendsto (fun n : ℕ => 1/((n+1:ℕ):ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hN
  apply ht.congr'
  apply Filter.Eventually.of_forall
  intro n
  have hp : ((n+1:ℕ):ℝ)^a≠0 := (Real.rpow_pos_of_pos (hn n) a).ne'
  dsimp only
  rw [Real.rpow_sub (hn n),Real.rpow_one]
  field_simp

/-- The last equivalent of Corollary 1.2. The preceding NeBot theorem
separately verifies that the arithmetic filter is nonvacuous. -/
theorem least_prime_reducibility_equivalent {ell : ℕ} (hp : ell.Prime) (hell : Odd ell) :
    Asymptotics.IsEquivalent (leastPrimeFilter ell)
      (fun n : ℕ => signProbability n ReducibleOverRat) (corollary12LeastPrimeTerm ell) := by
  let a : ℝ := -((ell-1:ℕ):ℝ)/2
  let c : ℝ := (2/Real.sqrt (ell:ℝ))*(2*(ell:ℝ)/Real.pi)^(((ell-1:ℕ):ℝ)/2)
  have hell0 : (0:ℝ)<ell := by exact_mod_cast hp.pos
  have hc : 0<c := by dsimp [c]; positivity
  have hterm (n : ℕ) : corollary12LeastPrimeTerm ell n=c*((n+1:ℕ):ℝ)^a := by
    have he : 2*(ell:ℝ)/(Real.pi*((n+1:ℕ):ℝ))=
        (2*(ell:ℝ)/Real.pi)/((n+1:ℕ):ℝ) := by ring
    dsimp only [corollary12LeastPrimeTerm,c,a]
    rw [he,Real.div_rpow (by positivity : (0:ℝ)≤2*(ell:ℝ)/Real.pi) (Nat.cast_nonneg (n+1)),
      neg_div,Real.rpow_neg (Nat.cast_nonneg (n+1))]
    ring
  have hsmall := Asymptotics.IsLittleO.const_mul_right hc.ne' (add_one_rpow_one_power_smaller a)
  have hsmallF := hsmall.mono (leastPrimeFilter_le_atTop ell)
  have herror := least_prime_reducibility_error hp hell
  have he : -((ell+1:ℕ):ℝ)/2=a-1 := by
    dsimp only [a]
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub hp.pos,Nat.cast_one]
    ring
  rw [he] at herror
  have h := herror.trans_isLittleO hsmallF
  change (fun n : ℕ => signProbability n ReducibleOverRat-corollary12LeastPrimeTerm ell n)=o[leastPrimeFilter ell]
    (corollary12LeastPrimeTerm ell)
  exact h.congr' Filter.EventuallyEq.rfl (Filter.Eventually.of_forall (fun n => (hterm n).symm))

theorem corollary_12_least_prime_expansion : Corollary12LeastPrimeExpansion := by
  intro ell hp hell
  exact least_prime_reducibility_equivalent hp hell

/-- All three quantitative conclusions of the preprint's corollary. -/
theorem corollary_12_quantitative : Corollary12Quantitative :=
  ⟨corollary_12_expansion,corollary_12_odd_expansion,corollary_12_least_prime_expansion⟩

#print axioms corollary_12_quantitative
end AiMath.Littlewood
