module

public import Matrices.ExceptionalFibreCount
public import Matrices.ExceptionalFibreCount
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Matrices.ExceptionalQ

@[expose] public section

namespace Matrices

open NumberField Finset Polynomial
noncomputable section

def verticalBase (P : ℤ[X]) := P - C (P.coeff 0)

lemma verticalBase_recover (P : ℤ[X]) : verticalBase P + C (P.coeff 0) = P :=
  sub_add_cancel _ _

lemma verticalBase_eq {n : ℕ} (P Q : ℤ[X]) (hp : P.natDegree = n) (hq : Q.natDegree = n)
    (he : ∀ k < n, P.coeff (n-k) = Q.coeff (n-k)) : verticalBase P = verticalBase Q := by
  ext i
  simp only [verticalBase,coeff_sub, coeff_C]
  by_cases hi : i = 0
  · simp [hi]
  by_cases hn : i ≤ n
  · have hh := he (n-i) (by omega)
    rw [Nat.sub_sub_self hn] at hh
    simp [hh,hi]
  simp [hi, coeff_eq_zero_of_natDegree_lt (p := P) (show P.natDegree < i by omega),
    coeff_eq_zero_of_natDegree_lt (p := Q) (show Q.natDegree < i by omega)]

def verticalCost (n D : ℕ) (g : ℤ[X]) (R : ℝ) :=
  ((n-1:ℕ):ℝ)^(exceptionalPrimes n D).card *
    (2 * exceptionalSieveCost (exceptionalCritical n g) D (exceptionalRadical n D) R)

theorem exceptional_vertical_count {n D : ℕ} (hn : 2 ≤ n) {R : ℝ}
    (S : Finset ℤ[X]) (g : ℤ[X]) (h : ∀ P ∈ S, ExceptionalPrimitive n D g (P.coeff 0))
    (he : ∀ P ∈ S, verticalBase P = g)
    (hR : ∀ P ∈ S, |(P.coeff 0:ℝ)| ≤ R)
    (hq : sieveResultant (exceptionalCritical n g) ≠ 0)
    (hs : S.Nonempty) : (S.card:ℝ) ≤ verticalCost n D g R := by
  classical
  obtain ⟨P,hP⟩ := hs
  have hp := h P hP
  let f (Q : ℤ[X]) := Q.coeff 0
  have hi : Set.InjOn f S := by
    intro x hx y hy hxy
    change x.coeff 0 = y.coeff 0 at hxy
    exact (verticalBase_recover x).symm.trans (by rw [he x hx,hxy,← he y hy,verticalBase_recover])
  rw [← card_image_of_injOn hi]
  apply exceptional_constant_count hn g hp.1 hp.2.1 hq (hp.profile hn).positive
  · intro a ha
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp ha
    exact hR _ hQ
  · intro a ha
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp ha
    exact (h Q hQ).profile hn

/-- Finite weighted-box estimate at a prescribed field discriminant.
No squarefreeness or maximal-order assumption is made on the polynomial. -/
theorem exceptional_fixed {n D : ℕ} (hn : 2 ≤ n) (R : ℕ → ℝ)
    (S : Finset ℤ[X]) (hs : S.Nonempty)
    (h : ∀ P ∈ S, ExceptionalPrimitive n D (verticalBase P) (P.coeff 0))
    (hR : ∀ P ∈ S, ∀ j ∈ Icc 2 n, |(P.coeff (n-j):ℝ)| ≤ R j)
    (hq : ∀ P ∈ S, sieveResultant (exceptionalCritical n (verticalBase P)) ≠ 0) :
    ∃ P ∈ S, (S.card:ℝ) ≤ (∏ j ∈ Icc 2 (n-1), exceptionalPrefixCost n D R j) *
      verticalCost n D (verticalBase P) (R n) := by
  classical
  have hd (P : ℤ[X]) (hp : P ∈ S) : ExceptionalDisc n D P :=
    verticalBase_recover P ▸ (h P hp).disc hn
  have hr (P : ℤ[X]) (hp : P ∈ S) : |(P.coeff 0:ℝ)| ≤ R n := by
    simpa using hR P hp n (mem_Icc.mpr ⟨hn,le_rfl⟩)
  obtain ⟨P,hp,hmax⟩ := exists_max_image S (fun Q => verticalCost n D (verticalBase Q) (R n)) hs
  have hL : 0 ≤ verticalCost n D (verticalBase P) (R n) := by
    apply le_trans (Nat.cast_nonneg (α := ℝ) ({P} : Finset ℤ[X]).card)
    apply exceptional_vertical_count hn _ _ _ _ _ (hq P hp) (singleton_nonempty _)
    · simpa using h P hp
    · simp
    · simpa using hr P hp
  refine ⟨P,hp,exceptional_fibre_count hn R S hd ?_ ?_ hL ?_⟩
  · intro Q hQ j hj
    exact hR Q hQ j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans (Nat.sub_le _ _)⟩)
  · intro Q hQ
    simpa only [verticalBase,coeff_sub,coeff_C,ite_eq_right (show n-1 ≠ 0 by omega),sub_zero] using (h Q hQ).2.2.2.1
  · intro A ha hc
    rcases A.eq_empty_or_nonempty with hA|hA
    · simpa [hA] using hL
    obtain ⟨Q,hQ⟩ := hA
    have hu U hU := verticalBase_eq U Q (hd U (ha hU)).2.1 (hd Q (ha hQ)).2.1 (hc U hU Q hQ)
    refine le_trans (exceptional_vertical_count hn A (verticalBase Q) ?_ hu
      (fun U hU => hr U (ha hU)) (hq Q (ha hQ)) ⟨Q,hQ⟩) (hmax _ (ha hQ))
    intro U hU
    rw [← hu U hU]
    exact h U (ha hU)

end
end Matrices

namespace Matrices
open Finset Polynomial
variable {n D : ℕ} {g : ℤ[X]} {a : ℤ}

def exceptionalBudget (n M : ℕ) := (exceptionalWildBound n).factorial * M^n

theorem ExceptionalProfile.dvd_budget (h : ExceptionalProfile n g a D) {M : ℕ}
    (hm : exceptionalRadical n D ∣ M) : D ∣ exceptionalBudget n M := by
  obtain ⟨b,hb,hb'⟩ := h.wild
  apply dvd_trans (b := exceptionalBudget n (exceptionalRadical n D)) _ 
    (mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd hm n))
  unfold exceptionalBudget exceptionalRadical
  rw [← prod_pow]
  conv_lhs => rw [hb']
  exact mul_dvd_mul (Nat.dvd_factorial (mem_Icc.mp hb).1 (mem_Icc.mp hb).2)
    (prod_dvd_prod_of_dvd _ _ fun p hp =>
      pow_dvd_pow p ((mem_Icc.mp (h.tame p hp)).2.trans (Nat.sub_le _ _)))

theorem ExceptionalProfile.mem_budget (h : ExceptionalProfile n g a D) {M : ℕ}
    (hm : exceptionalRadical n D ∣ M) (hM : 0 < M) :
    D ∈ (exceptionalBudget n M).divisors := by
  exact Nat.mem_divisors.mpr ⟨h.dvd_budget hm,
    mul_ne_zero (Nat.factorial_ne_zero _) (pow_ne_zero _ hM.ne')⟩

theorem ExceptionalProfile.mem_Q_budget (h : ExceptionalProfile n g a D)
    (hq : sieveResultant (exceptionalCritical n g) ≠ 0) :
    D ∈ (exceptionalBudget n (sieveResultant (exceptionalCritical n g)).natAbs).divisors :=
  h.mem_budget (Int.natCast_dvd.mp h.obstruction) (Int.natAbs_pos.mpr hq)

theorem exceptional_loss {s : Finset ℕ} (hD : 0 < D) (hs : s ⊆ D.primeFactors)
    (L : ℕ) : L^s.card ≤ D.divisors.card^L := by
  have he : 2^s.card ≤ D.divisors.card := by
    rw [Nat.card_divisors hD.ne', ← prod_const]
    apply le_trans (b := ∏ p ∈ s, (D.factorization p + 1))
    · apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      intro p hp
      have hh := Nat.mem_primeFactors.mp (hs hp)
      have := (hh.1.dvd_iff_one_le_factorization hD.ne').mp hh.2.1
      omega
    · exact prod_le_prod_of_subset_of_one_le₀ hs (fun _ _ => Nat.zero_le _)
        fun p _ _ => Nat.le_add_left _ _
  refine le_trans ?_ (Nat.pow_le_pow_left he L)
  rw [pow_right_comm]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _

theorem exceptional_length_bound {X A : ℝ} (hx : 1 ≤ X) (ha : 0 ≤ A)
    {c : ℕ} (hc : 0 < c) :
    exceptionalLength (A*X) c * min X (c:ℝ) ≤ (2*A+2)*X := by
  have hx0 := zero_le_one.trans hx
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have hv := Nat.floor_le (show 0 ≤ (2*(A*X))/(c:ℝ) by positivity)
  have he : (⌊(2*(A*X))/(c:ℝ)⌋₊:ℝ)*min X (c:ℝ) ≤ 2*(A*X) := by
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)).trans
      ((le_div_iff₀ hc').mp hv)
  unfold exceptionalLength
  push_cast
  linarith [min_le_left X (c:ℝ)]

end Matrices

namespace Matrices
open Finset Polynomial Real

theorem exceptional_exponent {n : ℕ} (hn : 2 ≤ n) :
    (∑ j ∈ Icc 2 (n-1), j) + 1 = n*(n-1)/2 := by
  have he : range n = insert 0 (insert 1 (Icc 2 (n-1))) := by
    ext i
    simp only [mem_insert,mem_range,mem_Icc]
    omega
  rw [← sum_range_id n,he,sum_insert (by simp),sum_insert (by simp),zero_add,add_comm]
  
theorem exceptional_prefix_budget {n D : ℕ} (hn : 2 ≤ n) {g : ℤ[X]} {a : ℤ}
    (h : ExceptionalProfile n g a D) {T A : ℝ} (ht : 1 ≤ T) (ha : 0 ≤ A)
    (hc : (exceptionalRadical n D:ℝ) ≤ T^(n-1)) :
    (∏ j ∈ Icc 2 (n-1), exceptionalPrefixCost n D (fun i => A*T^i) j) * √D ≤
      √(exceptionalWildBound n) *
        (((D.divisors.card:ℝ)^(exceptionalCompletionBound n)) * (2*A+2))^(n-2) *
          T^(n*(n-1)/2-1) := by
  let B := ((D.divisors.card:ℝ)^(exceptionalCompletionBound n)) * (2*A+2)
  let u := exceptionalPrefixCost n D (fun i => A*T^i)
  let v (i : ℕ) := min (T^i) (exceptionalPrefixRadical n D i:ℝ)
  have ht0 := zero_le_one.trans ht
  have hstep j : u j * v j ≤ B * T^j := by
    have hc' : 0 < exceptionalPrefixRadical n D j :=
      prod_pos fun p hv => ((mem_exceptionalPrimes h.positive.ne').mp (mem_filter.mp hv).1).1.pos
    have he := exceptional_loss h.positive
      (show exceptionalPrefixPrimes n D j ⊆ D.primeFactors from
        fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1) (exceptionalCompletionBound n)
    unfold u exceptionalPrefixCost B v
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul (by exact_mod_cast he)
      (exceptional_length_bound (one_le_pow₀ ht) ha hc') (by positivity) (by positivity)
  have hprod : (∏ j ∈ Icc 2 (n-1), u j) * (∏ j ∈ Icc 2 (n-1), v j) ≤
      B^(n-2) * T^(n*(n-1)/2-1) := by
    rw [← prod_mul_distrib]
    apply le_trans (b := ∏ j ∈ Icc 2 (n-1), B*T^j)
    · apply prod_le_prod₀ _ (fun j _ => hstep j)
      intro i _
      unfold u exceptionalPrefixCost v
      positivity
    rw [prod_mul_distrib,prod_const,Nat.card_Icc,prod_pow_eq_pow_sum,
      Nat.sub_add_cancel (by omega : 1 ≤ n),← exceptional_exponent hn, Nat.add_sub_cancel]
  have hs : √D ≤ √(exceptionalWildBound n) * ∏ j ∈ Icc 2 (n-1), v j := by
    have hl := sqrt_le_sqrt (exceptional_profile_savings hn h ht hc)
    rw [sqrt_mul (Nat.cast_nonneg _), sqrt_sq (show 0 ≤ ∏ j ∈ Icc 2 (n-1), v j by
      exact prod_nonneg fun j _ => by unfold v; positivity)] at hl
    exact hl
  refine le_trans (mul_le_mul_of_nonneg_left hs
    (prod_nonneg fun j _ => by unfold exceptionalPrefixCost; positivity)) ?_
  rw [mul_left_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left hprod (sqrt_nonneg _)

end Matrices

