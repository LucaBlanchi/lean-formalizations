module

public import AiMath.LittlewoodDyadicPrimeGrowth
public import OdlyzkoPoonen.Polynomial.RootPowerBadPrimes

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen Filter
open scoped Classical BigOperators Topology

/-- The bad-prime product bound applies on any interval, without forcing
a larger fixed-ratio interval. -/
theorem exists_root_separating_prime_of_product_lt {J : ℤ[X]} (hJ : J.Monic)
    (hirr : Irreducible (J.map (Int.castRingHom ℚ))) (hconst : J.coeff 0≠0)
    (a b : ℕ) (hprod : 2*J.natDegree^4<primeIntervalProduct a b) :
    ∃ q : ℕ, q.Prime ∧ a<q ∧ q≤b ∧ RootPowerSeparates J q := by
  by_contra! hno
  have hbad : ∀ q∈primesInInterval a b,¬RootPowerSeparates J q := by
    intro q hq
    obtain ⟨hp,hlo,hhi⟩ := mem_primesInInterval.mp hq
    exact hno q hp hlo hhi
  have hbound := prod_bad_integer_root_power_primes_le hJ hirr hconst
    (primesInInterval a b) (fun q hq => (mem_primesInInterval.mp hq).1) hbad
  exact (not_lt_of_ge hbound) hprod

/-- The exact prime interval in the manuscript for the root-collision
part of the separation lemma. Flooring T ensures q≤2T, with no endpoint
loss from a ceiling. The threshold is chosen before the polynomial. -/
theorem exists_log_four_dyadic_root_separation_threshold :
    ∃ N : ℕ, 2≤N ∧ ∀ n : ℕ, N≤n → ∀ J : ℤ[X], J.Monic →
      Irreducible (J.map (Int.castRingHom ℚ)) → J.coeff 0≠0 → J.natDegree≤n →
      ∃ q : ℕ, q.Prime ∧ Real.log (n:ℝ)^4<(q:ℝ) ∧
        (q:ℝ)≤2*Real.log (n:ℝ)^4 ∧ RootPowerSeparates J q := by
  obtain ⟨a₀,ha₀⟩ := eventually_atTop.mp eventually_exp_le_dyadic_prime_product
  let η := Real.log 4/6
  have hη : 0<η := by dsimp [η]; exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hη1 : η≤1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    dsimp [η]
    linarith
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (ht.eventually_ge_atTop (max 2 (max ((a₀:ℝ)+1) (10/η))))
  refine ⟨max 2 N,le_max_left _ _,?_⟩
  intro n hn J hJ hirr hconst hdeg
  let L := Real.log (n:ℝ)
  let a := Nat.floor (L^4)
  have hL := hN n ((le_max_right _ _).trans hn)
  have hL2 : 2≤L := (le_max_left _ _).trans hL
  have hLa : (a₀:ℝ)+1≤L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLη : 10/η≤L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hL0 : 0≤L := by linarith
  have hL1 : 1≤L := by linarith
  have hL4 : L≤L^4 := by simpa using pow_le_pow_right₀ hL1 (by norm_num : 1≤4)
  have ha : a₀≤a := Nat.le_floor (show (a₀:ℝ)≤L^4 by linarith)
  have hηL : 10≤η*L := by have := (div_le_iff₀ hη).mp hLη; nlinarith
  have hquad : L^2≤L^4 := pow_le_pow_right₀ hL1 (by norm_num)
  have hηT : 10*L≤η*L^4 := by
    calc
      10*L≤(η*L)*L := mul_le_mul_of_nonneg_right hηL hL0
      _=η*L^2 := by ring
      _≤_ := mul_le_mul_of_nonneg_left hquad hη.le
  have hfloor : L^4<(a:ℝ)+1 := Nat.lt_floor_add_one _
  have hηfloor := mul_lt_mul_of_pos_left hfloor hη
  have hlead : 1+4*L<η*(a:ℝ) := by nlinarith
  have hd : 0<J.natDegree := by
    have hd := hirr.natDegree_pos
    rwa [hJ.natDegree_map] at hd
  have hd0 : (0:ℝ)<J.natDegree := by exact_mod_cast hd
  have hlogs : Real.log (J.natDegree:ℝ)≤L :=
    Real.log_le_log hd0 (by exact_mod_cast hdeg)
  have hlog2 : Real.log 2≤1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hbadLog : Real.log (2*(J.natDegree:ℝ)^4)<η*(a:ℝ) := by
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (pow_ne_zero _ hd0.ne'),Real.log_pow]
    norm_num
    nlinarith
  have hgrowth := ha₀ a ha
  have hprodR : 2*(J.natDegree:ℝ)^4<(primeIntervalProduct a (2*a):ℝ) := by
    calc
      _=Real.exp (Real.log (2*(J.natDegree:ℝ)^4)) := (Real.exp_log (by positivity)).symm
      _<Real.exp (η*(a:ℝ)) := Real.exp_lt_exp.mpr hbadLog
      _≤_ := hgrowth
  have hprod : 2*J.natDegree^4<primeIntervalProduct a (2*a) := by exact_mod_cast hprodR
  obtain ⟨q,hq,hlo,hhi,hsep⟩ := exists_root_separating_prime_of_product_lt hJ hirr hconst a (2*a) hprod
  refine ⟨q,hq,?_,?_,hsep⟩
  · exact hfloor.trans_le (by exact_mod_cast (show a+1≤q by omega))
  · have hqR : (q:ℝ)≤2*(a:ℝ) := by exact_mod_cast hhi
    exact hqR.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (pow_nonneg hL0 4)) (by norm_num))

#print axioms exists_log_four_dyadic_root_separation_threshold
end AiMath.Littlewood
