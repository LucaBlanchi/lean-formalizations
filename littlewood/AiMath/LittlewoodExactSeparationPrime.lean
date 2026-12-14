module

public import AiMath.LittlewoodDyadicRootSeparation
public import AiMath.LittlewoodUniformAmplifiedMahler
public import OdlyzkoPoonen.Polynomial.UniformResidueDeterminingPrime

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen Filter
open scoped Classical Topology

/-- The manuscript's literal prime interval, with the full Mahler-size
condition needed to rule out sparse ternary multiples. Polynomial degree
and sparse-multiple degree are both bounded by n. -/
theorem exists_exact_log_four_residue_determining_prime :
    ∃ N : ℕ, 3≤N ∧ ∀ n : ℕ, N≤n → ∀ J : ℤ[X], J.Monic →
      Irreducible (J.map (Int.castRingHom ℚ)) → J.coeff 0≠0 →
      (¬HasCyclotomicDivisor J) → J.natDegree≤n →
      ∃ q : ℕ, q.Prime ∧ Real.log (n:ℝ)^4<(q:ℝ) ∧
        (q:ℝ)≤2*Real.log (n:ℝ)^4 ∧ 4*q≤n ∧ IsResidueDeterminingFactor n q J := by
  obtain ⟨N₁,_hN₁,hsep⟩ := exists_log_four_dyadic_root_separation_threshold
  obtain ⟨N₂,_hN₂,hmahler⟩ := exists_uniform_amplified_log_mahler_bound
  obtain ⟨N₃,_hN₃,hscale⟩ := exists_threshold_logarithmic_prime_scale 1
  let N := max 3 (max N₁ (max N₂ N₃))
  refine ⟨N,le_max_left _ _,?_⟩
  intro n hn J hJ hirr hconst hcyc hdeg
  have hn3 : 3≤n := (le_max_left _ _).trans hn
  have hn₁ : N₁≤n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₂ : N₂≤n := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn₃ : N₃≤n := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  obtain ⟨hl,hm⟩ := hmahler n hn₂
  have hM := hm J hJ hirr hconst hcyc hdeg
  obtain ⟨_hl,hsmall⟩ := hscale n hn₃
  obtain ⟨q,hq,hlo,hhi,hrootsep⟩ := hsep n hn₁ J hJ hirr hconst hdeg
  have hqn : 4*q≤n := by
    have hL4 : 0≤Real.log (n:ℝ)^4 := by positivity
    have hR : (4:ℝ)*q≤n := by nlinarith
    exact_mod_cast hR
  refine ⟨q,hq,hlo,hhi,hqn,hJ,hirr,hrootsep,?_⟩
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hl0 : 0<Real.log (n:ℝ) := by linarith
  have hid : Real.log (n:ℝ)^4*(2/Real.log (n:ℝ)^3)=2*Real.log (n:ℝ) := by
    field_simp
  have hmul := mul_lt_mul_of_pos_right hlo (by positivity : 0<2/Real.log (n:ℝ)^3)
  rw [hid] at hmul
  have hqlog : (q:ℝ)*(2/Real.log (n:ℝ)^3)≤(q:ℝ)*Real.log (J.map (Int.castRingHom ℂ)).mahlerMeasure :=
    mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg q)
  have hnM : (n:ℝ)<(J.map (Int.castRingHom ℂ)).mahlerMeasure^q := by
    apply (Real.lt_pow_iff_log_lt hn0 (mahlerMeasure_pos_of_ne_zero (hJ.map _).ne_zero)).mpr
    nlinarith
  have hroot : Real.sqrt ((n+q+1:ℕ):ℝ)≤(n:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hn0.le,?_⟩
    have hqnR : (q:ℝ)≤n := by exact_mod_cast (show q≤n by omega)
    have hsq : (3:ℝ)*n≤(n:ℝ)^2 := by
      have h := Nat.mul_le_mul_right n hn3
      simpa only [pow_two] using (show (3:ℝ)*n≤(n:ℝ)*(n:ℝ) by exact_mod_cast h)
    push_cast
    nlinarith
  exact hroot.trans_lt hnM

#print axioms exists_exact_log_four_residue_determining_prime
end AiMath.Littlewood
