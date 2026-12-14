module

public import AiMath.LittlewoodQuantitativeCyclotomicPool
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

namespace AiMath.Littlewood
open Polynomial UniqueFactorizationMonoid OdlyzkoPoonen Filter
open scoped Classical Topology

theorem int_X_mahler_eq_one : ((X:ℤ[X]).map (Int.castRingHom ℂ)).mahlerMeasure=1 := by
  simpa using (mahlerMeasure_X_sub_C (0:ℂ))

theorem normalized_monic_of_unit_leadingCoeff {p : ℤ[X]} (hnorm : normalize p=p)
    (hu : IsUnit p.leadingCoeff) : p.Monic := by
  rw [← hnorm,Monic,leadingCoeff_normalize]
  exact normalize_eq_one.mpr hu

/-- Integer content and nonmonic irreducibles cost at least log 2 in
Mahler measure. They cannot be lost when D itself is not monic. -/
theorem two_le_mahler_of_nonunit_leadingCoeff {p : ℤ[X]} (hp : p≠0)
    (hu : ¬IsUnit p.leadingCoeff) : 2≤(p.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have hz : p.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr hp
  have habs : (2:ℤ)≤|p.leadingCoeff| := by
    rw [Int.isUnit_iff] at hu
    by_cases hl : 0≤p.leadingCoeff
    · rw [abs_of_nonneg hl]
      omega
    · rw [abs_of_neg (lt_of_not_ge hl)]
      omega
  have hnorm : (2:ℝ)≤‖(p.map (Int.castRingHom ℂ)).leadingCoeff‖ := by
    rw [leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int,eq_intCast,Complex.norm_intCast]
    exact_mod_cast habs
  exact hnorm.trans (leadingCoeff_le_mahlerMeasure _)

/-- Uniform quantitative gap for every normalized irreducible integer
polynomial of measure greater than one, including constant prime factors
and irreducibles with nonunit leading coefficient. -/
theorem exists_normalized_irreducible_log_mahler_gap :
    ∃ c : ℝ, 0<c ∧ ∃ N₀ : ℕ, 2≤N₀ ∧ ∀ N : ℕ, N₀≤N →
      1≤Real.log (N:ℝ) ∧ ∀ p : ℤ[X], Irreducible p → normalize p=p → p.natDegree≤N →
        1<(p.map (Int.castRingHom ℂ)).mahlerMeasure →
        c/Real.log (N:ℝ)^3≤Real.log (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
  obtain ⟨c,hc,N₀,hN₀,hgap⟩ := exists_uniform_quantitative_log_mahler_bound
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp (ht.eventually_ge_atTop 1)
  refine ⟨min c (Real.log 2),lt_min hc (Real.log_pos (by norm_num)),max N₀ N₁,
    hN₀.trans (le_max_left _ _),?_⟩
  intro N hN
  have hl : 1≤Real.log (N:ℝ) := hN₁ N ((le_max_right _ _).trans hN)
  have hl0 : 0<Real.log (N:ℝ) := by linarith
  refine ⟨hl,?_⟩
  intro p hp hnorm hdeg hM
  by_cases hu : IsUnit p.leadingCoeff
  · have hm := normalized_monic_of_unit_leadingCoeff hnorm hu
    have hconst : p.coeff 0≠0 := by
      intro hz
      have hassoc := (irreducible_X : Irreducible (X:ℤ[X])).associated_of_dvd hp (X_dvd_iff.mpr hz)
      have he := eq_of_monic_of_associated (monic_X : (X:ℤ[X]).Monic) hm hassoc
      rw [← he,int_X_mahler_eq_one] at hM
      exact (lt_irrefl 1 hM)
    have hcyc : ¬HasCyclotomicDivisor p := by
      intro hh
      obtain ⟨k,_hk,he⟩ := normalized_irreducible_cyclotomic_eq hp hnorm hh
      have hcm : ((cyclotomic k ℤ).map (Int.castRingHom ℂ)).mahlerMeasure=1 := by
        simpa only [algebraMap_int_eq] using (cyclotomic_mahlerMeasure_eq_one (R:=ℤ) k)
      rw [he,hcm] at hM
      exact (lt_irrefl 1 hM)
    have hq : Irreducible (p.map (Int.castRingHom ℚ)) :=
      (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hp
    exact (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (hgap hm hq hconst hcyc N ((le_max_left _ _).trans hN) hdeg)
  · have h2 := two_le_mahler_of_nonunit_leadingCoeff hp.ne_zero hu
    calc
      min c (Real.log 2)/Real.log (N:ℝ)^3≤min c (Real.log 2) := by
        apply div_le_self (le_of_lt (lt_min hc (Real.log_pos (by norm_num))))
        exact one_le_pow₀ hl
      _≤Real.log 2 := min_le_right _ _
      _≤_ := Real.log_le_log (by norm_num) h2

#print axioms exists_normalized_irreducible_log_mahler_gap
end AiMath.Littlewood
