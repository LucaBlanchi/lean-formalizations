module

public import AiMath.LittlewoodAmplifiedMahler
public import OdlyzkoPoonen.Analysis.BoundedDegreeMahlerGap

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen Filter
open scoped Classical Topology

/-- The coefficient-two gap uses the ambient degree uniformly. Low-degree
exceptions are handled by a fixed positive bounded-degree gap, with the
ambient threshold chosen before J. -/
theorem exists_uniform_amplified_log_mahler_bound :
    ∃ N : ℕ, 2≤N ∧ ∀ n : ℕ, N≤n → 1≤Real.log (n:ℝ) ∧
      ∀ J : ℤ[X], J.Monic → Irreducible (J.map (Int.castRingHom ℚ)) →
        J.coeff 0≠0 → (¬HasCyclotomicDivisor J) → J.natDegree≤n →
        2/Real.log (n:ℝ)^3≤Real.log (J.map (Int.castRingHom ℂ)).mahlerMeasure := by
  obtain ⟨D,hD,hlarge⟩ := exists_threshold_amplified_mahler_large_degree
  obtain ⟨ε,hε,hsmall⟩ := exists_pos_noncyclotomic_log_mahler_gap_bounded_degree D
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (max 1 (2/ε)))
  refine ⟨max 2 N,le_max_left _ _,?_⟩
  intro n hn
  have hln := hN n ((le_max_right _ _).trans hn)
  have hl : 1≤Real.log (n:ℝ) := (le_max_left _ _).trans hln
  have hl0 : 0<Real.log (n:ℝ) := by linarith
  refine ⟨hl,?_⟩
  intro J hJ hirr hconst hcyc hdeg
  have hd : 0<J.natDegree := by have h := hirr.natDegree_pos; rwa [hJ.natDegree_map] at h
  by_cases hbig : D≤J.natDegree
  · have hd2 : 2≤J.natDegree := hD.trans hbig
    have hld0 : 0<Real.log (J.natDegree:ℝ) := Real.log_pos (by exact_mod_cast hd2)
    have hlogs : Real.log (J.natDegree:ℝ)≤Real.log (n:ℝ) :=
      Real.log_le_log (by exact_mod_cast hd) (by exact_mod_cast hdeg)
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ hld0.le hlogs 3)).trans (hlarge hJ hirr hconst hcyc hbig)
  · have hX : ¬X∣J := fun h => hconst (X_dvd_iff.mp h)
    have hgap := hsmall J hd (by omega) hX hcyc
    apply le_trans _ hgap
    apply (div_le_iff₀ (pow_pos hl0 3)).mpr
    have htwo : 2/ε≤Real.log (n:ℝ) := (le_max_right _ _).trans hln
    have hdom : 2≤ε*Real.log (n:ℝ) := by have := (div_le_iff₀ hε).mp htwo; nlinarith
    exact hdom.trans (mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hl (by norm_num : 1≤3)) hε.le)

#print axioms exists_uniform_amplified_log_mahler_bound
end AiMath.Littlewood
