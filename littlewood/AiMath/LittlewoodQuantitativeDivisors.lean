module

public import AiMath.LittlewoodDivisorCutoffOptimization

@[expose] public section

namespace AiMath.Littlewood
open Polynomial Filter
open scoped Classical Topology BigOperators

/-- The sharper explicit uniform monic-divisor count in manuscript §2.1.
D need not be monic or primitive. Both repeated factors and integer content
are included. The constants are independent of D and its factorization. -/
theorem uniform_quantitative_monic_divisor_count :
    ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ, 2≤N₀ ∧ ∀ N : ℕ, N₀≤N → ∀ D : ℤ[X],
      D≠0 → D.natDegree≤N → (∑ i∈D.support,D.coeff i^2)≤4*(N+1:ℤ) →
      (Nat.card (MonicDivisor D):ℝ)≤Real.exp
        (C*((N:ℝ)^((2:ℝ)/3)*Real.log (N:ℝ)+Real.log (N:ℝ)^4)) := by
  obtain ⟨c,hc,N₀,hN₀,hbound⟩ := exists_quantitative_divisor_exponent_bound
  let C := max (8+Real.log 2) (3*Real.log 2/c)
  have hC : 0<C := lt_of_lt_of_le
    (by have := Real.log_pos (by norm_num : (1:ℝ)<2); linarith : 0<8+Real.log 2)
    (le_max_left _ _)
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp (ht.eventually_ge_atTop 1)
  refine ⟨C,hC,max N₀ N₁,hN₀.trans (le_max_left _ _),?_⟩
  intro N hN D hD hdeg hnorm
  have hn₀ : N₀≤N := (le_max_left _ _).trans hN
  have hl : 1≤Real.log (N:ℝ) := hN₁ N ((le_max_right _ _).trans hN)
  obtain ⟨L,hL⟩ := quantitative_divisor_cutoff (hN₀.trans hn₀) hc hl
  exact (hbound N hn₀ L D hD hdeg hnorm).trans (Real.exp_le_exp.mpr hL)

#print axioms uniform_quantitative_monic_divisor_count
end AiMath.Littlewood
