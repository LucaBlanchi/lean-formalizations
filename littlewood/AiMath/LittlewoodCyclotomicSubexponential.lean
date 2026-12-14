module

public import AiMath.LittlewoodCyclotomicProductCount

@[expose] public section

namespace AiMath.Littlewood
open scoped Classical

/-- The subexponential count stated in §2.1, including all products of degree
at most N and every multiplicity. For each epsilon, one threshold works for
the entire family rather than for a preselected list of orders. -/
theorem cyclotomic_product_subexponential_count (ε : ℝ) (hε : 0<ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N →
      (Nat.card (CyclotomicProductFamily N):ℝ)≤Real.exp (ε*N) := by
  let t := Real.exp (-(ε/2))
  have ht : 0<t := Real.exp_pos _
  have ht1 : t<1 := Real.exp_lt_one_iff.mpr (by linarith)
  let A := totientWeightBound t/(1-t)
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (2*A/ε)
  refine ⟨N₀,?_⟩
  intro N hN
  have hNreal : (N₀:ℝ)≤N := by exact_mod_cast hN
  have hscale : 2*A<(N:ℝ)*ε := (div_lt_iff₀ hε).mp (hN₀.trans_le hNreal)
  have hweight := cyclotomic_product_weighted_count N t ht ht1
  have hpow : t^N=Real.exp (-ε*N/2) := by
    dsimp [t]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hpow] at hweight
  calc
    _ ≤ Real.exp A/Real.exp (-ε*N/2) := (le_div_iff₀ (Real.exp_pos _)).mpr hweight
    _ = Real.exp (A+ε*N/2) := by rw [← Real.exp_sub]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

#print axioms cyclotomic_product_subexponential_count
end AiMath.Littlewood
