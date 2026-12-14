module

public import AiMath.LittlewoodDivisorBound
public import OdlyzkoPoonen.Analysis.LogarithmicScale

@[expose] public section

namespace AiMath.Littlewood
open Polynomial Filter
open scoped BigOperators Classical Topology

/-- A fixed affine logarithmic cost is smaller than every positive linear
cost. The successor avoids a logarithm at zero. -/
theorem eventually_affine_log_succ_le (K B ε : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, K*Real.log (N+1:ℝ)+B ≤ ε*N := by
  have ht : Tendsto (fun N : ℕ => (2*K+B)*Real.log (N:ℝ)/(N:ℝ)) atTop (𝓝 0) := by
    simpa only [pow_one,mul_zero,mul_div_assoc] using
      (OdlyzkoPoonen.tendsto_log_nat_pow_div_nat 1).const_mul (2*K+B)
  have hl : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hl.eventually_ge_atTop 1,
    ht.eventually_le_const hε] with N hN hlog hsmall
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hdom : (2*K+B)*Real.log (N:ℝ) ≤ ε*N := (div_le_iff₀ hN0).mp hsmall
  have hlog2 : Real.log 2 ≤ Real.log (N:ℝ) := Real.log_le_log (by norm_num) hN2
  have hsucc : Real.log (N+1:ℝ) ≤ 2*Real.log (N:ℝ) := by
    calc
      _ ≤ Real.log (2*(N:ℝ)) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + Real.log (N:ℝ) := Real.log_mul (by norm_num) hN0.ne'
      _ ≤ _ := by linarith
  nlinarith

/-- The uniform exp(o(N)) monic-divisor estimate used in manuscript §2.1.
The threshold is chosen before D, and hence is uniform over every nonzero
integer polynomial satisfying the degree and squared-norm bounds.

This proof uses finite bounded-degree Mahler pools. It proves the qualitative
estimate needed for Lemma 2.1 without claiming the sharper quantitative rate
in the manuscript's cyclotomic/Dobrowolski calculation. -/
theorem uniform_subexponential_monic_divisor_count :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ D : ℤ[X],
      D ≠ 0 → D.natDegree ≤ N →
      (∑ i ∈ D.support, D.coeff i^2) ≤ 4*(N+1:ℤ) →
      (Nat.card (MonicDivisor D):ℝ) ≤ Real.exp (ε*N) := by
  intro ε hε
  obtain ⟨L,hL⟩ := exists_nat_gt (2*Real.log 2/ε)
  have hL0 : 0 < (L+1:ℝ) := by positivity
  have hlinear : Real.log 2/(L+1:ℝ) ≤ ε/2 := by
    apply (div_le_iff₀ hL0).mpr
    have hx := (div_lt_iff₀ hε).mp hL
    nlinarith
  obtain ⟨δ,hδ,hbound⟩ := exists_uniform_divisor_exponent_bound L
  let K : ℝ := (smallMahlerPool L).card + Real.log 2/δ
  let B : ℝ := (Real.log 2)^2/δ
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hK : 0 ≤ K := add_nonneg (by positivity) (div_nonneg hlog2 hδ.le)
  have hB : 0 ≤ B := div_nonneg (sq_nonneg _) hδ.le
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp
    (eventually_affine_log_succ_le K B (ε/2) hK hB (by positivity))
  refine ⟨N₀,?_⟩
  intro N hN D hD hdeg hnorm
  apply (hbound N D hD hdeg hnorm).trans
  apply Real.exp_le_exp.mpr
  have hsmall := hN₀ N hN
  have hNpos : (0:ℝ) ≤ N := by positivity
  have hid : (smallMahlerPool L).card * Real.log (N+1:ℝ) + Real.log 2 *
      ((N:ℝ)/(L+1:ℝ) + (Real.log 2 + Real.log (N+1:ℝ))/δ) =
      K*Real.log (N+1:ℝ)+B+(Real.log 2/(L+1:ℝ))*(N:ℝ) := by
    dsimp [K,B]
    ring
  rw [hid]
  nlinarith

#print axioms uniform_subexponential_monic_divisor_count
end AiMath.Littlewood
