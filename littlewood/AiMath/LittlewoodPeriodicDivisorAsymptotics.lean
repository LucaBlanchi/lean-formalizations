module

public import AiMath.LittlewoodCyclotomicPolynomialTail
public import OdlyzkoPoonen.Polynomial.CyclotomicProducts

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen Filter Asymptotics
open scoped Topology Classical

/-- The full degree gives the half-integer power for every fixed monic
periodic divisor, including a product used in inclusion-exclusion. -/
theorem signProbability_periodic_divisor_half_isBigO {k : ℕ} {f : ℤ[X]}
    (hk : 0<k) (hf : f.Monic) (hperiod : f ∣ X^k-1) :
    (fun N : ℕ => signProbability N (fun p => f ∣ p))=O[atTop]
      (fun N : ℕ => (N:ℝ)^(-(f.natDegree:ℝ)/2)) := by
  refine isBigO_iff.mpr ⟨(4*Real.sqrt (k:ℝ))^f.natDegree,?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hp := signProbability_nonneg N (fun p => f ∣ p)
  have hg : 0≤(N:ℝ)^(-(f.natDegree:ℝ)/2) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  simp only [Real.norm_eq_abs,abs_of_nonneg hp,abs_of_nonneg hg]
  calc
    _ ≤ (4/Real.sqrt ((N:ℝ)/k))^f.natDegree := sign_periodic_divisor_bound hN hk hf hperiod
    _ = (4*Real.sqrt (k:ℝ))^f.natDegree*(1/(Real.sqrt (N:ℝ))^f.natDegree) := by
      rw [Real.sqrt_div (Nat.cast_nonneg N),div_div_eq_mul_div,div_pow]
      ring
    _ = _ := by rw [inv_sqrt_pow_eq_rpow N f.natDegree (by omega)]

/-- The intersection estimate used in §4. All orders are positive and
pairwise distinct because they belong to a finite set. -/
theorem signProbability_cyclotomic_intersection_isBigO (s : Finset ℕ)
    (hs : ∀ k∈s,0<k) :
    (fun N : ℕ => signProbability N (fun p => ∀ k∈s,cyclotomic k ℤ ∣ p))=O[atTop]
      (fun N : ℕ => (N:ℝ)^(-((∑ k∈s,k.totient):ℝ)/2)) := by
  obtain ⟨hk,hperiod⟩ := cyclotomicProduct_common_period hs
  have h := signProbability_periodic_divisor_half_isBigO hk (cyclotomicProduct_monic s) hperiod
  simpa only [cyclotomicProduct_natDegree,cyclotomicProduct_dvd_iff hs,Nat.cast_sum] using h

#print axioms signProbability_periodic_divisor_half_isBigO
#print axioms signProbability_cyclotomic_intersection_isBigO
end AiMath.Littlewood
