module

public import Matrices.EulerCutoffComparison
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

namespace Matrices
open Real Finset
noncomputable section

def natNegativePower (s : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ)^(-s)
  map_one' := by simp
  map_mul' m n := by simp only [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]

 theorem finite_euler_le_series {s : ℝ} (hs : 1 < s) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, (1-(p:ℝ)^(-s))⁻¹ ≤ ∑' n : ℕ, (n:ℝ)^(-s) := by
  have hsum : Summable (natNegativePower s) := by
    change Summable (fun n : ℕ => (n:ℝ)^(-s))
    exact summable_nat_rpow.mpr (by linarith)
  have he := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers hsum S
  have hfilter : S.filter Nat.Prime = S := filter_eq_self.mpr hS
  rw [hfilter] at he
  change (∏ p ∈ S, (1-(p:ℝ)^(-s))⁻¹) = _ at he
  rw [he]
  exact tsum_comp_le_tsum_of_inj hsum (fun n => rpow_nonneg (Nat.cast_nonneg n) _)
    Subtype.val_injective

 theorem finite_euler_cutoff_le {s : ℝ} (hs : 1 < s) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hcut : ∀ p ∈ S, (p:ℝ)^(s-1) ≤ 3) :
    ∏ p ∈ S, (1-(p:ℝ)⁻¹)⁻¹ ≤ (∑' n : ℕ, (n:ℝ)^(-s))^6 := by
  have hcomp (p : ℕ) (hp : p ∈ S) :
      (1-(p:ℝ)⁻¹)⁻¹ ≤ ((1-(p:ℝ)^(-s))⁻¹)^6 := by
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    have hp0 : 0 < (p:ℝ) := by linarith
    apply euler_factor_comparison (by positivity)
      ((inv_le_iff_one_le_mul₀ hp0).mpr (by linarith)) (rpow_nonneg hp0.le _)
    · exact rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    · have h := hcut p hp
      have hid : (p:ℝ)^(-s) * (p:ℝ)^(s-1) = (p:ℝ)⁻¹ := by
        rw [← rpow_add hp0]
        ring_nf
        exact rpow_neg_one _
      rw [← hid]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left h (rpow_nonneg hp0.le (-s))
  calc
    ∏ p ∈ S, (1-(p:ℝ)⁻¹)⁻¹ ≤ ∏ p ∈ S, ((1-(p:ℝ)^(-s))⁻¹)^6 :=
      prod_le_prod₀ (fun p hp => by
        have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
        exact inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith)))) hcomp
    _ = (∏ p ∈ S, (1-(p:ℝ)^(-s))⁻¹)^6 := (prod_pow ..)
    _ ≤ (∑' n : ℕ, (n:ℝ)^(-s))^6 := pow_le_pow_left₀
      (prod_nonneg fun p hp => by
        have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
        have hlt : (p:ℝ)^(-s) < 1 :=
          rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
        positivity) (finite_euler_le_series hs S hS) 6

end
end Matrices
