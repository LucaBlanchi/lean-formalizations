module

public import Matrices.AlternatingFixed
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace Matrices
open Finset
variable {r : ℕ}

theorem altGeometric_sum (s : Finset (Fin r → ℕ)) :
    ∑ d ∈ s, (1/2:ℝ)^(∑ i, d i) ≤ 2^r := by
  let t (i : Fin r) := s.image (fun d => d i)
  have hs : s ⊆ Fintype.piFinset t :=
    fun d hd => Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hd
  have hh (i : Fin r) : ∑ j ∈ t i, (1/2:ℝ)^j ≤ 2 := by
    have ha := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    refine (ha.sum_le_tsum _ (by intros; positivity)).trans_eq ?_
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  calc
    _ ≤ ∑ d ∈ Fintype.piFinset t, ∏ i, (1/2:ℝ)^(d i) := by
      simp only [Finset.prod_pow_eq_pow_sum]
      exact sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ = ∏ i, ∑ j ∈ t i, (1/2:ℝ)^j :=
      (Finset.prod_univ_sum t (fun _ j => (1/2:ℝ)^j)).symm
    _ ≤ ∏ _i : Fin r, (2:ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => sum_nonneg (by intros; positivity)) (fun i _ => hh i)
    _ = _ := by simp

theorem altDecay_fixed {T : ℝ} (ht : 0 ≤ T) (s : Finset (IntSquare 6))
    (ha : ∀ A ∈ s, AlternatingMatrix A ∧ IntEntryBound T A)
    (hr : ∀ A ∈ s, Module.finrank ℚ (alternatingSupport A) = r)
    (m : Fin r → ℕ) (hm : Monotone m)
    (hs : ∀ A (h : A ∈ s), (altPlace A (hr A h)).shell = m)
    (d : Fin r → ℕ) (p : ℕ)
    (he : 6 * (∑ i, m i) + altCoeffPower (altBudget 6 r T) m + (∑ i, d i) ≤
      p * altBudget 6 r T + altShearPower m) :
    (s.card : ℝ) ≤ alternatingShellConst 6 r * 2^(p * altBudget 6 r T) *
      (1/2:ℝ)^(∑ i, d i) := by
  have hu := alternating_fixed_size ht s ha hr m hm hs
  have hh := Nat.mul_le_mul_right (2^(∑ i, d i)) hu
  rw [mul_assoc, ← pow_add,mul_assoc,← pow_add] at hh
  have hu' := hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) he))
  rw [add_comm (altShearPower m),pow_add,pow_add, ← mul_assoc,← mul_assoc] at hu'
  have hc := Nat.le_of_mul_le_mul_right hu' (by positivity)
  rw [div_pow,one_pow,mul_one_div,le_div_iff₀ (by positivity)]
  exact_mod_cast hc

end Matrices
