module

public import Matrices.DivisorBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Matrices.Prescribed

open Finset

/-- Absorb the logarithms and all divisor losses with one choice of exponent. -/
theorem subpower (b n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ,0 < C ∧ ∀ {T : ℝ},2 ≤ T → ∀ {r : ℕ},r ≤ n → ∀ (m : Fin r → ℕ),
      (∀ i,0 < m i) → (∀ i,(m i : ℝ) ≤ ((2*n+1 : ℝ)*T)^(2*n*n)) →
      Real.log (2*T)^b * (∏ i,((m i).divisors.card : ℝ)^b) ≤ C*T^ε := by
  let d := 2*n*n
  obtain ⟨j,hj⟩ := exists_nat_gt (((d*n+1:ℕ):ℝ)/ε)
  have hj' : 0 < j := by exact_mod_cast (show (0:ℝ) < j from lt_of_le_of_lt (by positivity) hj)
  obtain ⟨D,hD⟩ := divisorBound (b*j+1) (by omega)
  let Y := (D:ℝ)*(2*n+1:ℝ)^d+1
  have hy : 1 ≤ Y := le_add_of_nonneg_left (by positivity)
  let L : ℝ := 2 * (Nat.factorial (b*j):ℝ)
  let C := L*Y^n+1
  have hl : 0 < L := by unfold L; positivity
  have hc : 1 ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨C,by positivity,?_⟩
  intro T ht r hr m hm hu
  have ht' : 1 ≤ T := by linarith
  have hy' : 1 ≤ Y*T^d := one_le_mul_of_one_le_of_one_le hy (one_le_pow₀ ht')
  have hf (i) : ((m i).divisors.card:ℝ)^(b*j) ≤ Y*T^d := by
    have hh : (m i).divisors.card^(b*j) ≤ D*(m i) := by
      have hh' : 0 < (m i).divisors.card := card_pos.mpr
        ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,(hm i).ne'⟩⟩
      exact (Nat.pow_le_pow_right hh' (Nat.le_succ _)).trans (hD _ (hm i))
    calc
      _ ≤ D*(m i:ℝ) := by exact_mod_cast hh
      _ ≤ D*((2*n+1:ℝ)*T)^d := mul_le_mul_of_nonneg_left (hu i) (by positivity)
      _ ≤ _ := by
        rw [mul_pow,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  have hp : (∏ i,((m i).divisors.card : ℝ)^(b*j)) ≤ (Y*T^d)^n := by
    refine (prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hf i)).trans ?_
    rw [prod_const,card_univ,Fintype.card_fin]
    exact pow_le_pow_right₀ hy' hr
  have hlog : Real.log (2*T)^(b*j) ≤ L*T := by
    have h := Real.pow_div_factorial_le_exp _ (Real.log_nonneg (show 1 ≤ 2*T by linarith)) (b*j)
    rw [Real.exp_log (by positivity)] at h
    exact ((div_le_iff₀ (by positivity)).mp h).trans_eq (by unfold L;ring)
  apply le_of_pow_le_pow_left₀ hj'.ne' (by positivity)
  rw [mul_pow,← pow_mul,← prod_pow]
  simp only [← pow_mul]
  have hlog' := Real.log_nonneg (show 1 ≤ 2*T by linarith)
  refine (mul_le_mul hlog hp (by positivity) (by positivity)).trans ?_
  rw [mul_pow,← pow_mul,mul_pow,← Real.rpow_mul_natCast (by positivity)]
  calc
    _ = L * Y^n * T^(d*n+1) := by rw [pow_succ];ring
    _ ≤ _ := by
      rw [← Real.rpow_natCast T (d*n+1)]
      exact mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ hc hj'.ne'))
        (Real.rpow_le_rpow_of_exponent_le ht' (by rw [mul_comm ε];exact ((div_lt_iff₀ he).mp hj).le))
        (by positivity) (by positivity)

end Matrices.Prescribed
