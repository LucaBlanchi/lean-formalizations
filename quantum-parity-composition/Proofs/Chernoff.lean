module

public import Proofs.EvenLower
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite exponential moments and the strict binomial tail. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Window
open Finset Code Real
open scoped Classical
variable {n q : ℕ} {a L : ℝ}

theorem mgf (n : ℕ) (a : ℝ) :
    ∑ s : Finset (Fin n),exp (a*(2 * #s-n:ℝ)) ≤ 2^n * exp (n*(a^2/2)) := by
  have he (s : Finset (Fin n)) :
      exp (a*(2 * #s-n:ℝ)) = (∏ _ ∈ s,exp a) * ∏ _ ∈ sᶜ,exp (-a) := by
    rw [prod_const,prod_const,←exp_nat_mul,←exp_nat_mul,←exp_add,card_compl,
      Nat.cast_sub (card_le_univ _),Fintype.card_fin]
    congr 1;ring
  simp only [he]
  rw [←Fintype.prod_add (fun _ : Fin n => exp a) (fun _ => exp (-a)),prod_const,
    card_univ,Fintype.card_fin,exp_nat_mul,←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hc := cosh_le_exp_half_sq a
  rw [cosh_eq] at hc
  linarith

theorem upper (hn : 0 < n) (hq : (n:ℝ) ≤ 2*q) :
    tail n q ≤ exp (-((2*q-n:ℝ)^2)/(2*n)) := by
  let a := (2*q-n:ℝ)/n
  have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  let T := Even.high (Fin n) q
  have hh : (#T:ℝ)*exp (a*(2*q-n:ℝ)) ≤ 2^n * exp (n*(a^2/2)) := by
    rw [←nsmul_eq_mul,←sum_const]
    refine le_trans (sum_le_sum (g:=fun s => exp (a*(2 * #s-n:ℝ))) ?_)
      ((sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ => (exp_pos _).le)).trans (mgf _ _))
    intro s hs
    have hu : (q:ℝ) < #s := Nat.cast_lt.mpr (mem_filter.mp hs).2
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) ha)
  have e : -((2*q-n:ℝ)^2)/(2*n) = n*(a^2/2) - a*(2*q-n:ℝ) := by
    unfold a;field_simp;ring
  change (#T:ℝ)/2^n ≤ _
  rw [e,exp_sub,div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ ((2:ℝ)^n)]
  exact hh

theorem upper_at (hn : 0 < n) (hL : 0 ≤ L)
    (hq : (n:ℝ)/2+√(n*L) ≤ q) : tail n q ≤ exp (-L) := by
  have hp : (0:ℝ) < n := by positivity
  refine (upper hn (by linarith [sqrt_nonneg (n*L)])).trans (exp_le_exp.mpr ?_)
  rw [div_le_iff₀ (by positivity)]
  have he := pow_le_pow_left₀ (by positivity) (show 2*√(n*L) ≤ 2*q-(n:ℝ) by linarith) 2
  rw [mul_pow,sq_sqrt (by positivity)] at he
  linarith [mul_nonneg hp.le hL]

end ParityComposition.Window
