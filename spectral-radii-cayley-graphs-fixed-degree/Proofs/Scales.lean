module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
@[expose] public section
open Real
namespace SpectralRadii

/-- A rational lower bound on the number of middle words, avoiding fractional exponents. -/
theorem level_size (n q : ℕ) (hq : 8*q ≤ n) :
    (8/5 : ℝ)^n ≤ (2:ℝ)^(n-2*q) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 4 ≠ 0 by decide)).mp
  rw [← pow_mul, Nat.mul_comm n, pow_mul, ← pow_mul (2:ℝ)]
  calc
    _ ≤ ((2:ℝ)^3)^n := pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem scale_decay {d : ℝ} (hd : 0 < d) {n : ℕ} (hn : 100 * log d ≤ n) :
    (11/10:ℝ)^(4*n) * d^3 ≤ (8/5:ℝ)^n := by
  have ha : (11/10:ℝ)^4 / (8/5) ≤ exp (-(3/100)) := by
    linarith [add_one_le_exp (-(3/100:ℝ))]
  have h := pow_le_pow_left₀ (by norm_num) ha n
  rw [div_pow, ← exp_nat_mul] at h
  have h' : exp ((n : ℝ) * -(3/100)) * d ^ 3 ≤ 1 := by
    have e : d^3 = exp (3 * log d) := by
      simpa [exp_log hd] using (exp_nat_mul (log d) 3).symm
    rw [e, ← exp_add, ← exp_zero]
    exact exp_le_exp.mpr (by linarith)
  rw [pow_mul]
  have h'' := (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ d^3)).trans h'
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0:ℝ) < (8/5)^n), one_mul] at h''
  exact h''

/-- The gap condition at level n follows from the numerical bounds on gains.
The constant 4096 comes from the lower endpoint of the inverse window. -/
theorem next_gain {d K t M : ℝ} {n : ℕ}
    (hd : 0 < d) (hk : 0 ≤ K) (hlarge : K * 4096 < d)
    (ht : 1 / (8 * √d) ≤ t) (hn : 100 * log d ≤ n)
    (hm : (8/5:ℝ)^n ≤ M) :
    K * t^(4*n+4) * (11/10:ℝ)^(4*n) < M * t^(4*(n+1)+4) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h1 : 1 ≤ 4096*d^2*t^4 := by
    have h := pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).mp ht) 4
    rw [one_pow, mul_pow, mul_pow, show (√d)^4 = d^2 by
      rw [show 4 = 2*2 by rfl, pow_mul, sq_sqrt hd.le]] at h
    linarith
  have h2 : K < d^3*t^4 := by
    calc
      K = K * 1 := (mul_one K).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hk
      _ = K * 4096 * (d^2*t^4) := by ring
      _ < d * (d^2*t^4) := mul_lt_mul_of_pos_right hlarge (by positivity)
      _ = _ := by ring
  have h3 := (scale_decay hd hn).trans hm
  rw [show 4*(n+1)+4 = 4+(4*n+4) by omega, pow_add t 4 (4*n+4)]
  calc
    _ = K * ((11/10:ℝ)^(4*n) * t^(4*n+4)) := by ring
    _ < d^3*t^4 * ((11/10:ℝ)^(4*n) * t^(4*n+4)) :=
      mul_lt_mul_of_pos_right h2 (by positivity)
    _ = (11/10:ℝ)^(4*n) * d^3 * (t^4*t^(4*n+4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
end SpectralRadii
