module
public import Proofs.Reconstruct.Moment

@[expose] public noncomputable section
namespace WordTests.Reconstruct
open Function
open scoped Classical commutatorElement

def filt (p : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, t => filt p n t * ((p : ℝ)^(n+1)*t - 1)

theorem filt_one {p : ℕ} (hp : p.Prime) (r : ℕ) : filt p r 1 ≠ 0 := by
  induction r with
  | zero => simp [filt]
  | succ r ih =>
    rw [filt,mul_one]
    exact mul_ne_zero ih (sub_ne_zero.mpr
      (one_lt_pow₀ (by exact_mod_cast hp.one_lt : (1:ℝ) < p) (Nat.succ_ne_zero r)).ne')

theorem filt_zero {p d r : ℕ} (hp : p.Prime) (hd : 0 < d) (hr : d ≤ r) :
    filt p r (1 / (p:ℝ)^d) = 0 := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [filt]
    rcases hr.eq_or_lt with h | h
    · subst d
      have hn : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      rw [mul_one_div, div_self (pow_ne_zero _ hn), sub_self, mul_zero]
    · rw [ih (by omega),zero_mul]

variable {X Y : Type} [Finite X] [Finite Y]

theorem avg_sub (a b : X → ℝ) :
    avg (fun x => a x - b x) = avg a - avg b := by
  let := Fintype.ofFinite X
  rw [avg_sum, avg_sum, avg_sum, Finset.sum_sub_distrib,sub_div]

theorem step (p r k : ℕ) (u : X → ℝ) :
    avg (fun x => filt p (r+1) (u x) * u x ^ k) =
    (p:ℝ)^(r+1) * avg (fun x => filt p r (u x) * u x^(k+1)) -
    avg (fun x => filt p r (u x) * u x^k) := by
  rw [← mul_avg, ← avg_sub]
  apply avg_congr
  intro x
  rw [filt]
  ring

theorem poly {r : ℕ} (p : ℕ) (u : X → ℝ) (v : Y → ℝ)
    (test : ∀ k ≤ r, avg (fun x => u x ^ k) = avg (fun y => v y ^ k)) :
    avg (fun x => filt p r (u x)) = avg (fun y => filt p r (v y)) := by
  suffices hh : ∀ n k : ℕ, n + k ≤ r →
      avg (fun x => filt p n (u x) * u x ^ k) =
      avg (fun y => filt p n (v y) * v y ^ k) by
    simpa using hh r 0 (by omega)
  intro n
  induction n with
  | zero => intro k hk; simpa [filt] using test k (by omega)
  | succ n ih =>
    intro k hk
    rw [step,step,ih (k+1) (by omega),ih k (by omega)]

end WordTests.Reconstruct
