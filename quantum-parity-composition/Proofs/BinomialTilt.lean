module

public import Proofs.BinomialWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform lower estimate on a strict binomial tail, and control
of the mass of a central interval. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Window
open Finset Code Real
open scoped Classical
variable {n q : ℕ} {d : ℝ}

theorem shift_bound (hn : (256:ℝ) ≤ n) (hq : n ≤ 2*q) (hu : 8*(q:ℝ) ≤ 5*n)
    (hd : 2*(q:ℝ)-n ≤ d*√n) :
    √n * n.choose (n/2) ≤ exp ((d+4)^2) * #(Even.high (Fin n) q) := by
  let m := ⌈√n⌉₊
  let k := q+m
  have hn' : 0 < (n:ℝ) := by linarith
  have hs : 16 ≤ √n := by
    nlinarith [sq_sqrt hn'.le,sqrt_nonneg (n:ℝ)]
  have he : √n ≤ m := Nat.le_ceil _
  have he' : (m:ℝ) ≤ 2*√n := by
    have hm : (m:ℝ) < √n+1 := Nat.ceil_lt_add_one (sqrt_nonneg _)
    linarith
  have hk : 4*(k:ℝ) ≤ 3*n := by
    unfold k;push_cast
    nlinarith [sq_sqrt hn'.le]
  have hl : k < n := by exact_mod_cast (show (k:ℝ) < n by linarith)
  have hc : 0 ≤ 2*(k:ℝ)-n := by
    have hh : n ≤ 2*k := by unfold k;omega
    linarith [show (n:ℝ) ≤ 2*k by exact_mod_cast hh]
  have hb : 2*(k:ℝ)-n ≤ (d+4)*√n := by unfold k;push_cast;linarith
  have hp := pow_le_pow_left₀ hc hb 2
  rw [mul_pow,sq_sqrt hn'.le] at hp
  have ht := (telescope (show n/2 ≤ k by unfold k;omega) (Nat.le_succ k) hl).1
  have h₀ : 0 < (n.choose (n/2):ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have h₁ : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hl.le
  have hlog : log (n.choose (n/2)) - log (n.choose k) ≤ (d+4)^2 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n-k by linarith)
    linarith only [ht,hp,sq_nonneg (2*((n/2:ℕ):ℝ)-n),
      mul_le_mul_of_nonneg_right hk (sq_nonneg (d+4))]
  rw [←log_div h₀.ne' h₁.ne',←exp_le_exp,exp_log (div_pos h₀ h₁),
    div_le_iff₀ h₁] at hlog
  have hh : (m:ℝ) * n.choose k ≤ #(Even.high (Fin n) q) := by
    exact_mod_cast window_card hq hl.le
  exact (mul_le_mul he hlog h₀.le (by positivity)).trans
    (by rw [mul_left_comm];exact mul_le_mul_of_nonneg_left hh (exp_pos _).le)

theorem tail_lower (hn : (256:ℝ) ≤ n) (hq : n ≤ 2*q) (hu : 8*(q:ℝ) ≤ 5*n)
    (hd : 2*(q:ℝ)-n ≤ d*√n) :
    exp (-32-(d+4)^2) ≤ tail n q := by
  have hn' : 1 ≤ n := by exact_mod_cast (show (1:ℝ) ≤ n by linarith)
  have h := shift_bound hn hq hu hd
  have hi := upper_center_mass hn'
  change exp _ ≤ (#(Even.high (Fin n) q):ℝ)/2^n
  rw [le_div_iff₀ (by positivity),show -32-(d+4)^2 = -(32+(d+4)^2) by ring,
    exp_neg,inv_mul_le_iff₀ (exp_pos _),exp_add,mul_assoc]
  have he : 32 ≤ exp 32 := by linarith [add_one_le_exp (32:ℝ)]
  linarith only [hi,mul_le_mul he h (by positivity) (exp_pos _).le]

theorem center (hn : (256:ℝ) ≤ n) (hq : n ≤ 2*q) :
    (1-2*tail n q) * √n ≤ 2*(2*q-n+1:ℝ)*exp 25 := by
  let r := n/2+1
  have hr : 2*(r:ℝ) ≤ n+2 := by exact_mod_cast (show 2*r ≤ n+2 by unfold r;omega)
  have ht : √n * n.choose (n/2) ≤ exp 25 * #(Even.high (Fin n) r) := by
    have hd : 2*(r:ℝ)-n ≤ 1*√n := by
      nlinarith [sq_sqrt (by positivity : 0 ≤ (n:ℝ)),sqrt_nonneg (n:ℝ)]
    convert shift_bound hn (show n ≤ 2*r by unfold r;omega) (by linarith) hd using 2
    norm_num
  have hb : (#(Even.high (Fin n) r):ℝ) ≤ 2^n := by
    exact_mod_cast (show #(Even.high (Fin n) r) ≤ 2^n by
      simpa [Fintype.card_finset] using card_le_univ (Even.high (Fin n) r))
  have hh := ht.trans (mul_le_mul_of_nonneg_left hb (exp_pos _).le)
  have hc := middle_card (show 0 < n by exact_mod_cast (show (0:ℝ) < n by linarith)) hq
  have hw : (n:ℝ) ≤ 2*q := by exact_mod_cast hq
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^n by positivity)
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*(2*q-n+1:ℝ) by linarith),
    mul_le_mul_of_nonneg_left hc (sqrt_nonneg (n:ℝ))]

end ParityComposition.Window
