module

public import Proofs.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Explicit constants for the error terms. Logs are to base 2. -/
@[expose] public section
namespace ChainLengths
open Real

variable {N s L l b : ℕ} {x y : ℝ}

theorem log_two_pow (i : ℕ) : logb 2 ((2:ℝ)^i) = i := by
  rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]

theorem log_two (hn : 0 < N) : (Nat.log 2 N : ℝ) ≤ logb 2 N ∧
    logb 2 N ≤ (Nat.log 2 N : ℝ)+1 := by
  constructor
  · rw [← log_two_pow]
    exact logb_le_logb_of_le (by norm_num) (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 hn.ne')
  rw [← Nat.cast_add_one,← log_two_pow (Nat.log 2 N + 1)]
  exact logb_le_logb_of_le (by norm_num) (by positivity)
    (by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le)

set_option exponentiation.threshold 1024 in
theorem log_fourth (hL : 513 ≤ L) : L^4 ≤ 2^L := by
  induction L,hL using Nat.le_induction with
  | base => decide
  | succ L h ih =>
    have h' := Nat.pow_le_pow_left (show 10*(L+1) ≤ 11*L by omega) 4
    rw [mul_pow,mul_pow] at h'
    rw [pow_succ 2 L]
    linarith only [h',ih,Nat.zero_le (L^4)]

theorem log_log_small (hl : 9 ≤ l) : 4*(l+1)+1 ≤ 2^l := by
  induction l,hl using Nat.le_induction with
  | base => decide
  | succ l h ih => rw [pow_succ];omega

theorem floor_le_div (N : ℕ) (hb : 0 < b) : ((N/b : ℕ) : ℝ) ≤ (N:ℝ)/b :=
  (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self N b)

theorem div_le_floor (N : ℕ) (hb : 0 < b) : (N:ℝ)/b ≤ ((N/b : ℕ) : ℝ)+1 :=
  (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast
    ((Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (N/b))).le)

theorem lower_scale (hL : 513 ≤ L) (hx : (L:ℝ) ≤ x) (hx' : x ≤ (L:ℝ)+1)
    (hn : (L:ℝ)^4 ≤ N) (hs : s = N/(L+227)) :
    N/x - 228*N/x^2 ≤ (s:ℝ) ∧ N/(4*x) ≤ (s:ℝ) := by
  have lp : (513:ℝ) ≤ L := by exact_mod_cast hL
  have xp : 0 < x := by linarith
  have hs' := div_le_floor (b:=L+227) N (by omega)
  rw [← hs] at hs'
  push_cast at hs'
  have one : (1:ℝ) ≤ N/(L+227:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hn,lp,sq_nonneg ((L:ℝ)^2-1),sq_nonneg ((L:ℝ)-1)]
  have l' : N/(x+227) ≤ N/(L+227:ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have ss : 1 ≤ s := by
    rw [hs,Nat.le_div_iff_mul_le (by omega)]
    rw [le_div_iff₀ (by positivity)] at one
    exact_mod_cast one
  have sp : (1:ℝ) ≤ s := by exact_mod_cast ss
  constructor
  · have cmp : N/x - 227*N/x^2 ≤ N/(x+227) := by
      field_simp
      nlinarith only [Nat.cast_nonneg (α:=ℝ) N]
    have aux : (1:ℝ) ≤ N/x^2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hn,lp,sq_nonneg ((L:ℝ)^2-2),sq_nonneg ((L:ℝ)-2),
        pow_le_pow_left₀ xp.le hx' 2]
    rw [mul_div_assoc] at cmp ⊢
    linarith
  have cmp : N/(4*x) ≤ N/(L+227:ℝ)/2 := by
    rw [div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  linarith

theorem high_scale (hL : (513:ℝ) ≤ L) (hx : (L:ℝ) ≤ x) (hx' : x ≤ (L:ℝ)+1)
    (hl : (l:ℝ) ≤ y) (lp : 9 ≤ l) (hst : 4*(l+1)+1 ≤ L)
    (hr : L < 2^(l+1)) (hN : 2^L ≤ N) (hb : b = L-2*(l+1)) :
    1 ≤ b ∧ N/b+2^b ≤ N ∧
    ((N/b + 2^b : ℕ) : ℝ) ≤ N/x + 10*N*y/x^2 := by
  have bp : 2 ≤ b := by omega
  have xp : 0 < x := by linarith
  have yp : 1 ≤ y := le_trans (by exact_mod_cast (show 1 ≤ l by omega)) hl
  have bh : b+1 ≤ L := by omega
  have pow := (Nat.pow_le_pow_right (by decide : 0 < 2) bh).trans hN
  rw [pow_succ] at pow
  have div := (Nat.mul_le_mul_right (N/b) bp).trans (Nat.mul_div_le N b)
  refine ⟨by omega,by omega,?_⟩
  have xb : x ≤ 2*b := hx'.trans (by exact_mod_cast (show L+1 ≤ 2*b by omega))
  have gap : x ≤ b+3*y := by
    have e : (L:ℝ)+1 ≤ b+3*(l:ℝ) := by exact_mod_cast (show L+1 ≤ b+3*l by omega)
    linarith
  have powBound : (2:ℝ)^b * x^2 ≤ N := by
    have hp : x ≤ (2:ℝ)^(l+1) := hx'.trans (by exact_mod_cast hr)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xp.le hp 2) (by positivity)).trans ?_
    rw [← pow_mul,← pow_add,show b+(l+1)*2 = L by omega]
    exact_mod_cast hN
  have pp : (2:ℝ)^b ≤ (N:ℝ)*y/x^2 :=
    (le_div_iff₀ (by positivity)).mpr (powBound.trans (le_mul_of_one_le_right
      (by positivity) yp))
  have cmp : (N:ℝ)/b ≤ N/x+9*N*y/x^2 := by
    have e : x*(x-b) ≤ 9*y*b := by
      have hh := mul_le_mul_of_nonneg_left gap xp.le
      have hh' := mul_le_mul_of_nonneg_right xb (by linarith : 0 ≤ y)
      nlinarith
    have bb : (0:ℝ) < b := by positivity
    field_simp
    linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) N)]
  push_cast
  have t := (floor_le_div N (by omega : 0 < b)).trans cmp
  rw [mul_assoc,mul_div_assoc] at t ⊢
  linarith

structure Scales (N s b : ℕ) (x y : ℝ) : Prop where
  spos : 1 ≤ s
  slim : (Nat.log 2 N + 227)*s ≤ N
  slow : N/x - 228*N/x^2 ≤ (s:ℝ)
  coarse : N/(4*x) ≤ (s:ℝ)
  bpos : 1 ≤ b
  cap : N/b+2^b ≤ N
  fast : ((N/b + 2^b : ℕ) : ℝ) ≤ N/x + 10*N*y/x^2
  small : (Nat.log 2 N : ℝ)+1 ≤ N / x^2

set_option exponentiation.threshold 1024 in
theorem make_scales (hN : 2^513 ≤ N) : ∃ s b, Scales N s b (logb 2 N) (logb 2 (logb 2 N)) := by
  let L := Nat.log 2 N
  let l := Nat.log 2 L
  let s := N/(L+227)
  let b := L-2*(l+1)
  have hn : 0 < N := by omega
  have hL : 513 ≤ L := Nat.le_log_of_pow_le (by decide) hN
  have hl : 9 ≤ l := Nat.le_log_of_pow_le (by decide) (by omega)
  have hL' : (513:ℝ) ≤ L := by exact_mod_cast hL
  have lp : 0 < L := by omega
  have hlog : 2^L ≤ N := Nat.pow_log_le_self _ hn.ne'
  have hl' : 4*(l+1)+1 ≤ L := (log_log_small hl).trans (Nat.pow_log_le_self _ lp.ne')
  have hx : (L:ℝ) ≤ logb 2 N := (log_two hn).1
  have hx' : logb 2 N ≤ (L:ℝ)+1 := (log_two hn).2
  have hy : (l:ℝ) ≤ logb 2 (logb 2 N) := (log_two lp).1.trans
    (logb_le_logb_of_le (by norm_num) (by positivity) hx)
  have pow := (log_fourth hL).trans hlog
  have pw : (L:ℝ)^4 ≤ N := by exact_mod_cast pow
  have t := lower_scale hL hx hx' pw (show s = _ from rfl)
  have u := high_scale hL' hx hx' hy hl hl' (Nat.lt_pow_succ_log_self (by decide) L)
    hlog (show b = _ from rfl)
  have sp : 1 ≤ s := by
    rw [show s = N/(L+227) from rfl,Nat.le_div_iff_mul_le (by omega)]
    have hz : L+227 ≤ L^4 := by
      have h := Nat.pow_le_pow_right lp (by decide : 2 ≤ 4)
      nlinarith
    omega
  refine ⟨s,b,sp,Nat.mul_div_le _ _,t.1,t.2,u.1,u.2.1,u.2.2,?_⟩
  have xp : 0 < logb 2 N := by linarith
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xp.le hx' 2)
    (by positivity : 0 ≤ (L:ℝ)+1)).trans ?_
  have h₃ := mul_le_mul_of_nonneg_right hL' (by positivity : 0 ≤ (L:ℝ)^3)
  have h₂ := mul_le_mul_of_nonneg_right hL' (by positivity : 0 ≤ (L:ℝ)^2)
  have h₁ := mul_le_mul_of_nonneg_right hL' (by positivity : 0 ≤ (L:ℝ))
  linarith

end ChainLengths
