module

public import Proofs.Effective.Registers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Explicit double-exponential overhead for eliminating signed registers. -/
@[expose] public noncomputable section
namespace AMC.Effective
open Finset Simulation

variable {a : ℕ → ℤ} {t i D : ℕ}

lemma loss (h : Program a t) (hi : i ≤ t) :
    mass (mag a) i * (4/3:ℝ)^(errors a i / 2) ≤ 1 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => norm_num [mass,scale,high,mag,h.1,errors,lg,Real.logb_self_eq_one]
    | succ i =>
      by_cases ne : mag a (i+1) = peak a i ^ 2
      · rw [errors,ite_eq_left ne]
        exact (mul_le_mul_of_nonneg_right (mass_step h hi) (by positivity)).trans (ih i (by omega) (by omega))
      have count (j : ℕ) : errors a (j+1) ≤ errors a j + 1 := by rw [errors];split <;> omega
      have le : errors a (i+1) / 2 ≤ errors a (i-1) / 2+1 := by
        have := count i
        by_cases e : i = 0
        · subst i;rw [Nat.zero_sub];omega
        have u := count (i-1)
        rw [Nat.sub_add_cancel (by omega)] at u
        omega
      have l : 0 ≤ mass (mag a) (i+1) :=
        div_nonneg (lg_nonneg ((by decide : 0 < 2).trans_le (high_two _ _))) (by positivity)
      refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4/3) le) l) ?_
      rw [pow_succ,mul_comm _ (4/3:ℝ),← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (show mass (mag a) (i+1)*(4/3) ≤ mass (mag a) (i-1) by
        linarith [mass_step2 h hi ne]) (by positivity)).trans (ih _ (by omega) (by omega))

lemma height (_h : Program a t) (hn : 1 < mag a t) :
    (2:ℝ)^(-((t:ℝ)-Real.logb 2 (lg (mag a t)))) ≤ mass (mag a) t := by
  rw [show -((t:ℝ)-Real.logb 2 (lg (mag a t))) =
    -((t:ℝ)-1-Real.logb 2 (lg (mag a t)))-1 by ring,scale_log hn]
  exact div_le_div_of_nonneg_right (lg_mono (by omega) (le_high le_rfl)) (by positivity)

lemma signed_growth (h : Program a t) (hn : 1 < mag a t) :
    1 ≤ (t:ℝ)-Real.logb 2 (lg (mag a t)) := by
  have p : 0 < t := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mag,h.1] at hn
    contradiction
  have first : high (mag a) 1 = 2 := by
    have e : high (mag a) 0 = 2 := by simp [high,mag,h.1]
    have l := signed_gate h (by omega : 0 < t)
    obtain ⟨j,hj,k,hk,l⟩ := l
    simp [Nat.eq_zero_of_le_zero hj,Nat.eq_zero_of_le_zero hk,mag,h.1] at l
    rw [high,e];unfold mag;simp only [zero_add];omega
  have b := (height h hn).trans (mass_mono h p le_rfl)
  unfold mass scale at b
  rw [first,lg_two,pow_one] at b
  have s : 1 / (2:ℝ) = 2^(-(1:ℝ)) := by rw [Real.rpow_neg (by norm_num),Real.rpow_one,one_div]
  rw [s] at b
  exact neg_le_neg_iff.mp ((Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp b)

lemma linear_errors (h : Program a t) (hn : 1 < mag a t)
    (hd : (t:ℝ)-Real.logb 2 (lg (mag a t)) ≤ D) :
    errors a t ≤ 6*D+1 := by
  have hm : 1 / (2:ℝ)^D ≤ mass (mag a) t := by
    rw [one_div,←Real.rpow_natCast,←Real.rpow_neg (by norm_num)]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hd)).trans (height h hn)
  have b := (mul_le_mul_of_nonneg_right hm (by positivity)).trans (loss h le_rfl)
  rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one] at b
  have l := b.trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ (4/3)^3) D)
  rw [←pow_mul] at l
  have := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 4/3)).mp l
  omega

lemma fund_estimate (m : ℕ) : fund m 2+fund m 2 ≤ tower (3*m+5) := by
  unfold fund tower
  rw [←two_mul,←pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  rw [show (8:ℕ) = 2^3 by decide,←pow_mul,←pow_succ,show 3*m+5 = 3*(m+1)+1+1 by omega]
  rw [pow_succ _ (3*(m+1)+1)]
  have := Nat.one_le_pow (3*(m+1)+1) 2 (by decide);omega

lemma effective_cost (h : Program a t) (hn : 1 < mag a t)
    (hd : (t:ℝ)-Real.logb 2 (lg (mag a t)) ≤ D) :
    length (mag a t) ≤ 3*t+tower (72*D+20) := by
  obtain ⟨m,S,u,st,old⟩ := registers h (linear_errors h hn hd) {t} (by simp)
  have z := old t (mem_singleton_self _)
  obtain ⟨r,T,bag,_,l,ok⟩ := st.cache 2 le_rfl
  obtain ⟨j,U,g,_,p,b⟩ := ok _ (z.weaken (by decide) (by decide)) _ T bag Set.Subset.rfl
  have q := (fund_estimate m).trans (tower_mono (by simp at u;omega : 3*m+5 ≤ 72*D+20))
  have a' : length (mag a t) ≤ j := g.get p
  omega

lemma effective_signed {n : ℕ} (hn : 1 < n) :
    (length n : ℝ) ≤ 3*tau n +
      (2:ℝ)^((2:ℝ)^(164*((tau n:ℝ)-Real.logb 2 (Real.logb 2 n))) : ℝ) := by
  obtain ⟨a,ha,he,h⟩ := signed_min (show 0<n by omega)
  have he' : mag a (tau n) = n := by simp [mag,he]
  have ha' : Program a (tau n) := ⟨ha,h⟩
  let d : ℝ := (tau n:ℝ)-Real.logb 2 (lg n)
  have l : 1 ≤ d := by simpa only [he'] using signed_growth ha' (by rwa [he'])
  have k := effective_cost ha' (by rwa [he']) (D:=⌈d⌉₊) (by rw [he'];exact Nat.le_ceil d)
  rw [he'] at k
  have upper : (↑(72*⌈d⌉₊+20:ℕ):ℝ) ≤ 164*d := by
    push_cast
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ d)]
  have b : (tower (72*⌈d⌉₊+20):ℝ) ≤ (2:ℝ)^((2:ℝ)^(164*d):ℝ) := by
    rw [tower,Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) upper
  exact le_trans (by exact_mod_cast k :
    (length n:ℝ) ≤ 3*tau n+(tower (72*⌈d⌉₊+20):ℝ)) (add_le_add_right b _)

end AMC.Effective
