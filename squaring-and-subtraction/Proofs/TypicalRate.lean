module

public import Proofs.SevenRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A lower rate outside at most √X exceptional heights in [X,2X]. -/
@[expose] public noncomputable section
namespace AMC.Cost
open Polynomial Filter Finset

def saving (t : ℕ) := (lg t / Real.logb 2 (lg t)) / 65536

lemma tower_log3 (t : ℕ) : log3 (tower t) = lg t := by
  rw [log3,show Real.logb 2 (tower t) = _ from tower_lg t,Real.logb_pow,
    Real.logb_self_eq_one (by norm_num),mul_one]
  rfl

lemma dyadic_window {X t B : ℕ} (hx : 4 ≤ X) (ht : X ≤ t) (u : t ≤ 2*X)
    (rate : log3 (tower X) / Real.logb 2 (log3 (tower X)) ≤ 4*(8192:ℕ)*B) :
    saving t ≤ B := by
  have two : 2 ≤ lg X := by
    have := lg_mono (by decide : 0 < 2^2) (show 2^2 ≤ X from hx)
    rw [lg_pow,lg_two,mul_one] at this
    exact_mod_cast this
  have low := lg_mono (by omega : 0 < X) ht
  have high := lg_mono (by omega : 0 < t) u
  rw [lg_prod (by decide) (by omega),lg_two] at high
  have q : 0 < Real.logb 2 (lg X) := Real.logb_pos (by norm_num) (by linarith)
  have r := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by linarith : 0 < lg X) low
  rw [tower_log3,div_le_iff₀ q] at rate
  rw [saving,div_le_iff₀ (by norm_num),div_le_iff₀ (q.trans_le r)]
  norm_num at rate
  linarith [mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) B)]

lemma typical {p : ℤ[X]} (hp : p.Monic) (hd : 0 < p.natDegree) (bad : ¬PositiveCoeffs p)
    (E : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Icc X (2*X) →
      (∀ t ∈ S, (length (input p t):ℝ) ≤ t + (E:ℝ) + saving t) → S.card^2 ≤ X := by
  filter_upwards [eventually_ge_atTop (2*weight p+4),
    eventually_ge_atTop (cap 8192 (E+2))] with X hw hx S sub short
  have l : (cap 8192 (E+2):ℝ) ≤ tower X := by exact_mod_cast hx.trans (tower_strict.id_le X)
  obtain ⟨B,hB,lo,hi⟩ := next_cap (by decide : 0 < 8192) (by omega : 2 ≤ E+2) _ l
  have rate := (rate_window (by decide : 0 < 8192) (by omega : 2 ≤ B) lo hi).2
  have bound : S.card ≤ limit (2*B) := by
    apply few_heights hp hd bad _ S (fun i h => hw.trans (mem_Icc.mp (sub h)).1)
    intro t ht
    obtain ⟨a,b⟩ := mem_Icc.mp (sub ht)
    have s := dyadic_window (by omega) a b rate
    have e : (E:ℝ) ≤ B := by exact_mod_cast (show E ≤ B by omega)
    exact_mod_cast (show (length (input p t):ℝ) ≤ t+2*(B:ℝ) by linarith [short t ht])
  have q : (8192*B)^(8192*B) ≤ X :=
    tower_le.mp (by exact_mod_cast lo : cap 8192 B ≤ tower X)
  refine (Nat.pow_le_pow_left (bound.trans ((Nat.le_add_right _ _).trans
    (room (by omega : 2 ≤ B)))) 2).trans (le_trans ?_ q)
  rw [←pow_mul,show 4096*B*2 = 8192*B by omega]
  exact Nat.pow_le_pow_left (by omega) _

lemma subtraction_typical :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Icc X (2*X) →
      (∀ t ∈ S, (length (tower t-1):ℝ) ≤ tau (tower t-1) + saving t) → S.card^2 ≤ X := by
  have hp := monic_X_sub_C (1:ℤ)
  have neg : ¬PositiveCoeffs (X-C (1:ℤ)) := fun e => by simpa using e 0
  filter_upwards [typical hp (by rw [natDegree_sub_C,natDegree_X];decide) neg 2] with n hn S sub cheap
  apply hn S sub
  intro t ht
  have e : input (X-C (1:ℤ)) t = tower t-1 := by
    rw [input,eval_sub,eval_X,eval_C];omega
  rw [e]
  have u : (tau (tower t-1):ℝ) ≤ 1 + (t:ℝ) + 1 := by exact_mod_cast (predecessor_bound t).2
  push_cast
  linarith [cheap t ht]

end AMC.Cost
