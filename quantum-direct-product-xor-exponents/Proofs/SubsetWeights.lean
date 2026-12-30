module

public import Proofs.Above
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A telescoping subset identity. The cubic error on S is charged to
one-point extensions, sharing their weights equally among all predecessors. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Clock
open Finset
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℝ} {n : ℕ}

def weight (K : ℝ) (j : ℕ) := K^j / (j.factorial:ℝ)^2

theorem weight_pos (hK : 0 < K) (j : ℕ) : 0 < weight K j := by unfold weight;positivity

theorem weight_step (K : ℝ) (j : ℕ) :
    weight K j * (K/(j+1:ℝ)^3) = weight K (j+1)/(j+1:ℝ) := by
  rw [weight,weight,Nat.factorial_succ,pow_succ]
  push_cast
  field_simp;ring

theorem charge_identity (K : ℝ) (z : Vec I) :
    (∑ s : Finset I, weight K s.card * (∏ i ∈ s,z i) *
      (1-K/(s.card+1:ℝ)^3*(∑ i ∈ sᶜ,z i))) = 1 := by
  let W (s : Finset I) := weight K s.card * (∏ i ∈ s,z i)
  have he : (∑ s : Finset I,∑ i ∈ sᶜ,W s * (K/((s.card:ℝ)+1)^3) * z i) =
      ∑ t : Finset I,∑ _ ∈ t,W t/t.card := by
    rw [sum_sigma',sum_sigma']
    refine sum_bij' (fun p _ => ⟨insert p.2 p.1,p.2⟩) (fun p _ => ⟨p.1.erase p.2,p.2⟩)
      (by intros;simp) (by intros;simp) ?_ ?_ ?_
    · rintro ⟨s,i⟩ hi
      simp only [mem_sigma,mem_compl] at hi
      simp [hi.2]
    · rintro ⟨t,i⟩ hi
      simp only [mem_sigma] at hi
      simp [insert_erase hi.2]
    rintro ⟨s,i⟩ hi
    simp only [mem_sigma,mem_compl] at hi
    simp only [W,card_insert_of_notMem hi.2,prod_insert hi.2,Nat.cast_add,Nat.cast_one]
    rw [mul_right_comm (weight _ _),weight_step]
    ring
  have hh (t : Finset I) : (∑ _ ∈ t,W t/t.card) = W t - if t=∅ then 1 else 0 := by
    by_cases h : t=∅
    · simp [h,W,weight]
    rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h))]
    simp [h]
  simp only [← mul_sum,hh,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true] at he
  change (∑ s : Finset I,W s * (1-K/(s.card+1:ℝ)^3*(∑ i ∈ sᶜ,z i))) = 1
  simp only [mul_sub,mul_one,←mul_assoc,sum_sub_distrib]
  linarith

theorem weight_sum (hK : 0 < K) (n : ℕ) :
    (∑ s : Finset (Fin n),weight K s.card) ≤ Real.exp (3*((K+1)*third n)) := by
  let x := (K+1)*third n
  have ht : 0 ≤ third n := by unfold third;positivity
  have hx : 0 ≤ x := by unfold x;positivity
  have he : K*n ≤ x^3 := by
    unfold x
    rw [mul_pow,third_cube]
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (by linarith : 1 ≤ K+1) (by decide : 3 ≠ 0))) (by positivity)
  rw [← powerset_univ,sum_powerset,card_univ,Fintype.card_fin]
  calc
    _ ≤ ∑ j ∈ range (n+1), (x^j/(j.factorial:ℝ))*Real.exp x*Real.exp x := by
      refine sum_le_sum fun j _ => ?_
      rw [sum_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul]
      have hp := Real.pow_div_factorial_le_exp x hx j
      refine (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div (α:=ℝ) j n) (weight_pos hK _).le).trans ?_
      refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hp
        (by positivity) (by positivity))
      calc
        _ = (K*n)^j/(j.factorial:ℝ)^3 := by rw [weight,mul_pow];ring
        _ ≤ (x^3)^j/(j.factorial:ℝ)^3 :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _) (by positivity)
        _ = _ := by rw [←pow_mul,mul_comm 3 j,pow_mul];ring
    _ ≤ Real.exp x*Real.exp x*Real.exp x := by
      rw [←sum_mul,←sum_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.sum_le_exp_of_nonneg hx _) (by positivity)) (by positivity)
    _ = _ := by rw [←Real.exp_add,←Real.exp_add];congr 1;unfold x;ring

theorem linear_exp {a : ℝ} (ha : 0 ≤ a) (hn : 0 < n) :
    a*n+1 ≤ Real.exp ((a+3)*third n) := by
  let x := third n
  have ht : 1 ≤ x := third_ge hn
  have hc : x^3 = n := third_cube n
  have he : a+1 ≤ Real.exp (a*x) := by
    exact (add_le_add_left (show a ≤ a*x from le_mul_of_one_le_right ha ht) 1).trans
      (Real.add_one_le_exp _)
  have hf : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc
    _ ≤ (a+1)*x^3 := by rw [hc];linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
    _ ≤ Real.exp (a*x)*(Real.exp x)^3 :=
      mul_le_mul he (pow_le_pow_left₀ (by linarith) hf _) (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add];congr 1;unfold x;push_cast;ring

end DirectProduct.Clock
