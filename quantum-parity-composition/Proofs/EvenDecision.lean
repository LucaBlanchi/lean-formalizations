module

public import Proofs.EvenCompression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A selected subframe gives a Boolean function hard for every circuit
at the prescribed query budget. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Even
open Finset Code Barrier
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] {q : ℕ} {ε b : ℝ}

theorem obstruction (i : A) (hn : Fintype.card A ≤ 2*q)
    {S : Finset ↥(half A)} (hb : 0 ≤ b) (hb' : b ≤ 1) (hu : restricted (frame i q) S b)
    (hf : decision (fun x => decide (x ∈ lift S)) ε q) :
    (1-b) * (#S:ℝ) * (1-ε) ≤ (1+b) * ((2:ℝ)^Fintype.card A - #S) * ε := by
  obtain ⟨W,_,U,a,M,hU,ha,_,he⟩ := hf
  let f x := negative M (U x a)
  let p x := inner (f x) (f x)
  let T := lift S
  have hp (x) : p x = (1-inner (U x a) (M.act (U x a)))/2 := by
    unfold p f
    rw [negative_eq,scale_left,scale_right,sub_left,sub_right,sub_right,M.preserve,
      hU.norm,ha,symm (M.act _)]
    ring
  have h₁ : (#S:ℝ)*(1-ε) ≤ ∑ x ∈ T,p x := by
    have hc : #T = #S := card_map _
    rw [←hc,←nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun x hx => ?_
    have ht := he x
    rw [hp]
    simp only [decide_eq_true (show x ∈ lift S from hx),sign_true] at ht
    linarith
  have h₀ : ∑ x ∈ Tᶜ,p x ≤ ((2:ℝ)^Fintype.card A - #S) * ε := by
    have hc : (#(Tᶜ):ℝ) = 2^Fintype.card A - #S := by
      rw [card_compl,Nat.cast_sub (card_le_univ _),show #T=#S from card_map _]
      simp [Cube]
    rw [←hc,←nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun x hx => ?_
    have ht := he x
    rw [hp]
    simp only [decide_eq_false (show x ∉ lift S from mem_compl.mp hx),sign_false] at ht
    linarith
  have h : ∑ x ∈ T,p x ≤ (1+b)/2 * ∑ x,p x := by
    have hc := sum_le_sum (s:=univ) (fun j _ => compress i hn hb hu
      (op_low (negative M) (hU.low a) j))
    rw [←mul_sum,sum_comm] at hc
    unfold p inner
    rw [sum_comm (s:=univ)]
    exact hc
  rw [←sum_add_sum_compl T] at h
  linarith only [h,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hb'),
    mul_le_mul_of_nonneg_left h₀ (by linarith : 0 ≤ 1+b)]

end ParityComposition.Even
