module

public import Proofs.Definitions
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace EhrhartCaps
namespace IsPolynomial
open Polynomial Finset
variable {f g : ℕ → ℚ}

theorem const (a : ℚ) : IsPolynomial (fun _ => a) := ⟨C a, by simp⟩
theorem zero : IsPolynomial 0 := const 0

theorem id : IsPolynomial (fun n => (n : ℚ)) := ⟨X, by simp⟩

theorem add (hf : IsPolynomial f) (hg : IsPolynomial g) : IsPolynomial (f+g) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q, by simp [hp,hq]⟩

theorem sub (hf : IsPolynomial f) (hg : IsPolynomial g) : IsPolynomial (f-g) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q, by simp [hp,hq]⟩

theorem mul (hf : IsPolynomial f) (hg : IsPolynomial g) : IsPolynomial (f*g) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q, by simp [hp,hq]⟩

theorem scale (hf : IsPolynomial f) (a : ℕ) : IsPolynomial (fun n => f (a*n)) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p.comp (C (a : ℚ) * X), by simp [hp,eval_comp]⟩

theorem shift (hf : IsPolynomial f) : IsPolynomial (fun n => f (n+1)) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p.comp (X+1), by simp [hp,eval_comp]⟩

theorem sum (hf : IsPolynomial f) :
    IsPolynomial (fun n => ∑ i ∈ range n, f i) := by
  obtain ⟨p,hp⟩ := hf
  simp_rw [hp]
  clear hp
  induction p using Polynomial.induction_on' with
  | add p q h k =>
    simp only [eval_add,Finset.sum_add_distrib]
    exact h.add k
  | monomial i a =>
    refine ⟨C (a / ((i:ℚ)+1)) * (Polynomial.bernoulli (i+1) - C (_root_.bernoulli (i+1))), ?_⟩
    intro n
    simp only [eval_monomial, ← Finset.mul_sum,eval_mul,eval_C,eval_sub,
      ← sum_range_pow_eq_bernoulli_sub]
    field_simp

theorem of_delta (h : ∀ n : ℕ, f (n+1) = f n + g n) (hg : IsPolynomial g) :
    IsPolynomial f := by
  have he : f = (fun _ => f 0) + (fun n => ∑ i ∈ range n, g i) := by
    funext n
    simp only [Pi.add_apply]
    induction n with
    | zero => simp
    | succ n ih => rw [h,ih,sum_range_succ,add_assoc]
  rw [he]
  exact (const _).add hg.sum

end IsPolynomial

namespace Isolate
variable {a d i : ℕ} {f g : ℕ → ℚ}

theorem congr (hf : Isolate a d i f) (h : IsPolynomial (f - g)) : Isolate a d i g := by
  obtain ⟨l,hl,he,hp⟩ := hf
  exact ⟨l,hl,he, by simpa using hp.add h⟩

theorem add (hf : Isolate a d i f) {j : ℕ} (hj : j ≤ i) (hg : Isolate a d j g) :
    Isolate a d i (f+g) := by
  obtain ⟨l,hl,he,hp⟩ := hf
  obtain ⟨k,hk,_,hq⟩ := hg
  refine ⟨l ++ k, ?_, ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with h|h
    · exact hl c h
    · exact ⟨(hk c h).1,(hk c h).2.trans hj⟩
  · obtain ⟨c,hc,h⟩ := he
    exact ⟨c,List.mem_append_left _ hc,h⟩
  · have eq : total a (l++k) = total a l + total a k := by ext; simp [total]
    rw [eq, add_sub_add_comm]
    exact hp.add hq

end Isolate

end EhrhartCaps
