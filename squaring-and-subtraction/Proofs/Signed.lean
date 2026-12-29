module

public import Proofs.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The final maximal squaring run of a signed chain. -/
@[expose] public section
noncomputable section
namespace AMC.Simulation
open Finset
open scoped Classical

variable {a : ℕ → ℤ} {s t j k f : ℕ}


def Program (a : ℕ → ℤ) (t : ℕ) :=
  a 0=1 ∧ ∀ i<t,∃ j≤ i,∃ k≤ i,a (i+1)=a j+a k ∨ a (i+1)=a j*a k ∨ a (i+1)=a j-a k

abbrev peak (a : ℕ → ℤ) := high (mag a)

def errors (a : ℕ → ℤ) : ℕ → ℕ
 | 0 => 0
 | i+1 => if mag a (i+1) = peak a i ^ 2 then errors a i else errors a i + 1

theorem Program.take (h : Program a t) (hs : s ≤ t) : Program a s :=
  ⟨h.1,fun i hi => h.2 i (hi.trans_le hs)⟩

theorem Program.empty (h : Program a t) (he : errors a t ≤ 0) : t=0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [errors] at he
    split at he
    · 
      have ht := ih (h.take (by omega)) he
      subst t
      obtain ⟨j,hj,k,hk,e⟩ := h.2 0 (by omega)
      simp [Nat.eq_zero_of_le_zero hj,Nat.eq_zero_of_le_zero hk,h.1] at e
      rcases e with e|e|e <;> simp [peak,mag,high,h.1,e] at *
    omega

theorem cut (he : errors a t ≤ f+1) :
    ∃ k≤t,errors a (k-1) ≤ f ∧ ∀ j,k≤j → j<t → mag a (j+1) = peak a j ^2 := by
  induction t with
  | zero => exact ⟨0,le_rfl,by rw [Nat.zero_sub,errors];omega,by omega⟩
  | succ t ih =>
    by_cases h : mag a (t+1) = peak a t ^2
    · rw [errors,ite_eq_left h] at he
      obtain ⟨k,hk,hf,hs⟩ := ih he
      refine ⟨k,by omega,hf,?_⟩
      intro j hj h'
      rcases Nat.eq_or_lt_of_le (show j≤t by omega) with rfl|e
      · exact h
      exact hs _ hj e
    rw [errors,ite_eq_right h] at he
    exact ⟨_,le_rfl,by rw [Nat.add_sub_cancel];omega,by omega⟩

theorem finish_run (hk : k≤t)
    (hs : ∀ j,k≤j → j<t → mag a (j+1) = peak a j ^2) :
    peak a t = peak a k ^ (2^(t-k)) ∧ (k<t → mag a t = peak a t) := by
  induction t, hk using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have hh := hs t ht (by omega)
    have he : peak a (t+1) = peak a t^2 := by
      change max (peak a t) (mag a (t+1)) = _
      rw [hh,max_eq_right (Nat.le_self_pow (by decide) _)]
    refine ⟨?_,fun _ => hh.trans he.symm⟩
    rw [he,(ih (by intro j hj h';exact hs j hj (by omega))).1,
      Nat.succ_sub ht,pow_succ 2,pow_mul]

theorem Program.operands (ha : Program a t) (hk : k≤t) :
    ∃ j≤k-1, ∃ l≤k-1,a k=a j+a l ∨ a k=a j*a l ∨ a k=a j-a l := by
  cases k with
  | zero => exact ⟨0,le_rfl,0,le_rfl,Or.inr (Or.inl (by simp [ha.1]))⟩
  | succ k => exact ha.2 k hk

theorem new_peak (a : ℕ → ℤ) (k : ℕ) :
    peak a k = max (peak a (k-1)) (mag a k) := by
  cases k with
  | zero => simp [peak,high]
  | succ k => rfl

end AMC.Simulation
