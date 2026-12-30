module

public import Proofs.FixedPartition
public import Proofs.WalshChain
import Mathlib.Tactic.Positivity

/-! The dual test extracts the signs of all Walsh-chain coefficients. -/
@[expose] public section
noncomputable section
namespace WeakQueries.Partition
open Finset
open scoped Classical
variable {A V : Type} [Fintype V] [Fintype A] {q r : ℕ}

theorem path_key (p : Path A r) :
    ∃ a : Cube A, ∀ x, phase p x = sign ((dots A).dot a x) := by
  induction r with
  | zero => exact ⟨0,by simp [phase]⟩
  | succ r ih =>
    obtain ⟨a,ha⟩ := ih (fun i => p i.succ)
    cases h : p 0 with
    | none => exact ⟨a,by intro x; rw [phase_split,h,ha,address,one_mul]⟩
    | some j =>
      refine ⟨Pi.single j 1+a,fun x => ?_⟩
      rw [phase_split,h,ha,Form.add,sign_add,dots,bitForm.single]
      simp [bitForm,address]

def key (z : Fin q → V) : Cube (Fin q × V) := fun i => if i.2 = z i.1 then 1 else 0

omit [Fintype V] in
theorem key_injective : Function.Injective (key (V:=V) (q:=q)) := by
  intro z t h
  funext k
  have he := congrFun h (k,z k)
  by_contra hn
  simp [key,hn] at he

theorem key_sign (z : Fin q → V) (x : Cube (Fin q × V)) :
    sign ((dots _).dot (key z) x) = ∏ k, sign (x (k,z k)) := by
  change sign (∑ i, key z i * x i) = _
  rw [Fintype.sum_prod_type,sign_sum]
  simp [key]

def dualWeight {I : Type} [Fintype I] (k : I → Cube A) (s : I → Bit) : Signal A :=
  fun x => (∑ i, sign (s i) * sign ((dots A).dot (k i) x)) / Fintype.card (Cube A)

variable {I : Type} [Fintype I] {k : I → Cube A}

theorem dual_eval (s : I → Bit) (a : Cube A) :
    ∑ x, dualWeight k s x * sign ((dots A).dot a x) =
      ∑ i, if k i = a then sign (s i) else 0 := by
  simp only [dualWeight,div_mul_eq_mul_div,sum_mul,mul_assoc]
  rw [← sum_div,sum_comm,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum,Form.ortho]
  split <;> simp

theorem dual_at (hk : Function.Injective k) (s : I → Bit) (i : I) :
    ∑ x, dualWeight k s x * sign ((dots A).dot (k i) x) = sign (s i) := by
  simp [dual_eval,hk.eq_iff]

theorem dual_bound (hk : Function.Injective k) (s : I → Bit) (p : Path A r) :
    |∑ x, dualWeight k s x * phase p x| ≤ 1 := by
  obtain ⟨a,ha⟩ := path_key p
  simp only [ha]
  by_cases h : ∃ i, k i = a
  · obtain ⟨i,rfl⟩ := h
    rw [dual_at hk,abs_sign]
  simp [dual_eval,not_exists.mp h]

variable [AddCommGroup V]
attribute [-instance] instDecidableEqProd in

theorem dual_chain (L : Form V) :
    ∑ x, dualWeight key (weightSign L q 0) x * chainValue L q x =
      (Fintype.card V : ℝ)^q / Real.sqrt (Fintype.card V)^(q+1) := by
  simp only [chain_expansion,← key_sign,← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm]
  have he (z : Fin q → V) : ∑ x, dualWeight key (weightSign L q 0) x *
      (sign (weightSign L q 0 z) * sign ((dots _).dot (key z) x)) = 1 := by
    simp_rw [mul_left_comm _ (sign (weightSign L q 0 z))]
    rw [← mul_sum]
    exact (congrArg (sign (weightSign L q 0 z) * ·) (dual_at key_injective (weightSign L q 0) z)).trans (sign_mul _)
  simp [he]

theorem chain_loss (L : Form V) (hq : 1 ≤ q) {b : ℝ} (hb : 0 < b)
    (h : fixedPartition (Fin q × V) r (fun x => twoCopies (chainValue L q) x / b)) :
    (Fintype.card V : ℝ)^(q-1) ≤ b := by
  have hl := loss_bound _ _ (dual_bound key_injective (weightSign L q 0)) hb h
  have hl₁ : ((Fintype.card V : ℝ)^q / Real.sqrt (Fintype.card V)^(q+1))^2 ≤ b :=
    (congrArg (· ^ 2) (dual_chain L (q:=q))).symm.le.trans hl
  rw [div_pow,← pow_mul,← pow_mul,mul_comm (q+1) 2,pow_mul _ 2 (q+1),
    Real.sq_sqrt (Nat.cast_nonneg _)] at hl₁
  have e : q*2 = q-1+(q+1) := by omega
  rwa [e,pow_add,mul_div_cancel_right₀ _ (by positivity)] at hl₁

end WeakQueries.Partition
