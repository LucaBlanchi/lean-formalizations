module

public import Proofs.Soft
public import Proofs.Pump
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Suffix polynomials with a variable input. -/
@[expose] public noncomputable section
namespace AMC
open Filter Set Topology Polynomial

variable {a : ℕ → ℕ} {r c d x y N : ℕ}

lemma Quiet.suffix_poly (hq : Quiet a r d c) (hd : d < c) (hc : c ≤ r) :
    ∃ p : ℕ[X], p.eval (a c) = a r ∧ p.eval 1 ≤ (high a d)^(2^(r-c)) ∧ p.natDegree ≤ 2^(r-c) := by
  have two := high_two a d
  have aux (i : ℕ) (hi : i ≤ r) (ok : i ≤ d ∨ c ≤ i) :
      ∃ p : ℕ[X], p.eval (a c) = a i ∧ p.eval 1 ≤ (high a d)^(2^(i-c)) ∧ p.natDegree ≤ 2^(i-c) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rcases ok with h|h
      · exact ⟨C (a i),by simp,by simp [Nat.sub_eq_zero_of_le (by omega : i ≤ c),le_high h],by simp⟩
      rcases h.eq_or_lt with rfl|h
      · exact ⟨X,by simp,by simp;omega,by simp⟩
      obtain _|i := i
      · omega
      obtain ⟨j,hj,k,hk,jok,kok,e⟩ := hq.2 i (by omega) hi
      obtain ⟨p,ep,lp,dp⟩ := ih j (by omega) (by omega) jok
      obtain ⟨q,eq,lq,dq⟩ := ih k (by omega) (by omega) kok
      let S := (high a d)^(2^(i-c))
      have hh : 2 ≤ S := two.trans (Nat.le_self_pow (by positivity) _)
      have bound {j : ℕ} (hj : j ≤ i) : 2^(j-c) ≤ (2:ℕ)^(i-c) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have pl : p.eval 1 ≤ S := lp.trans (Nat.pow_le_pow_right (by omega) (bound hj))
      have ql : q.eval 1 ≤ S := lq.trans (Nat.pow_le_pow_right (by omega) (bound hk))
      have pt := dp.trans (bound hj)
      have qt := dq.trans (bound hk)
      rw [show i.succ-c = i-c+1 by omega,pow_succ,pow_mul]
      rcases e with e|e
      · refine ⟨p+q,by rw [eval_add,ep,eq,e],?_,natDegree_add_le _ _ |>.trans (by omega)⟩
        rw [eval_add]
        change _ ≤ S^2
        nlinarith
      exact ⟨p*q,by rw [eval_mul,ep,eq,e],by rw [eval_mul,sq];exact Nat.mul_le_mul pl ql,
        natDegree_mul_le.trans (by omega)⟩
  exact aux _ le_rfl (.inr hc)

lemma poly_upper (p : ℕ[X]) (le : y ≤ x) (hN : p.natDegree ≤ N) :
    p.eval x * y^N ≤ p.eval y * x^N := by
  rw [eval_eq_sum_range,eval_eq_sum_range,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have ge : i ≤ N := by have := Finset.mem_range.mp hi;omega
  rw [show N = i+(N-i) by omega,pow_add,pow_add]
  calc
    _ = p.coeff i * x^i * y^i * y^(N-i) := by ring
    _ ≤ p.coeff i * x^i * y^i * x^(N-i) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
    _ = _ := by ring

lemma poly_lower (p : ℕ[X]) (lt : y < x) :
    p.eval y*(y+1) ≤ p.eval x*y + p.eval 1 := by
  rw [eval_eq_sum_range,eval_eq_sum_range,eval_eq_sum_range,Finset.sum_mul,Finset.sum_mul,
    ←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  cases i with
  | zero => simp [Nat.mul_add]
  | succ i =>
    apply le_trans _ (Nat.le_add_right _ _)
    rw [pow_succ,pow_succ]
    calc
      _ = p.coeff (i+1) * (y^i * (y+1)) * y := by ring
      _ ≤ p.coeff (i+1) * (x^i * x) * y :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left lt.le _) lt))

lemma poly_split (p : ℕ[X]) (B m u : ℕ) (s : 2*p.eval 1 ≤ B) :
    ∃ j : ℕ, j * B^u ≤ p.eval (B^m) ∧ 2*p.eval (B^m) ≤ 2*(j*B^u)+B^u := by
  let y (i : ℕ) := p.coeff i * (B^m)^i
  let z (i : ℕ) := if u ≤ m*i then p.coeff i*B^(m*i-u) else 0
  let S := Finset.range (p.natDegree+1)
  have terms (i : ℕ) : z i * B^u ≤ y i ∧ B*y i ≤ B*(z i*B^u)+p.coeff i * B^u := by
    unfold z y
    rw [←pow_mul]
    split
    · rename_i h
      rw [mul_assoc,←pow_add,Nat.sub_add_cancel h]
      omega
    rename_i h
    simp only [zero_mul,mul_zero,zero_add,Nat.zero_le,true_and]
    by_cases zero : B = 0
    · simp [zero]
    rw [mul_left_comm,←pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨∑ i ∈ S,z i,?_,?_⟩
  · rw [Finset.sum_mul,eval_eq_sum_range]
    exact Finset.sum_le_sum fun i _ => (terms i).1
  by_cases zero : B = 0
  · have h : p.eval (B^m) = 0 := by
      rw [eval_eq_sum_range] at s ⊢
      simp only [one_pow,mul_one] at s
      apply Finset.sum_eq_zero
      intro i hi
      have hh : p.coeff i ≤ ∑ j ∈ S,p.coeff j :=
        Finset.single_le_sum (f:=p.coeff) (fun _ _ => Nat.zero_le _) hi
      unfold S at hh
      rw [show p.coeff i = 0 by omega,zero_mul]
    rw [h];omega
  have h : B * p.eval (B^m) ≤ B*((∑ i ∈ S,z i)*B^u)+p.eval 1 * B^u := by
    rw [eval_eq_sum_range,eval_eq_sum_range,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,
      Finset.sum_mul,← Finset.sum_add_distrib]
    simp only [one_pow,mul_one]
    exact Finset.sum_le_sum fun i _ => (terms i).2
  apply (mul_le_mul_iff_right₀ (by omega : 0 < B)).mp
  linarith [Nat.mul_le_mul_right (B^u) s]

end AMC
