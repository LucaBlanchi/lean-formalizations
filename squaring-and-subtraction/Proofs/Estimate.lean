module

public import Proofs.Radix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Explicit operation count for the blocked construction. -/
@[expose] public section
noncomputable section
namespace AMC.Simulation
open Finset
open scoped Classical

variable {B m n q L K j : ℕ}


theorem power_bound (hj : 4 ≤ j) : j^2 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 2]
    nlinarith

theorem cost_bound (hm : 0 < m) (hj : m^3+(m+2)*m^2+4 ≤ j)
    (hB : 0<B) (hL : B*2^j ≤ L) (hK : K<(m+1)*(j+1))
    (hq : q*(m^2*j) ≤ L+m^2*j) :
    m*((m*B+q*(m+2))*(K+1)) ≤ (m+15)*L := by
  have hmj : m ≤ j := by
    have := Nat.le_self_pow (by decide : (3:ℕ)≠0) m
    omega
  have hp := power_bound (j:=j) (by omega)
  have he : m*(K+1) ≤ (m+1)^2*j := by
    apply (Nat.mul_le_mul_left m (show K+1≤(m+1)*(j+1) from hK)).trans
    nlinarith [Nat.mul_le_mul_left m hmj]
  have ha : m^3*j*B+(m+2)*(m^2*j) ≤ L := by
    calc
      _ ≤ m^3*j*B+(m+2)*(m^2*j)*B := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hB) _
      _ = B*((m^3+(m+2)*m^2)*j) := by ring
      _ ≤ B*j^2 := Nat.mul_le_mul_left _ (by rw [sq j];exact Nat.mul_le_mul_right _ (by omega))
      _ ≤ _ := (Nat.mul_le_mul_left _ hp).trans hL
  have hb : (m+1)^2*(m+3) ≤ m^2*(m+15) := by nlinarith
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<m^2)
  calc
    _ = (m^2*(m*B+q*(m+2)))*(m*(K+1)) := by ring
    _ ≤ (m^2*(m*B+q*(m+2)))*((m+1)^2*j) := Nat.mul_le_mul_left _ he
    _ = (m+1)^2*(m^3*j*B+(m+2)*(q*(m^2*j))) := by ring
    _ ≤ (m+1)^2*((m+3)*L) := by
      apply Nat.mul_le_mul_left
      linarith only [ha,Nat.mul_le_mul_left (m+2) hq]
    _ ≤ _ := by rw [←Nat.mul_assoc,←Nat.mul_assoc];exact Nat.mul_le_mul_right L hb

theorem uniform_cost (hm : 0<m) (hL : 0<L) (hK : K=Nat.log 2 L)
    (hJ : (m^3+(m+2)*m^2+4)*(m+1) ≤ K) (hn : n<2^(L+1)) :
    m*(length n*(K+1)) ≤ (m+15)*L := by
  let j := K/(m+1)
  have hj : m^3+(m+2)*m^2+4 ≤ j := (Nat.le_div_iff_mul_le (by omega)).mpr hJ
  have hj' : 0<j := by omega
  let B := 2^(m*j)
  have hb : 1 < B := one_lt_pow₀ (by decide) (by positivity)
  have hB : B*2^j ≤ L := by
    unfold B
    rw [←pow_add,show m*j+j=j*(m+1) by ring]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self K (m+1))).trans
      (hK.symm ▸ Nat.pow_log_le_self 2 hL.ne')
  let q := L/(m^2*j)+1
  have hq : q*(m^2*j) ≤ L+m^2*j := by
    unfold q;rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self L _) _
  have hn' : n < (B^m)^q := by
    unfold B
    rw [←pow_mul,←pow_mul,show m*j*(m*q)=m^2*j*q by ring]
    exact hn.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.lt_mul_div_succ L (by positivity : 0<m^2*j)))
  obtain ⟨S,hS,ht⟩ := table B m
  obtain ⟨T,_,hT,h⟩ := blocks hS hb ht q hn'
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hT.get h))).trans
    (cost_bound hm hj (by omega) hB (Nat.lt_mul_div_succ K (by omega : 0<m+1)) hq)

end AMC.Simulation
