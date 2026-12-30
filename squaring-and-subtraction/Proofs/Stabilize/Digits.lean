module

public import Proofs.Stabilize.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Digit comparison on a refined grid. All coefficients below the first
difference contribute a relative error bounded by a constant times the
reciprocal square root of the grid base. -/
@[expose] public noncomputable section
namespace AMC.Stabilize
open Filter Set Topology Polynomial Finset

variable {p q : ℤ[X]} {T W U : ℕ}

lemma geom (h : 2 ≤ T) (b : ℕ) :
    (∑ i ∈ range b, (T:ℤ)^i)*T ≤ 2*(T:ℤ)^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ,add_mul,pow_succ]
    have := mul_le_mul_of_nonneg_left (show (2:ℤ) ≤ T by omega)
      (by positivity : 0 ≤ (T:ℤ)^b)
    linarith

lemma lead_bound (h : 2 ≤ T) (hW : ∀ i, |p.coeff i| ≤ (W:ℤ)) :
    |p.eval (T:ℤ) - p.leadingCoeff*(T:ℤ)^p.natDegree| *T ≤
      2*(W:ℤ)*(T:ℤ)^p.natDegree := by
  rw [eval_eq_sum_range,sum_range_succ,leadingCoeff,add_sub_cancel_right]
  have low : |∑ i ∈ range p.natDegree, p.coeff i*(T:ℤ)^i| ≤
      W * ∑ i ∈ range p.natDegree, (T:ℤ)^i := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (T:ℤ))]
    exact mul_le_mul_of_nonneg_right (hW i) (by positivity)
  refine (mul_le_mul_of_nonneg_right low (by positivity : 0 ≤ (T:ℤ))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (geom h p.natDegree) (by positivity : 0 ≤ (W:ℤ))]

lemma digits (hp : p.Monic) (hd : 0 < p.natDegree) (hq : PositiveCoeffs q)
    (hu : q.eval 1 ≤ U) (ht : 4*(weight p + U)+2 < T)
    (lo : (T:ℤ)^p.natDegree ≤ q.eval (T:ℤ)) (hi : q.eval (T:ℤ) < p.eval (T:ℤ)) :
    ∃ b < p.natDegree, ∃ c ≤ weight p, 0 < c ∧
      |p.eval (T:ℤ) - q.eval (T:ℤ) - c*(T:ℤ)^b| *T ≤
        2*((weight p:ℤ) + U)*(T:ℤ)^b := by
  let R := p-q
  have he : R.eval (T:ℤ) = p.eval (T:ℤ) - q.eval (T:ℤ) := eval_sub _ _ _
  have pos : 0 < R.eval (T:ℤ) := he.symm ▸ sub_pos.mpr hi
  have ne : R ≠ 0 := by intro e;rw [e,eval_zero] at pos;omega
  have bound : ∀ i, |R.coeff i| ≤ ((weight p+U:ℕ):ℤ) := by
    intro i
    have := coeff_weight p i
    have := hq i
    have := (hq.bound i).trans hu
    unfold R
    rw [coeff_sub,abs_le]
    omega
  have h := lead_bound (T:=T) (by omega) bound
  rw [Nat.cast_add] at h
  have hT : 0 < (T:ℤ) := by omega
  let z := (T:ℤ)^R.natDegree
  have hz : 0 < z := by unfold z;positivity
  have small : 2*((weight p:ℤ)+U)*z < z*T := by
    rw [mul_comm z]
    exact mul_lt_mul_of_pos_right (by omega) hz
  have lc : 0 < R.leadingCoeff := by
    have nz := leadingCoeff_ne_zero.mpr ne
    by_contra! e
    have neg : R.leadingCoeff*z ≤ -z := by
      simpa using mul_le_mul_of_nonneg_right (show R.leadingCoeff ≤ -1 by omega) hz.le
    have le := (mul_le_mul_of_nonneg_right (le_abs_self _) hT.le).trans (h.trans_lt small).le
    change (R.eval _ - R.leadingCoeff*z)*T ≤ z*T at le
    have := le_of_mul_le_mul_right le hT
    linarith
  have ub : R.leadingCoeff ≤ (weight p:ℤ) := by
    rw [leadingCoeff]
    have := coeff_weight p R.natDegree
    have := hq R.natDegree
    rw [show R.coeff R.natDegree = p.coeff R.natDegree - q.coeff R.natDegree from coeff_sub _ _ _]
    omega
  have lower : z*T ≤ R.eval (T:ℤ)*T + 2*((weight p:ℤ)+U)*z := by
    have le := (mul_le_mul_of_nonneg_right (neg_le_abs _) hT.le).trans h
    have e : z ≤ R.leadingCoeff*z := by
      simpa using mul_le_mul_of_nonneg_right (show 1 ≤ R.leadingCoeff by omega) hz.le
    unfold z at *
    linarith only [le,mul_le_mul_of_nonneg_right e hT.le]
  have deg : R.natDegree < p.natDegree := by
    by_contra! e
    have h₀ := (abs_le.mp (monic_bound hp (show 1 ≤ T by omega))).2
    have h₁ : R.eval (T:ℤ)*T ≤ (weight p:ℤ)*z := by
      calc
        _ ≤ ((weight p:ℤ)*(T:ℤ)^(p.natDegree-1))*T :=
          mul_le_mul_of_nonneg_right (by linarith) hT.le
        _ ≤ _ := by
          rw [mul_assoc,←pow_succ,Nat.sub_add_cancel hd]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) e) (by positivity)
    have h₂ := mul_lt_mul_of_pos_right
      (show (weight p:ℤ)+2*((weight p:ℤ)+U) < T by omega) hz
    linarith only [lower,h₁,h₂]
  refine ⟨_,deg,R.leadingCoeff.toNat,by omega,by omega,?_⟩
  rw [←he,Int.toNat_of_nonneg lc.le]
  exact h

end AMC.Stabilize
