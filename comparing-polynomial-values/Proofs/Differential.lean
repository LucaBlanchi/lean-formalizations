module

public import Proofs.Descent
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Recover the signs of derivatives with respect to the inner
polynomial, using congruences of finite jets throughout. -/
@[expose] public noncomputable section
namespace PolyPowers
open Polynomial Finset Filter

variable {G U W : ℚ[X]} {a c : ℚ} {m n j : ℕ}

lemma jet_derivative (dv : X^(m+1) ∣ U) : X^m ∣ derivative U := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_derivative,X_pow_dvd_iff.mp dv (i+1) (by omega),zero_mul]

lemma jet_slope (dv : X^(m+1) ∣ G.comp W - (C a+C c*X)) :
    X^m ∣ C c - (derivative G).comp W * derivative W := by
  have hh := jet_derivative dv
  rw [derivative_sub,derivative_comp,derivative_add,derivative_C,derivative_C_mul,derivative_X,
    mul_one,zero_add,mul_comm] at hh
  exact dvd_neg.mp (by rw [neg_sub];exact hh)

/-- The j-th derivative with respect to G, with denominator (G')^(2j) cleared. -/
def dnum (G U : ℚ[X]) : ℕ → ℚ[X]
  | 0 => U
  | j+1 => derivative (dnum G U j)*derivative G -
      C ((2*j:ℕ):ℚ)*(dnum G U j * derivative (derivative G))

lemma derivative_pow_aux (V : ℚ[X]) (k : ℕ) :
    V * derivative (V^k) = C (k:ℚ)*V^k*derivative V := by
  cases k with
  | zero => simp
  | succ k => rw [derivative_pow,Nat.add_sub_cancel,pow_succ];ring

set_option maxHeartbeats 600000 in
lemma differential_step {P Q T Z E V : ℚ[X]} (k : ℕ)
    (prior : X^m ∣ C a * Z - T * P^k)
    (prev : X^m ∣ C a * (V*E) - (derivative T * P^k + T * derivative (P^k)))
    (slope : X^m ∣ C c - P * V) (chain : derivative P = V * Q) :
    X^m ∣ C (a*c) * (E*P - C (k:ℚ)*(Z * Q)) - derivative T * P^(k+2) := by
  let B := C (k:ℚ)
  have scalar := derivative_pow_aux P k
  rw [chain] at scalar
  have alg :
      C (a*c) * (E*P - B*(Z * Q)) - derivative T * P^(k+2) =
      P^2 * (C a * (V*E) - (derivative T * P^k + T * derivative (P^k))) -
      (B*Q*C c)*(C a * Z - T * P^k) +
      (C a * P * E - T*B*Q*P^k)*(C c-P*V) := by
    rw [map_mul,pow_add]
    unfold B
    linear_combination P*T*scalar
  rw [show C (k:ℚ) = B from rfl,alg]
  exact dvd_add (dvd_sub (dvd_mul_of_dvd_right prev _) (dvd_mul_of_dvd_right prior _))
    (dvd_mul_of_dvd_right slope _)

lemma differential_transport (G W U : ℚ[X]) (c : ℚ) (j m : ℕ)
    (slope : X^(m+j) ∣ C c - (derivative G).comp W * derivative W) :
    X^m ∣ C (c^j) * (dnum G U j).comp W -
      derivative^[j] (U.comp W) * ((derivative G).comp W)^(2*j) := by
  induction j generalizing m with
  | zero => simp [dnum]
  | succ j ih =>
    have prev := ih (m+1) (by rw [show m+1+j = m+j.succ by omega];exact slope)
    have h := jet_derivative prev
    rw [derivative_sub,derivative_C_mul,derivative_comp,derivative_mul] at h
    rw [dnum,sub_comp,mul_comp,C_mul_comp,mul_comp,Function.iterate_succ_apply',pow_succ,
      show 2*j.succ = 2*j+2 by omega]
    exact differential_step (2*j) ((pow_dvd_pow _ (Nat.le_succ m)).trans prev) h
      ((pow_dvd_pow _ (Nat.le_add_right _ _)).trans slope) (derivative_comp _ _)

lemma jet_sign (U : ℚ[X]) (pos : 0 < c)
    (w : W.eval 0 = a) (dv : X^(j+2) ∣ G.comp W - (C (G.eval a)+C c*X))
    (sign : 0 ≤ (U.comp W).coeff j) :
    0 ≤ (dnum G U j).eval a := by
  have h := differential_transport G W U c j 1
    (by rw [show 1+j = j+1 by omega];exact jet_slope dv)
  have e := X_pow_dvd_iff.mp h 0 (by decide)
  rw [coeff_sub,sub_eq_zero,coeff_zero_eq_eval_zero,eval_mul,eval_C,eval_comp,w,
    coeff_zero_eq_eval_zero,eval_mul,←coeff_zero_eq_eval_zero,coeff_iterate_derivative,
    zero_add,eval_pow] at e
  apply nonneg_of_mul_nonneg_right _ (pow_pos pos j)
  rw [e]
  exact mul_nonneg (by rw [nsmul_eq_mul];exact mul_nonneg (by positivity) sign)
    (by rw [mul_comm,pow_mul];positivity)

end PolyPowers
