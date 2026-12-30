module
public import Proofs.Volume.Words

@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

lemma ratio (x y z : F) :
    volume x y z = D ((P (x*y)).2 * (P (y*z)).2 / ((P (x*y*z)).2 * (P y).2)) := by
  have e (u v : F) : det (P u) (P (u*v)) = (P v).2 := by
    rw [P_mul,show P u = ρ u o from rfl,rho_det]
    simp [det,o]
  unfold volume V cr
  rw [e x y,mul_assoc x y z,e x (y*z)]
  simp [det,o]

lemma eta_other : 1-η ≠ 0 := by rw [← eta_inv];exact inv_ne_zero eta_ne
lemma eta_other' : -1+η ≠ 0 := by rw [show -1+η = -(1-η) by ring];exact neg_ne_zero.mpr eta_other

lemma calc₁ : volume fa b a = D (2-η) := by
  rw [ratio,fa]
  simp only [mul_assoc,at_abab,at_ba,at_ababa,at_b]
  congr 1
  apply (div_eq_iff (mul_ne_zero (neg_ne_zero.mpr eta_ne) eta_ne)).mpr
  linear_combination -η*eta_sq

lemma calc₂ : volume (fa*fb) a⁻¹ b⁻¹ = D (1+η) := by
  rw [ratio,fa,fb]
  simp only [mul_assoc,mul_inv_cancel,mul_one,at_abab,at_AB,at_aba,at_A]
  congr 1
  apply (div_eq_iff (mul_ne_zero eta_other eta_other')).mpr
  linear_combination (1+η)*eta_sq

lemma calc₃ : volume (fa*fb) (a⁻¹*b⁻¹) a⁻¹ = D (1-η) := by
  rw [ratio,fa,fb]
  simp only [mul_assoc,mul_inv_cancel,mul_one,mul_inv_cancel_left,at_aba,at_ABA,at_ab,at_AB]
  congr 1
  apply (div_eq_iff (mul_ne_zero (neg_ne_zero.mpr eta_ne) (neg_ne_zero.mpr eta_ne))).mpr
  linear_combination -(1-η)*eta_sq

lemma calc₄ : volume fa a⁻¹ b⁻¹ = D η := by
  rw [ratio,fa]
  simp only [mul_assoc,mul_inv_cancel,mul_one,at_ab,at_AB,at_a,at_A]
  congr 1
  apply (div_eq_iff (mul_ne_zero eta_other eta_other')).mpr
  linear_combination η*eta_sq

lemma calc₅ : volume (fa*fb*fa⁻¹) a⁻¹ b⁻¹ = 0 := by
  rw [ratio,show fa*fb*fa⁻¹*a⁻¹*b⁻¹ = c by rw [← fixed_c,fb,mul_inv_rev,mul_assoc _ a⁻¹]]
  simp [c,mul_assoc,at_abAB]

end ZeroSeminorm.Vol
