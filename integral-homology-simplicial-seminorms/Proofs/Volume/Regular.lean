module
public import Proofs.Volume.Shape
public import Mathlib.Tactic.LinearCombination
@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

lemma lob_pos : 0 < lob (π/3) := by
  have hp := Real.pi_pos
  have h (x : ℝ) (hx : x ∈ Icc (π/3) (π/2)) : 1/2 < sin x := by
    rw [← sin_pi_div_six]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hx.2 (by linarith [hx.1])
  have ht := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_log_sin (a:=0) (b:=π/3)) (intervalIntegrable_log_sin (b:=π/2))
  simp only [comp_apply] at ht
  rw [integral_log_sin_zero_pi_div_two] at ht
  have hh (x : ℝ) (hx : x ∈ Icc (π/3) (π/2)) : 0 < log (sin x) + log 2 := by
    rw [← log_mul (by linarith [h x hx]) (by norm_num)]
    exact log_pos (by linarith [h x hx])
  have hu : 0 < ∫ t in π/3..π/2, log (sin t) + log 2 :=
    intervalIntegral.integral_pos (by linarith)
      ((continuous_sin.continuousOn.log (fun x hx => by linarith [h x hx])).add continuousOn_const)
      (fun x hx => (hh _ (Ioc_subset_Icc_self hx)).le)
      ⟨π/2,by constructor <;> linarith,hh _ (by constructor <;> linarith)⟩
  rw [intervalIntegral.integral_add (f:=fun t => log (sin t)) (g:=fun _ => log 2) intervalIntegrable_log_sin intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul] at hu
  unfold lob
  linarith

def η : ℂ := Complex.exp ((π/3:ℝ) * Complex.I)
lemma arg_eta : η.arg = π/3 := by
  rw [η,Complex.arg_exp_mul_I,toIocMod_eq_self]
  constructor <;> linarith [pi_pos]

lemma eta_sq : η^2 = η-1 := by
  have h : η^3 = -1 := by
    unfold η
    rw [← Complex.exp_nat_mul]
    push_cast
    rw [show (3:ℂ) * (↑π / 3 * Complex.I) = ↑π * Complex.I by ring,Complex.exp_pi_mul_I]
  have e : η ≠ -1 := by
    intro he
    have := arg_eta
    rw [he,Complex.arg_neg_one] at this
    linarith [pi_pos]
  apply mul_left_cancel₀ (show η + 1 ≠ 0 from mt eq_neg_of_add_eq_zero_left e)
  linear_combination h

lemma eta_ne : η ≠ 0 := Complex.exp_ne_zero _
lemma eta_inv : η⁻¹ = 1 - η := inv_eq_of_mul_eq_one_right (by linear_combination -eta_sq)

lemma regular : 0 < D η := by
  rw [D,← eta_inv,angle_inv,show η⁻¹/η = -η by rw [eta_inv,div_eq_iff eta_ne]; linear_combination eta_sq,
    angle_neg,angle,arg_eta]
  linarith [lob_pos]

lemma D_mirror : D (2-η) = - D (1+η) := by
  have e : 2-η = 1-(-η⁻¹) := by rw [eta_inv];ring
  rw [e, D_flip, ← inv_neg, D_inv (neg_ne_zero.mpr eta_ne),show (1:ℂ)+η = 1-(-η) by ring,D_flip,neg_neg]

end ZeroSeminorm.Vol
