module

public import Proofs.Translations

@[expose] public noncomputable section

namespace ProfiniteFibres.Euler
open Classical

lemma fraction {x : ℚ} (h : x ≠ 0) : -x⁻¹ - 1 = -(x+1)/x := by
  field_simp
  ring

lemma relation (x : ℚ) (h : x ≠ 0) (e : x+1 ≠ 0) : -(x+1)⁻¹ + 1 = -(-x⁻¹ - 1)⁻¹ := by
  rw [fraction h,inv_div,div_neg,neg_neg]
  field_simp
  ring

lemma triangle : T * turn * T = turn * R * turn := by
  apply run_ext
  intro n x
  simp only [run_mul]
  induction x using WithBot.recBotCoe with
  | bot =>
    rw [T_bot,run_turn,w_bot,T_coe,R_coe,run_turn,w_neg _ (by norm_num : (0:ℚ)-1<0)]
    norm_num
  | coe x =>
    rw [T_coe,run_turn,run_turn]
    rcases lt_trichotomy x 0 with hx|hx|hx
    · rw [w_neg n hx,R_coe,run_turn]
      rcases lt_trichotomy (x+1) 0 with h|h|h
      · have he : -x⁻¹ - 1 < 0 := by
          rw [fraction hx.ne]; exact div_neg_of_pos_of_neg (neg_pos.mpr h) hx
        rw [w_neg _ h,T_coe,w_neg _ he,relation _ hx.ne h.ne]
      · have he : -x⁻¹ - 1 = 0 := by rw [fraction hx.ne,h,neg_zero,zero_div]
        rw [h,he,w_zero,T_bot]
      have he : 0 < -x⁻¹ - 1 := by
        rw [fraction hx.ne]; exact div_pos_of_neg_of_neg (neg_neg_of_pos h) hx
      rw [w_pos _ h,T_coe,w_pos _ he,relation _ hx.ne h.ne']
    · subst x
      rw [zero_add,w_pos _ one_pos,T_coe,w_zero,R_bot,run_turn,w_bot]
      norm_num
    have h : 0 < x+1 := by linarith
    have he : -x⁻¹ - 1 < 0 := by linarith [inv_pos.mpr hx]
    rw [w_pos _ h,T_coe,w_pos _ hx,R_coe,run_turn,w_neg _ he,relation _ hx.ne' h.ne']

lemma lifted : T * (MulAut.conj turn T) * T = turn := by
  rw [MulAut.conj_apply,← mul_assoc,← mul_assoc,triangle,← inverse_T]
  rw [mul_inv_cancel_right,inv_mul_cancel_right]

end ProfiniteFibres.Euler
