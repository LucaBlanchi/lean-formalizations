module

public import AiMath.QuantumHammingSamplerFail

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Cslib Cslib.Quantum

 theorem hammingSamplerK_fail_amplitude (r : ℕ) [NeZero r] (x : Cube r) :
    (hammingSamplerK r x (ket none)).ofLp none=
      (((∑i,bitSign (x i))/(r:ℝ):ℝ):ℂ) := by
  have hr : 0<(r:ℝ):=Nat.cast_pos.mpr (NeZero.pos r)
  have hc : ((Real.sqrt (r:ℝ))⁻¹)^2=(r:ℝ)⁻¹ := by
    rw [inv_pow,Real.sq_sqrt hr.le]
  have he : (Real.sqrt (r:ℝ))⁻¹*(∑i,bitSign (x i)*(Real.sqrt (r:ℝ))⁻¹)=
      (∑i,bitSign (x i))/(r:ℝ) := by
    rw [←Finset.sum_mul]
    calc
      _ = (∑i,bitSign (x i))*((Real.sqrt (r:ℝ))⁻¹)^2 := by ring
      _ = _ := by rw [hc,div_eq_mul_inv]
  rw [hammingSamplerK_fail,hammingSamplerIsometry_fail]
  simp only [WithLp.ofLp_toLp]
  exact_mod_cast he

 theorem hammingSamplerK_pair_amplitude (r : ℕ) [NeZero r] (x : Cube r) (i j : Fin r) :
    (hammingSamplerK r x (ket none)).ofLp (some (i,j))=
      (((bitSign (x i)-bitSign (x j))/(Real.sqrt 2*(r:ℝ)):ℝ):ℂ) := by
  have hr : 0<(r:ℝ):=Nat.cast_pos.mpr (NeZero.pos r)
  have hs : Real.sqrt (r:ℝ)*Real.sqrt (r:ℝ)=(r:ℝ) := by
    nlinarith [Real.sq_sqrt hr.le]
  have hc : (Real.sqrt (2*(r:ℝ)))⁻¹*(Real.sqrt (r:ℝ))⁻¹=
      (Real.sqrt 2*(r:ℝ))⁻¹ := by
    calc
      _ = (Real.sqrt (2*(r:ℝ))*Real.sqrt (r:ℝ))⁻¹ := by rw [mul_inv_rev];ring
      _ = _ := by congr 1;rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),mul_assoc,hs]
  have he : (Real.sqrt (2*(r:ℝ)))⁻¹*
      (bitSign (x i)*(Real.sqrt (r:ℝ))⁻¹-bitSign (x j)*(Real.sqrt (r:ℝ))⁻¹)=
        (bitSign (x i)-bitSign (x j))/(Real.sqrt 2*(r:ℝ)) := by
    calc
      _ = (bitSign (x i)-bitSign (x j))*
          ((Real.sqrt (2*(r:ℝ)))⁻¹*(Real.sqrt (r:ℝ))⁻¹) := by ring
      _ = _ := by rw [hc,div_eq_mul_inv]
  rw [hammingSamplerK_fail,hammingSamplerIsometry_pair]
  simp only [WithLp.ofLp_toLp]
  exact_mod_cast he

#print axioms hammingSamplerK_pair_amplitude
end AiMath.Quantum
