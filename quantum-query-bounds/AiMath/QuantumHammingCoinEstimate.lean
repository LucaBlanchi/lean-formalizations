module

public import AiMath.QuantumHammingCoefficients
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

theorem chiUp_ge_half (n b x : ℝ) : (1/2:ℝ)≤chiUp n b x := by
  have hp := chiUp_pos n b x
  have hs := chiUp_sq n b x
  have hb : 0≤beta n b x := Real.sqrt_nonneg _
  nlinarith

theorem chiUp_difference_le {n b bh x : ℝ} :
    |chiUp n b x-chiUp n bh x|≤|beta n b x-beta n bh x|/2 := by
  have hp := chiUp_pos n b x
  have hph := chiUp_pos n bh x
  have hsum : 1≤chiUp n b x+chiUp n bh x := by
    linarith [chiUp_ge_half n b x,chiUp_ge_half n bh x]
  have hc : (chiUp n b x-chiUp n bh x)*(chiUp n b x+chiUp n bh x)=
      (beta n b x-beta n bh x)/2 := by
    nlinarith [chiUp_sq n b x,chiUp_sq n bh x]
  have hh := congrArg abs hc
  rw [abs_mul,abs_of_pos (add_pos hp hph),abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  calc
    _ ≤ |chiUp n b x-chiUp n bh x| * (chiUp n b x+chiUp n bh x) :=
      le_mul_of_one_le_right (abs_nonneg _) hsum
    _ = _ := hh

theorem mu_bias_difference {n b bh x : ℝ} (hr : 0<n-2*x) :
    |mu n b x-mu n bh x|=|b-bh|/(n-2*x) := by
  rw [mu,mu,←sub_div,abs_div,abs_of_pos hr]

theorem chiDown_difference_le {n b bh x : ℝ}
    (hr : 0<n-2*x) (hbh : |bh|<n-2*x) :
    |chiDown n b x-chiDown n bh x|≤
      |mu n b x-mu n bh x|+2*|chiUp n b x-chiUp n bh x| := by
  let u := chiUp n b x
  let v := chiUp n bh x
  have hu : 0<u := chiUp_pos n b x
  have hv : 0<v := chiUp_pos n bh x
  have hul : (1/2:ℝ)≤u := chiUp_ge_half n b x
  have hvl : (1/2:ℝ)≤v := chiUp_ge_half n bh x
  have hm : |mu n bh x|≤1 := (mu_abs_lt_one hr hbh).le
  have he : chiDown n b x-chiDown n bh x=
      (mu n b x-mu n bh x)/(2*u)+mu n bh x*(v-u)/(2*u*v) := by
    dsimp only [chiDown,u,v]
    field_simp [(chiUp_pos n b x).ne',(chiUp_pos n bh x).ne']
    ring
  have hden : 1/2≤2*u*v := by nlinarith
  rw [he]
  calc
    _ ≤ |(mu n b x-mu n bh x)/(2*u)|+|mu n bh x*(v-u)/(2*u*v)| := abs_add_le _ _
    _ = |mu n b x-mu n bh x|/(2*u)+|mu n bh x| * |v-u|/(2*u*v) := by
      rw [abs_div,abs_of_pos (by positivity : 0<2*u),abs_div,abs_mul,
        abs_of_pos (by positivity : 0<2*u*v)]
    _ ≤ |mu n b x-mu n bh x|/1+1*|v-u|/(1/2) := by
      apply add_le_add
      · exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)
      · apply div_le_div₀
        · positivity
        · exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
        · norm_num
        · exact hden
    _ = _ := by rw [abs_sub_comm v u]; dsimp only [u,v]; ring

theorem coin_bias_difference_le {n b bh x : ℝ}
    (hr : 0<n-2*x) (hbh : |bh|<n-2*x) :
    |chiUp n b x-chiUp n bh x|+|chiDown n b x-chiDown n bh x|≤
      |mu n b x-mu n bh x|+(3/2:ℝ)*|beta n b x-beta n bh x| := by
  have h1 := chiUp_difference_le (n:=n) (b:=b) (bh:=bh) (x:=x)
  have h2 := chiDown_difference_le (b:=b) hr hbh
  linarith

#print axioms chiUp_difference_le
#print axioms chiDown_difference_le
#print axioms coin_bias_difference_le
end
end AiMath.Quantum.Hamming
