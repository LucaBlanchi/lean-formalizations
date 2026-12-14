module

public import AiMath.QuantumHammingLayerSupport

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators

noncomputable def radialBias {n : ℕ} (x : Cube n) : ℝ :=
  ((colorSet x false).card:ℝ)-((colorSet x true).card:ℝ)

noncomputable def radialMu (n j : ℕ) (x : Cube n) : ℝ :=radialBias x/(n-2*j:ℕ)

noncomputable def radialBeta (n j : ℕ) (x : Cube n) : ℝ :=
  (Real.sqrt (j+1:ℕ)*Real.sqrt (Lambda n (j+1) x))/
    (((n-2*j:ℕ):ℝ)*Real.sqrt (Lambda n j x))

 theorem radialBeta_pos (n j : ℕ) (x : Cube n)
    (hj : j<min (colorSet x false).card (colorSet x true).card) : 0<radialBeta n j x := by
  have hL:=Lambda_pos n j x hj.le
  have hNext:=Lambda_pos n (j+1) x (Nat.succ_le_of_lt hj)
  have hr : (0:ℝ)<((n-2*j:ℕ):ℝ) :=Nat.cast_pos.mpr (radial_remaining_pos x hj)
  unfold radialBeta
  exact div_pos
    (mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos j))) (Real.sqrt_pos.mpr hNext))
    (mul_pos hr (Real.sqrt_pos.mpr hL))

 theorem radialBeta_sq (n j : ℕ) (x : Cube n)
    (hj : j<min (colorSet x false).card (colorSet x true).card) :
    (radialBeta n j x)^2=
      (4*(((colorSet x false).card-j:ℕ):ℝ)*(((colorSet x true).card-j:ℕ):ℝ))/
        (((n-2*j:ℕ):ℝ)^2) := by
  have hL:=Lambda_pos n j x hj.le
  have hNext:=Lambda_pos n (j+1) x (Nat.succ_le_of_lt hj)
  have hr : (0:ℝ)<((n-2*j:ℕ):ℝ) :=Nat.cast_pos.mpr (radial_remaining_pos x hj)
  calc
    _ = (((j+1:ℕ):ℝ)*Lambda n (j+1) x)/
        ((((n-2*j:ℕ):ℝ)^2)*Lambda n j x) := by
      simp only [radialBeta,div_pow,mul_pow,Real.sq_sqrt hL.le,Real.sq_sqrt hNext.le,
        Real.sq_sqrt (Nat.cast_nonneg (j+1))]
    _ = _ := by
      rw [Lambda_recurrence]
      field_simp [hr.ne',hL.ne'] <;> ring

 theorem radialMu_sq_add_beta_sq (n j : ℕ) (x : Cube n)
    (hj : j<min (colorSet x false).card (colorSet x true).card) :
    (radialMu n j x)^2+(radialBeta n j x)^2=1 := by
  have ht:=color_card_total x
  have h0 : j≤(colorSet x false).card:=le_trans hj.le (min_le_left _ _)
  have h1 : j≤(colorSet x true).card:=le_trans hj.le (min_le_right _ _)
  have hr : (0:ℝ)<((n-2*j:ℕ):ℝ) :=Nat.cast_pos.mpr (radial_remaining_pos x hj)
  have hsum : (((colorSet x false).card-j:ℕ):ℝ)+(((colorSet x true).card-j:ℕ):ℝ)=
      ((n-2*j:ℕ):ℝ) := by
    rw [Nat.cast_sub h0,Nat.cast_sub h1,Nat.cast_sub (radial_twice_size_le x hj.le)]
    have ht' : ((colorSet x false).card:ℝ)+((colorSet x true).card:ℝ)=(n:ℝ) := by exact_mod_cast ht
    push_cast
    linarith
  have hb : radialBias x=(((colorSet x false).card-j:ℕ):ℝ)-
      (((colorSet x true).card-j:ℕ):ℝ) := by
    rw [Nat.cast_sub h0,Nat.cast_sub h1]
    unfold radialBias
    ring
  rw [radialMu,div_pow,hb,radialBeta_sq n j x hj]
  rw [←add_div]
  apply (div_eq_one_iff_eq (pow_ne_zero 2 hr.ne')).mpr
  rw [←hsum]
  ring

#print axioms radialMu_sq_add_beta_sq
#print axioms radialBeta_pos
end AiMath.Quantum.Hamming
