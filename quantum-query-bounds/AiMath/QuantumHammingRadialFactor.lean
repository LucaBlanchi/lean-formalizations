module

public import AiMath.QuantumHammingRadialScalar

@[expose] public section

namespace AiMath.Quantum.Hamming

/-- The actual matching-normalization coefficient cancels exactly against
the signed predecessor and successor-layer normalizations. -/
theorem radialBeta_predecessor_factor (n j : ℕ) (x : Cube n)
    (hj : j<min (colorSet x false).card (colorSet x true).card) :
    radialBeta n j x/(Real.sqrt (2*((j+1:ℕ):ℝ))*Real.sqrt (Lambda n (j+1) x))=
      1/(Real.sqrt 2*((n-2*j:ℕ):ℝ)*Real.sqrt (Lambda n j x)) := by
  have hL:=Lambda_pos n j x hj.le
  have hNext:=Lambda_pos n (j+1) x (Nat.succ_le_of_lt hj)
  have hr : (0:ℝ)<((n-2*j:ℕ):ℝ) :=Nat.cast_pos.mpr (radial_remaining_pos x hj)
  have hk : (0:ℝ)<((j+1:ℕ):ℝ):=Nat.cast_pos.mpr (Nat.succ_pos j)
  have hs2 : (0:ℝ)<Real.sqrt 2:=Real.sqrt_pos.mpr (by norm_num)
  unfold radialBeta
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  field_simp [hr.ne',(Real.sqrt_pos.mpr hL).ne',(Real.sqrt_pos.mpr hNext).ne',
    (Real.sqrt_pos.mpr hk).ne',hs2.ne'] <;> ring

#print axioms radialBeta_predecessor_factor
end AiMath.Quantum.Hamming
