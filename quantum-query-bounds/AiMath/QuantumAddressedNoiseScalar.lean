module

public import AiMath.QuantumAddressedNoiseTwoPoint

@[expose] public section

namespace AiMath.Quantum

/-- Homogeneous form of the two-point inequality for nonnegative data. -/
theorem noise_two_point_power {r a b : ℝ} (hr : 1 ≤ r) (hr2 : r ≤ 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (((a+b)/2)^2+(r-1)*((a-b)/2)^2)^(r/2) ≤ (a^r+b^r)/2 := by
  wlog hba : b ≤ a generalizing a b
  · have h := this hb ha (by linarith : a ≤ b)
    have he : ((a+b)/2)^2+(r-1)*((a-b)/2)^2 =
        ((b+a)/2)^2+(r-1)*((b-a)/2)^2 := by ring
    rw [he,add_comm (a^r)]
    exact h
  by_cases hab : a+b=0
  · have haz : a=0 := by linarith
    have hbz : b=0 := by linarith
    simp [haz,hbz,Real.zero_rpow (by linarith : r ≠ 0),Real.zero_rpow (by linarith : r/2 ≠ 0)]
  have habp : 0 < a+b := lt_of_le_of_ne (by linarith) (Ne.symm hab)
  let c := (a+b)/2
  let t := (a-b)/(a+b)
  have hc : 0 < c := by dsimp [c]; positivity
  have ht : 0 ≤ t := div_nonneg (by linarith) habp.le
  have ht1 : t ≤ 1 := (div_le_one habp).mpr (by linarith)
  have hp : c*(1+t)=a := by dsimp [c,t]; field_simp; ring
  have hm : c*(1-t)=b := by dsimp [c,t]; field_simp; ring
  have he : c^2*(1+(r-1)*t^2)=((a+b)/2)^2+(r-1)*((a-b)/2)^2 := by
    dsimp [c,t]
    field_simp <;> ring
  have hs : (c^2)^(r/2)=c^r := by
    rw [← Real.rpow_natCast c 2,← Real.rpow_mul hc.le]
    congr 1
    ring
  have h := mul_le_mul_of_nonneg_left (noise_two_point_normalized hr hr2 ht ht1)
    (Real.rpow_nonneg hc.le r)
  calc
    _ = c^r*(1+(r-1)*t^2)^(r/2) := by rw [← he,Real.mul_rpow (sq_nonneg c) (by nlinarith [sq_nonneg t]),hs]
    _ ≤ c^r*(((1+t)^r+(1-t)^r)/2) := h
    _ = (a^r+b^r)/2 := by
      rw [← mul_div_assoc,mul_add,← Real.mul_rpow hc.le (by linarith : 0 ≤ 1+t),
        ← Real.mul_rpow hc.le (by linarith : 0 ≤ 1-t),hp,hm]

/-- A binary symmetric channel contracts L^(1+s²) into L². -/
theorem noise_two_point_channel {s a b : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (((1+s)/2*a+(1-s)/2*b)^2+((1-s)/2*a+(1+s)/2*b)^2)/2 ≤
      ((a^(1+s^2)+b^(1+s^2))/2)^(2/(1+s^2)) := by
  let r := 1+s^2
  have hr : 1 ≤ r := by dsimp [r]; nlinarith [sq_nonneg s]
  have hr2 : r ≤ 2 := by dsimp [r]; nlinarith
  have hp : 0 < r := by linarith
  have he : (((1+s)/2*a+(1-s)/2*b)^2+((1-s)/2*a+(1+s)/2*b)^2)/2 =
      ((a+b)/2)^2+(r-1)*((a-b)/2)^2 := by dsimp [r]; ring
  rw [he]
  have h := Real.rpow_le_rpow (by positivity)
    (noise_two_point_power hr hr2 ha hb) (by positivity : 0 ≤ 2/r)
  have hexp : r/2*(2/r)=1 := by field_simp
  simpa only [← Real.rpow_mul (by positivity : 0 ≤ ((a+b)/2)^2+(r-1)*((a-b)/2)^2),hexp,Real.rpow_one] using h

#print axioms noise_two_point_channel
end AiMath.Quantum
