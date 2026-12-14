module

public import AiMath.QuantumTailContinuity
public import AiMath.LittlewoodBinomialEntropyTaylor

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

/-- The reused dependency is a single pure logarithm/Taylor file importing
Mathlib only, not the Littlewood polynomial proof graph. -/
theorem binomialRate_centered_error {d : ℝ} (hd : |d|≤1/4) :
    |binomialRate (1/2+d)-2*d^2|≤40*d^4 := by
  have hu : |2*(1/2+d)-1|≤1/2 := by
    have he : 2*((1/2:ℝ)+d)-1=2*d := by ring
    rw [he, abs_mul]
    norm_num
    linarith
  have h := AiMath.Littlewood.symmetric_binomial_entropy_error hu
  have he : (1+(2*((1/2:ℝ)+d)-1))*Real.log (1+(2*(1/2+d)-1))+
      (1-(2*(1/2+d)-1))*Real.log (1-(2*(1/2+d)-1))-(2*(1/2+d)-1)^2 =
      2*(binomialRate (1/2+d)-2*d^2) := by
    have h1 : 1+(2*((1/2:ℝ)+d)-1)=2*(1/2+d) := by ring
    have h2 : 1-(2*((1/2:ℝ)+d)-1)=2*(1-(1/2+d)) := by ring
    rw [h1,h2]
    unfold binomialRate
    ring
  rw [he, abs_mul] at h
  norm_num at h
  nlinarith

/-- Exact coefficient 2 for arbitrary nonnegative scalings. This is derived
from the quartic Taylor remainder, not assumed as a rate-function limit. -/
theorem binomialRate_scaled_center_tendsto (a d : ℕ → ℝ) {b : ℝ}
    (ha : ∀ᶠ n in atTop, 0≤a n) (hd : Tendsto d atTop (𝓝 0))
    (had : Tendsto (fun n => a n*d n^2) atTop (𝓝 b)) :
    Tendsto (fun n => a n*binomialRate (1/2+d n)) atTop (𝓝 (2*b)) := by
  let D := fun n => a n*(binomialRate (1/2+d n)-2*d n^2)
  have hsmall : ∀ᶠ n in atTop, |d n|<1/4 :=
    (tendsto_order.mp hd.abs).2 _ (by norm_num)
  have hU : Tendsto (fun n => 40*(a n*d n^2)*d n^2) atTop (𝓝 0) := by
    simpa using (had.const_mul 40).mul (hd.pow 2)
  have hb : ∀ᶠ n in atTop, |D n|≤40*(a n*d n^2)*d n^2 := by
    filter_upwards [ha,hsmall] with n han hdn
    have he := binomialRate_centered_error hdn.le
    calc
      |D n| = a n*|binomialRate (1/2+d n)-2*d n^2| := by
        dsimp [D]
        rw [abs_mul, abs_of_nonneg han]
      _ ≤ a n*(40*d n^4) := mul_le_mul_of_nonneg_left he han
      _ = _ := by ring
  have hAbs : Tendsto (fun n => |D n|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) hb hU
  have hD : Tendsto D atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using hAbs
  have heq : (fun n => a n*binomialRate (1/2+d n)) =
      (fun n => D n+2*(a n*d n^2)) := by
    funext n
    dsimp [D]
    ring
  rw [heq]
  simpa only [zero_add] using hD.add (had.const_mul 2)

#print axioms binomialRate_scaled_center_tendsto
end AiMath.Quantum
