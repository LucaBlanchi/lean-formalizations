module

public import AiMath.LittlewoodSparseMagnitude

@[expose] public section

namespace AiMath.Littlewood

/-- Uniform magnitude-generating cost when at most sigma*n positions are
active. This estimate retains the small-density dependence. -/
theorem sparse_density_magnitude_cap (N k : ℕ) {σ : ℝ} (hσ : 0<σ)
    (hk : (k:ℝ)≤σ*(N:ℝ)) :
    (Nat.floor (2*Real.sqrt ((N+1:ℝ)*k)):ℝ)*Real.sqrt σ≤2*σ*(N+1:ℝ) := by
  have hk' : (k:ℝ)≤σ*(N+1:ℝ) := by nlinarith
  have harg : (N+1:ℝ)*(k:ℝ)≤(Real.sqrt σ*(N+1:ℝ))^2 := by
    calc
      _ ≤ (N+1:ℝ)*(σ*(N+1:ℝ)) := mul_le_mul_of_nonneg_left hk' (by positivity)
      _ = _ := by rw [mul_pow,Real.sq_sqrt hσ.le]; ring
  have hroot : Real.sqrt ((N+1:ℝ)*k)≤Real.sqrt σ*(N+1:ℝ) :=
    (Real.sqrt_le_iff).mpr ⟨by positivity,harg⟩
  have hf := Nat.floor_le (show 0≤2*Real.sqrt ((N+1:ℝ)*k) by positivity)
  calc
    _ ≤ (2*Real.sqrt ((N+1:ℝ)*k))*Real.sqrt σ :=
      mul_le_mul_of_nonneg_right hf (Real.sqrt_nonneg σ)
    _ ≤ (2*(Real.sqrt σ*(N+1:ℝ)))*Real.sqrt σ :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg σ)
    _ = 2*(N+1:ℝ)*(Real.sqrt σ)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hσ.le]; ring

#print axioms sparse_density_magnitude_cap
end AiMath.Littlewood
