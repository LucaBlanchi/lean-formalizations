module

public import AiMath.QuantumMatrixSpectralLower

@[expose] public section

namespace AiMath.Quantum

open scoped BigOperators MatrixOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Normalized deterministic γ/2 lower bound for every binary real POVM.
The dimension hypotheses are exactly γ≤|C|/|B|≤2γ (small-tail regime),
and the mass identity is |C|σ=γκ. All Fourier-specific premises remain
explicit; the measurement and spectral estimates are not assumed. -/
theorem deterministic_parallel_error_lower_normalized
    (J : Matrix ι ι ℝ) (H : Matrix κ κ ℝ) (X : Matrix ι κ ℝ)
    (G : Matrix ι ι ℝ) (u : ι → ℝ) (c γ ρ σ κval : ℝ)
    (hJ : J.IsHermitian) (hH : H.IsHermitian)
    (hU : Matrix.fromBlocks J X X.transpose H *
      Matrix.fromBlocks J X X.transpose H = 1)
    (hG : G.PosSemidef) (hGc : (1-G).PosSemidef)
    (hu0 : ∀ i, 0 ≤ u i) (hc0 : 0 ≤ c)
    (hu : ∑ i, (u i)^2 = 1) (hc : ∑ _ : ι, c^2 = 1)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1/2) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1/2)
    (hσ0 : 0 ≤ σ) (hκ0 : 0 ≤ κval)
    (hratio0 : γ ≤ c^2 * (Fintype.card κ : ℝ))
    (hratio1 : c^2 * (Fintype.card κ : ℝ) ≤ 2*γ)
    (hmass : (Fintype.card κ : ℝ)*σ = γ*κval)
    (hgap : (∑ i, ∑ j, u i * (J i j)^2 * u j) ≤
      (1-γ)*(∑ i, u i*c)^2 + ρ*(1-(1-γ)*(∑ i, u i*c)^2))
    (hF : Matrix.trace (H*H) ≤ (Fintype.card κ : ℝ)*(γ+ρ))
    (hX : ∀ j, (∑ i, (X i j)^4) ≤ σ) :
    (γ/2)*(1-Real.sqrt (γ+ρ)-16*Real.sqrt (γ*κval)) ≤
      (1-Matrix.trace ((G+G-1)*(Matrix.diagonal u * J * Matrix.diagonal u)))/2 := by
  let m : ℝ := Fintype.card κ
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hbase := deterministic_parallel_error_lower J H X G u c γ ρ σ
    hJ hH hU hG hGc hu0 hc0 hu hc hγ0 hρ0 hρ hσ0 hratio1 hgap hF hX
  have hsqrt : Real.sqrt (γ+ρ) ≤ 1 := by
    have h := Real.sqrt_le_sqrt (show γ+ρ ≤ (1 : ℝ) by linarith)
    simpa using h
  have hlead := mul_le_mul_of_nonneg_right hratio0 (sub_nonneg.mpr hsqrt)
  have hmass0 : 0 ≤ m*σ := mul_nonneg hm0 hσ0
  have hsquares : (c*m*Real.sqrt σ*Real.sqrt γ)^2 ≤
      (2*γ*Real.sqrt (γ*κval))^2 := by
    calc
      _ = (c^2*m)*(m*σ)*γ := by
        simp only [mul_pow, Real.sq_sqrt hσ0, Real.sq_sqrt hγ0]
        ring
      _ ≤ (2*γ)*(m*σ)*γ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hratio1 hmass0) hγ0
      _ ≤ (2*γ*Real.sqrt (γ*κval))^2 := by
        change (2*γ)*((Fintype.card κ : ℝ)*σ)*γ ≤ _
        rw [hmass, mul_pow, Real.sq_sqrt (mul_nonneg hγ0 hκ0)]
        nlinarith [mul_nonneg (pow_nonneg hγ0 3) hκ0]
  have hrhs0 : 0 ≤ 2*γ*Real.sqrt (γ*κval) := by positivity
  have hloss : c*m*Real.sqrt σ*Real.sqrt γ ≤ 2*γ*Real.sqrt (γ*κval) := by
    have h := Real.le_sqrt_of_sq_le hsquares
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg hrhs0] using h
  change c^2*m*(1-Real.sqrt (γ+ρ))-8*c*m*Real.sqrt σ*Real.sqrt γ ≤ _ at hbase
  nlinarith

#print axioms deterministic_parallel_error_lower_normalized

end AiMath.Quantum
