module

public import AiMath.QuantumMatrixSpectralGap
public import AiMath.QuantumMatrixSpectralEffect
public import AiMath.QuantumMatrixSpectralBias
public import AiMath.QuantumMatrixSpectralOrder
public import AiMath.QuantumMatrixSpectralBounds
public import AiMath.QuantumMatrixPerturbation

@[expose] public section

namespace AiMath.Quantum

open scoped BigOperators MatrixOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Quantitative finite-matrix backbone of the parallel γ/2 lower bound.
All measurement, square-root trace and diagonal perturbation steps are
proved here. The spectral-gap, missing-block Frobenius and fourth-mass
hypotheses are explicit for the Fourier convolution block to discharge.
The conclusion is twice the actual POVM error, expressed as 1−bias. -/
theorem deterministic_parallel_error_lower
    (J : Matrix ι ι ℝ) (H : Matrix κ κ ℝ) (X : Matrix ι κ ℝ)
    (G : Matrix ι ι ℝ) (u : ι → ℝ) (c γ ρ σ : ℝ)
    (hJ : J.IsHermitian) (hH : H.IsHermitian)
    (hU : Matrix.fromBlocks J X X.transpose H *
      Matrix.fromBlocks J X X.transpose H = 1)
    (hG : G.PosSemidef) (hGc : (1-G).PosSemidef)
    (hu0 : ∀ i, 0 ≤ u i) (hc0 : 0 ≤ c)
    (hu : ∑ i, (u i)^2 = 1) (hc : ∑ _ : ι, c^2 = 1)
    (hγ0 : 0 ≤ γ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1/2) (hσ0 : 0 ≤ σ)
    (hdim : c^2 * (Fintype.card κ : ℝ) ≤ 2*γ)
    (hgap : (∑ i, ∑ j, u i * (J i j)^2 * u j) ≤
      (1-γ)*(∑ i, u i*c)^2 + ρ*(1-(1-γ)*(∑ i, u i*c)^2))
    (hF : Matrix.trace (H*H) ≤ (Fintype.card κ : ℝ)*(γ+ρ))
    (hX : ∀ j, (∑ i, (X i j)^4) ≤ σ) :
    c^2 * (Fintype.card κ : ℝ) * (1-Real.sqrt (γ+ρ)) -
      8*c*(Fintype.card κ : ℝ)*Real.sqrt σ*Real.sqrt γ ≤
      1-Matrix.trace ((G+G-1)*(Matrix.diagonal u * J * Matrix.diagonal u)) := by
  let m : ℝ := Fintype.card κ
  let bias := Matrix.trace ((G+G-1)*(Matrix.diagonal u * J * Matrix.diagonal u))
  let e := (1-bias)/2
  have htwo : 2*e = 1-bias := by dsimp [e]; ring
  by_cases he : e ≤ γ
  · let K : Matrix ι ι ℝ := Matrix.of fun i j => (J i j)^2
    have hQ : (1-2*e)^2 ≤ ∑ i, ∑ j, u i * K i j * u j := by
      have hb := binary_povm_weighted_bias_square_le J G u hJ hu0 hu hG hGc
      have hentry : (∑ i, ∑ j, u i*u j*(J i j)^2) =
          ∑ i, ∑ j, u i*K i j*u j := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        dsimp [K]
        ring
      have heq : 1-2*e = bias := by rw [htwo]; ring
      rw [heq]
      exact hb.trans_eq hentry
    have hdist := weight_closeness_from_spectral_gap K u c e γ ρ
      hu0 hc0 hu hc hγ0 hρ he hQ hgap
    let b : ι → ℝ := fun i => (1-CFC.abs J) i i
    have hb0 : ∀ i, 0 ≤ b i := fun i =>
      (block_absolute_diagonal_defect_bound J H X hJ hU i).1
    have hbX : ∀ i, b i ≤ ∑ j, (X i j)^2 := fun i =>
      (block_absolute_diagonal_defect_bound J H X hJ hU i).2
    let L : Matrix ι κ ℝ := Matrix.of fun i j => (X i j)^2
    have hmass : (∑ i, (b i)^2) ≤ m^2*σ := by
      apply diagonal_mass_square_le L Finset.univ b σ hb0
      · intro i
        simpa [L] using hbX i
      · intro j _
        simpa [L, ← pow_mul] using hX j
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have hmassroot : Real.sqrt (∑ i, (b i)^2) ≤ m*Real.sqrt σ := by
      calc
        _ ≤ Real.sqrt (m^2*σ) := Real.sqrt_le_sqrt hmass
        _ = m*Real.sqrt σ := by
          rw [Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq_eq_abs, abs_of_nonneg hm0]
    have hdistroot : Real.sqrt (∑ i, (u i-c)^2) ≤ 4*Real.sqrt γ := by
      calc
        _ ≤ Real.sqrt (16*γ) := Real.sqrt_le_sqrt hdist
        _ = 4*Real.sqrt γ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]; norm_num
    have hpert := nonnegative_diagonal_perturbation b u c hb0 hc0
    have herror : (∑ i, b i*(u i)^2) ≤ 1-bias := by
      simpa only [b, bias, mul_comm] using
        measurement_error_diagonal_defect_le J G u hJ hG hGc hu
    have htrace : (∑ i, b i) = m-Matrix.trace (CFC.abs H) := by
      exact block_involution_absolute_trace_defect J H X hJ hH hU
    have hHabs := hermitian_absolute_trace_le H hH (γ+ρ) (add_nonneg hγ0 hρ0) hF
    have hsumlower : m*(1-Real.sqrt (γ+ρ)) ≤ ∑ i, b i := by
      rw [htrace]
      nlinarith
    have hmain := mul_le_mul_of_nonneg_left hsumlower (sq_nonneg c)
    have hprod := mul_le_mul hmassroot hdistroot (Real.sqrt_nonneg _)
      (mul_nonneg hm0 (Real.sqrt_nonneg σ))
    have hloss := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 2*c)
    change c^2*m*(1-Real.sqrt (γ+ρ))-8*c*m*Real.sqrt σ*Real.sqrt γ ≤ 1-bias
    nlinarith
  · have hh : γ < e := lt_of_not_ge he
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have hn := mul_nonneg (mul_nonneg (sq_nonneg c) hm0) (Real.sqrt_nonneg (γ+ρ))
    have hl : 0 ≤ 8*c*m*Real.sqrt σ*Real.sqrt γ := by positivity
    change c^2*m*(1-Real.sqrt (γ+ρ))-8*c*m*Real.sqrt σ*Real.sqrt γ ≤ 1-bias
    have hd : c^2*m ≤ 2*γ := hdim
    nlinarith

#print axioms deterministic_parallel_error_lower

end AiMath.Quantum
