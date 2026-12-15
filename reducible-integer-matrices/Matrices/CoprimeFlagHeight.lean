module

public import Matrices.RationalFactorHeight
public import Matrices.KernelDim
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

@[expose] public section


namespace Matrices
open Polynomial Module

noncomputable def flagHeightConstant (n : ℕ) : ℝ :=
  (max 1 (Real.sqrt n * (((n : ℝ) + 1) * (2 * max 1 (n : ℝ)) ^ n * (max 1 (n : ℝ)) ^ n))) ^ n

theorem one_le_flagHeightConstant (n : ℕ) : 1 ≤ flagHeightConstant n :=
  one_le_pow₀ (le_max_left _ _)

variable {n : ℕ} {T : ℝ} {A : Matrix (Fin n) (Fin n) ℤ} {f g : ℚ[X]}

/-- Uniform coefficient for the image of an arbitrary characteristic divisor. -/
theorem rational_factor_height_uniform (hT : 0 ≤ T) (hA : ∀ i j, |(A i j : ℝ)| ≤ T)
    (hg : g.Monic) (hd : g ∣ (A.map (Int.castRingHom ℚ)).charpoly) :
    let P := LinearMap.range (aeval (A.map (Int.castRingHom ℚ)).toLin' g)
    rationalHeight P ≤ flagHeightConstant n * T ^ (finrank ℚ P * g.natDegree) := by
  let P := LinearMap.range (aeval (A.map (Int.castRingHom ℚ)).toLin' g)
  have hk : finrank ℚ P ≤ n := by simpa using P.finrank_le
  have hn : g.natDegree ≤ n := by
    simpa using natDegree_le_of_dvd hd (Matrix.charpoly_monic _).ne_zero
  let N := max 1 (n : ℝ)
  let c (k : ℕ) := Real.sqrt n * (((k : ℝ) + 1) * (2 * N) ^ n * N ^ k)
  have hc : c g.natDegree ≤ max 1 (c n) := by
    refine le_max_of_le_right ?_
    unfold c
    have hN : 1 ≤ N := le_max_left _ _
    gcongr
  have hpow : c g.natDegree ^ finrank ℚ P ≤ flagHeightConstant n :=
    (pow_le_pow_left₀ (by unfold c N; positivity) hc _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hk)
  refine (rational_factor_height hT hA hg hd).trans ?_
  rw [← mul_assoc, mul_pow, Nat.mul_comm (finrank ℚ P), pow_mul]
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

/-- Each coprime cut has height bounded uniformly by its two block sizes. -/
theorem coprime_flag_height (hT : 0 ≤ T) (hA : ∀ i j, |(A i j : ℝ)| ≤ T)
    (hg : g.Monic) (hc : IsCoprime f g)
    (he : f * g = (A.map (Int.castRingHom ℚ)).charpoly) :
    let B := (A.map (Int.castRingHom ℚ)).toLin'
    let W := LinearMap.ker (aeval B f)
    W = LinearMap.range (aeval B g) ∧ finrank ℚ W = f.natDegree ∧
      rationalHeight W ≤ flagHeightConstant n * T ^ (f.natDegree * g.natDegree) := by
  let B := (A.map (Int.castRingHom ℚ)).toLin'
  have hb : B.charpoly = f * g := (Matrix.charpoly_toLin' _).trans he.symm
  have ha : aeval B (f * g) = 0 := by rw [← hb, LinearMap.aeval_self_charpoly]
  have hw := primary_kernel_eq_range hc ha
  have hr := primary_kernel_finrank hc hb
  refine ⟨hw, hr, ?_⟩
  have h := rational_factor_height_uniform hT hA hg (dvd_of_mul_left_eq _ he)
  dsimp only at h
  rw [← hw, hr] at h
  exact h

end Matrices
