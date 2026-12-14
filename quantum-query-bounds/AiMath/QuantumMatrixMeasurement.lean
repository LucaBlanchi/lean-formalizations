module

public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

namespace AiMath.Quantum

open scoped BigOperators Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive sandwich form of the two-effect measurement in §2. -/
noncomputable def interrogationEffect (A : Matrix ι ι ℝ) (s : ℝ) : Matrix ι ι ℝ :=
  (1/2 : ℝ) • ((1 + s • A) * (1 + A * A)⁻¹ * (1 + s • A).conjTranspose)

theorem interrogation_denominator_posDef (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    (1 + A * A).PosDef := by
  have hsq : (A * A).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self A
    rw [hA.eq] at h
    exact h
  exact Matrix.PosDef.one.add_posSemidef hsq

/-- The proposed measurement effects are positive, without assuming any
spectral or trace-norm inequality. -/
theorem interrogationEffect_posSemidef
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (s : ℝ) :
    (interrogationEffect A s).PosSemidef := by
  have hQ := (interrogation_denominator_posDef A hA).inv.posSemidef
  exact (hQ.mul_mul_conjTranspose_same (1 + s • A)).smul (by norm_num)

/-- The two positive effects sum to identity. Hence they form a binary POVM.
The operator error bound is audited separately. -/
theorem interrogationEffect_sum
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    interrogationEffect A 1 + interrogationEffect A (-1) = 1 := by
  let B : Matrix ι ι ℝ := 1 + A * A
  let Q : Matrix ι ι ℝ := B⁻¹
  have hB := interrogation_denominator_posDef A hA
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hBQ : B * Q = 1 := Matrix.mul_nonsing_inv B hdet
  have hQB : Q * B = 1 := Matrix.nonsing_inv_mul B hdet
  have hAB : A * B = B * A := by dsimp [B]; noncomm_ring
  have hQA : Q * A = A * Q := by
    calc
      Q * A = Q * A * (B * Q) := by rw [hBQ, mul_one]
      _ = Q * (A * B) * Q := by noncomm_ring
      _ = Q * (B * A) * Q := by rw [hAB]
      _ = (Q * B) * A * Q := by noncomm_ring
      _ = A * Q := by rw [hQB, one_mul]
  have hexp : (1 + A) * Q * (1 + A) + (1 - A) * Q * (1 - A) =
      Q + Q + (A * Q * A + A * Q * A) := by noncomm_ring
  have htotal : (1 + A) * Q * (1 + A) + (1 - A) * Q * (1 - A) = 1 + 1 := by
    rw [hexp, ← hQA]
    calc
      Q + Q + (Q * A * A + Q * A * A) = Q * B + Q * B := by
        dsimp [B]
        noncomm_ring
      _ = 1 + 1 := by rw [hQB]
  have hp : (1 + A).conjTranspose = 1 + A := (Matrix.isHermitian_one.add hA).eq
  have hm : (1 - A).conjTranspose = 1 - A := (Matrix.isHermitian_one.sub hA).eq
  simp only [interrogationEffect, one_smul, neg_smul, ← sub_eq_add_neg, hp, hm]
  change (1/2 : ℝ) • ((1 + A) * Q * (1 + A)) +
    (1/2 : ℝ) • ((1 - A) * Q * (1 - A)) = 1
  rw [← smul_add, htotal, smul_add]
  rw [← add_smul]
  norm_num

/-- Commutation with the inverse denominator follows algebraically from
invertibility, so it is not an extra hypothesis on the measurement. -/
theorem interrogation_inverse_commutes
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    (1 + A * A)⁻¹ * A = A * (1 + A * A)⁻¹ := by
  let B : Matrix ι ι ℝ := 1 + A * A
  let Q : Matrix ι ι ℝ := B⁻¹
  have hB := interrogation_denominator_posDef A hA
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hBQ : B * Q = 1 := Matrix.mul_nonsing_inv B hdet
  have hQB : Q * B = 1 := Matrix.nonsing_inv_mul B hdet
  have hAB : A * B = B * A := by dsimp [B]; noncomm_ring
  change Q * A = A * Q
  calc
    Q * A = Q * A * (B * Q) := by rw [hBQ, mul_one]
    _ = Q * (A * B) * Q := by noncomm_ring
    _ = Q * (B * A) * Q := by rw [hAB]
    _ = (Q * B) * A * Q := by noncomm_ring
    _ = A * Q := by rw [hQB, one_mul]

/-- The inverse of I+A² is at most I in positive-semidefinite order. -/
theorem interrogation_inverse_le_identity
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    (1 - (1 + A * A)⁻¹).PosSemidef := by
  let B : Matrix ι ι ℝ := 1 + A * A
  let Q : Matrix ι ι ℝ := B⁻¹
  have hB := interrogation_denominator_posDef A hA
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hQB : Q * B = 1 := Matrix.nonsing_inv_mul B hdet
  have hQA : Q * A = A * Q := interrogation_inverse_commutes A hA
  have heq : 1 - Q = A * Q * A := by
    calc
      1 - Q = Q * B - Q := by rw [hQB]
      _ = Q * A * A := by dsimp [B]; noncomm_ring
      _ = A * Q * A := by rw [hQA]
  change (1 - Q).PosSemidef
  rw [heq]
  have h := hB.inv.posSemidef.mul_mul_conjTranspose_same A
  rw [hA.eq] at h
  exact h

/-- The actual POVM effect is bounded above by half the residual Gram
matrix. For a state v, testing this PSD difference yields the manuscript's
one-half times squared-residual estimate. -/
theorem interrogationEffect_le_residual_gram
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (s : ℝ) :
    ((1/2 : ℝ) • ((1 + s • A) * (1 + s • A).conjTranspose) -
      interrogationEffect A s).PosSemidef := by
  have h := (interrogation_inverse_le_identity A hA).mul_mul_conjTranspose_same (1 + s • A)
  have hs := h.smul (by norm_num : (0 : ℝ) ≤ 1/2)
  simpa only [interrogationEffect, mul_sub, sub_mul, mul_one, smul_sub] using hs

/-- Testing the proved PSD bound on an actual finite real state gives
the squared-residual error estimate. -/
theorem interrogationEffect_quadratic_le
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (s : ℝ) (v : ι → ℝ) :
    dotProduct v (interrogationEffect A s *ᵥ v) ≤
      (1/2 : ℝ) * ∑ i, (((1 + s • A).transpose *ᵥ v) i)^2 := by
  have h := (interrogationEffect_le_residual_gram A hA s).dotProduct_mulVec_nonneg v
  have hreal : (1 + s • A).conjTranspose = (1 + s • A).transpose := by simp
  rw [hreal] at h
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_smul] at h
  have hd := Matrix.dotProduct_transpose_mulVec (1 + s • A).transpose v
    ((1 + s • A).transpose *ᵥ v)
  simp only [Matrix.transpose_transpose, Matrix.mulVec_mulVec] at hd
  rw [hd] at h
  simp only [dotProduct, ← pow_two, smul_eq_mul] at h
  simpa only [dotProduct] using sub_nonneg.mp h

#print axioms interrogationEffect_posSemidef
#print axioms interrogationEffect_sum
#print axioms interrogation_inverse_le_identity
#print axioms interrogationEffect_le_residual_gram

end AiMath.Quantum
