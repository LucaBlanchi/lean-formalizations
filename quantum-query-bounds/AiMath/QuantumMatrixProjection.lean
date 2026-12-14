module

public import Mathlib.Tactic
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace AiMath.Quantum

open scoped BigOperators Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact real Pythagoras identity for a symmetric idempotent matrix. -/
theorem projection_pythagoras
    (P : Matrix ι ι ℝ) (hPt : P.transpose = P) (hP : P * P = P) (v : ι → ℝ) :
    (∑ i, ((P *ᵥ v) i)^2) + (∑ i, (((1-P) *ᵥ v) i)^2) = ∑ i, (v i)^2 := by
  have hdot : dotProduct (P *ᵥ v) (P *ᵥ v) = dotProduct v (P *ᵥ v) := by
    calc
      dotProduct (P *ᵥ v) (P *ᵥ v) =
          dotProduct v (P.transpose *ᵥ (P *ᵥ v)) :=
        (Matrix.dotProduct_transpose_mulVec P v (P *ᵥ v)).symm
      _ = dotProduct v (P *ᵥ v) := by rw [hPt, Matrix.mulVec_mulVec, hP]
  have hrest : dotProduct ((1-P) *ᵥ v) ((1-P) *ᵥ v) =
      dotProduct v v - dotProduct v (P *ᵥ v) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, dotProduct_comm (P *ᵥ v) v, hdot]
    ring
  simpa [dotProduct, pow_two] using (show dotProduct (P *ᵥ v) (P *ᵥ v) +
      dotProduct ((1-P) *ᵥ v) ((1-P) *ᵥ v) = dotProduct v v by rw [hdot, hrest]; ring)

/-- Orthogonal projections contract squared Euclidean norm. -/
theorem projection_square_sum_le
    (P : Matrix ι ι ℝ) (hPt : P.transpose = P) (hP : P * P = P) (v : ι → ℝ) :
    (∑ i, ((P *ᵥ v) i)^2) ≤ ∑ i, (v i)^2 := by
  have h := projection_pythagoras P hPt hP v
  have hr : 0 ≤ ∑ i, (((1-P) *ᵥ v) i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- A real orthogonal matrix preserves squared Euclidean norm. -/
theorem orthogonal_square_sum
    (F : Matrix ι ι ℝ) (hF : F.transpose * F = 1) (v : ι → ℝ) :
    (∑ i, ((F *ᵥ v) i)^2) = ∑ i, (v i)^2 := by
  have h := Matrix.dotProduct_transpose_mulVec F v (F *ᵥ v)
  rw [Matrix.mulVec_mulVec, hF, Matrix.one_mulVec] at h
  simpa [dotProduct, pow_two] using h.symm

/-- The residual norm after a sign matrix and an orthogonal projection
is at most the initial residual norm; this is the contraction used in
the universal parallel upper bound. -/
theorem projected_orthogonal_square_sum_le
    (P F : Matrix ι ι ℝ) (hPt : P.transpose = P) (hP : P * P = P)
    (hF : F.transpose * F = 1) (v : ι → ℝ) :
    (∑ i, (((P * F) *ᵥ v) i)^2) ≤ ∑ i, (v i)^2 := by
  have h := projection_square_sum_le P hPt hP (F *ᵥ v)
  rw [Matrix.mulVec_mulVec, orthogonal_square_sum F hF v] at h
  exact h

/-- Squared norm of a projection column equals its diagonal entry. -/
theorem projection_column_square_sum
    (P : Matrix ι ι ℝ) (hPt : P.transpose = P) (hP : P * P = P) (x : ι) :
    (∑ i, (P i x)^2) = P x x := by
  have hs : ∀ i j, P j i = P i j := fun i j =>
    congrArg (fun M : Matrix ι ι ℝ => M i j) hPt
  calc
    (∑ i, (P i x)^2) = ∑ i, P x i * P i x := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hs i x]
      ring
    _ = P x x := by
      have h := congrArg (fun M : Matrix ι ι ℝ => M x x) hP
      simpa only [Matrix.mul_apply] using h

/-- Squared norm of a complementary projection column is 1−Pₓₓ. -/
theorem complementary_projection_column_square_sum
    (P : Matrix ι ι ℝ) (hPt : P.transpose = P) (hP : P * P = P) (x : ι) :
    (∑ i, ((1-P) i x)^2) = 1 - P x x := by
  have hRt : (1-P).transpose = 1-P := by simp [hPt]
  have hR : (1-P)*(1-P) = 1-P := by
    calc
      (1-P)*(1-P) = 1-P-P+P*P := by noncomm_ring
      _ = 1-P := by rw [hP]; abel
  simpa using projection_column_square_sum (1-P) hRt hR x

/-- Residual identity used for the interrogation measurement on a sign
eigenvector. The square-one sign and idempotence are explicit hypotheses. -/
theorem projected_sign_residual
    (P F : Matrix ι ι ℝ) (e : ι → ℝ) (s : ℝ)
    (hP : P * P = P) (hs : s*s = 1) (hFe : F *ᵥ e = s • e) :
    (1 - s • (P * F * P)) *ᵥ (P *ᵥ e) =
      s • ((P * F * (1-P)) *ᵥ e) := by
  have hPe : P *ᵥ (P *ᵥ e) = P *ᵥ e := by rw [Matrix.mulVec_mulVec, hP]
  have hFF : s • (F *ᵥ e) = e := by rw [hFe, smul_smul, hs, one_smul]
  have hsc : s • (P *ᵥ (F *ᵥ e)) = P *ᵥ e := by
    rw [← Matrix.mulVec_smul, hFF]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hPe]
  rw [Matrix.mulVec_sub, Matrix.mulVec_sub,
    smul_sub, hsc]

#print axioms projection_pythagoras
#print axioms projected_orthogonal_square_sum_le

end AiMath.Quantum
